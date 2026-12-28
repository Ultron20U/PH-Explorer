package app.phexplorer

import android.annotation.SuppressLint
import android.app.PictureInPictureParams
import android.content.Intent
import android.content.pm.ActivityInfo
import android.content.res.ColorStateList
import android.graphics.Color
import android.graphics.Typeface
import android.net.Uri
import android.os.Build
import android.os.Bundle
import android.provider.Settings
import android.util.Rational
import android.view.Gravity
import android.view.View
import android.view.ViewGroup
import android.view.WindowManager
import android.webkit.CookieManager
import android.webkit.JavascriptInterface
import android.webkit.ValueCallback
import android.webkit.WebChromeClient
import android.webkit.WebResourceRequest
import android.webkit.WebSettings
import android.webkit.WebView
import android.webkit.WebViewClient
import android.widget.FrameLayout
import android.widget.LinearLayout
import android.widget.ProgressBar
import android.widget.TextView
import androidx.activity.OnBackPressedCallback
import androidx.activity.result.contract.ActivityResultContracts
import androidx.appcompat.app.AppCompatActivity
import androidx.core.content.FileProvider
import androidx.core.view.WindowCompat
import androidx.core.view.WindowInsetsCompat
import androidx.core.view.WindowInsetsControllerCompat
import com.chaquo.python.Python
import com.chaquo.python.android.AndroidPlatform
import org.json.JSONObject
import java.io.File
import java.io.FileOutputStream
import java.net.HttpURLConnection
import java.net.URL
import java.util.concurrent.atomic.AtomicBoolean
import kotlin.concurrent.thread

class MainActivity : AppCompatActivity() {

    private lateinit var rootContainer: FrameLayout
    private lateinit var splashOverlay: LinearLayout
    private lateinit var statusLabel: TextView
    private lateinit var webView: WebView
    private var customFullscreenView: View? = null
    private var customFullscreenCallback: WebChromeClient.CustomViewCallback? = null
    private var filePathCallback: ValueCallback<Array<Uri>>? = null
    private val localUrl = "http://127.0.0.1:8765/"
    private val apkDownloadBusy = AtomicBoolean(false)
    private var pendingApkFile: File? = null

    private val fileChooserLauncher = registerForActivityResult(
        ActivityResultContracts.StartActivityForResult()
    ) { result ->
        val cb = filePathCallback
        filePathCallback = null
        if (cb != null) {
            val uris = WebChromeClient.FileChooserParams.parseResult(result.resultCode, result.data)
            cb.onReceiveValue(uris)
        }
    }

    @SuppressLint("SetJavaScriptEnabled")
    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        window.statusBarColor = Color.parseColor("#0F0F0F")
        window.navigationBarColor = Color.parseColor("#0F0F0F")

        val prefs = getSharedPreferences("phe_app_meta", MODE_PRIVATE)
        if (prefs.getBoolean("privacy_screen_secure", false)) {
            window.addFlags(WindowManager.LayoutParams.FLAG_SECURE)
        }

        rootContainer = FrameLayout(this).apply {
            setBackgroundColor(Color.parseColor("#0F0F0F"))
            // Dynamic wake-lock: enabled via AndroidBridge only while video is actively playing
            keepScreenOn = false
        }

        webView = WebView(this).apply {
            setBackgroundColor(Color.parseColor("#0F0F0F"))
            visibility = View.INVISIBLE
        }
        configureWebView(webView)

        splashOverlay = buildSplashOverlay()

        rootContainer.addView(
            webView,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        rootContainer.addView(
            splashOverlay,
            FrameLayout.LayoutParams(
                ViewGroup.LayoutParams.MATCH_PARENT,
                ViewGroup.LayoutParams.MATCH_PARENT
            )
        )
        setContentView(rootContainer)

        onBackPressedDispatcher.addCallback(this, object : OnBackPressedCallback(true) {
            override fun handleOnBackPressed() {
                if (customFullscreenView != null) {
                    customFullscreenCallback?.onCustomViewHidden()
                    return
                }
                if (webView.visibility == View.VISIBLE) {
                    webView.evaluateJavascript(
                        "(function(){ return window.__handleAndroidBack ? window.__handleAndroidBack() : 'exit'; })()"
                    ) { raw ->
                        val res = raw?.trim()?.trim('"') ?: "exit"
                        if (res != "handled") {
                            moveTaskToBack(true)
                        }
                    }
                } else {
                    finish()
                }
            }
        })

        bootEmbeddedPythonServer()
    }

    override fun onPause() {
        val inPip = Build.VERSION.SDK_INT >= Build.VERSION_CODES.O && isInPictureInPictureMode
        if (!inPip) {
            rootContainer.keepScreenOn = false
            try {
                webView.onPause()
            } catch (_: Exception) {
            }
        }
        super.onPause()
    }

    override fun onResume() {
        super.onResume()
        try {
            webView.onResume()
        } catch (_: Exception) {
        }
        // If user just granted "Install unknown apps" permission, auto-resume pending APK install
        val pending = pendingApkFile
        if (pending != null && pending.exists() && canInstallPackages()) {
            pendingApkFile = null
            launchApkInstallerIntent(pending)
        }
    }

    private fun buildSplashOverlay(): LinearLayout {
        val wrap = LinearLayout(this).apply {
            orientation = LinearLayout.VERTICAL
            gravity = Gravity.CENTER
            setBackgroundColor(Color.parseColor("#0F0F0F"))
        }

        val badgeRow = LinearLayout(this).apply {
            orientation = LinearLayout.HORIZONTAL
            gravity = Gravity.CENTER_VERTICAL
        }

        val phText = TextView(this).apply {
            text = "PH "
            textSize = 28f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.WHITE)
        }

        val expText = TextView(this).apply {
            text = " Explorer "
            textSize = 25f
            typeface = Typeface.DEFAULT_BOLD
            setTextColor(Color.parseColor("#000000"))
            setBackgroundColor(Color.parseColor("#FF9000"))
            setPadding(18, 6, 18, 6)
        }

        badgeRow.addView(phText)
        badgeRow.addView(expText)

        val spinner = ProgressBar(this).apply {
            indeterminateTintList = ColorStateList.valueOf(Color.parseColor("#FF9000"))
            val pad = (24 * resources.displayMetrics.density).toInt()
            setPadding(0, pad, 0, pad / 2)
        }

        statusLabel = TextView(this).apply {
            text = "Starting local ad-free proxy..."
            textSize = 13.5f
            setTextColor(Color.parseColor("#AAAAAA"))
        }

        wrap.addView(badgeRow)
        wrap.addView(spinner)
        wrap.addView(statusLabel)
        return wrap
    }

    @SuppressLint("SetJavaScriptEnabled")
    private fun configureWebView(wv: WebView) {
        CookieManager.getInstance().setAcceptCookie(true)
        CookieManager.getInstance().setAcceptThirdPartyCookies(wv, true)

        wv.settings.apply {
            javaScriptEnabled = true
            domStorageEnabled = true
            databaseEnabled = true
            mediaPlaybackRequiresUserGesture = false
            allowFileAccess = true
            allowContentAccess = true
            loadsImagesAutomatically = true
            mixedContentMode = WebSettings.MIXED_CONTENT_ALWAYS_ALLOW
            cacheMode = WebSettings.LOAD_DEFAULT
            useWideViewPort = true
            loadWithOverviewMode = true
            setSupportZoom(false)
            builtInZoomControls = false
            displayZoomControls = false
        }

        wv.addJavascriptInterface(AndroidBridge(), "AndroidBridge")

        wv.webViewClient = object : WebViewClient() {
            override fun shouldOverrideUrlLoading(
                view: WebView?,
                request: WebResourceRequest?
            ): Boolean {
                val uri = request?.url ?: return false
                val host = uri.host?.lowercase() ?: ""
                if (host == "127.0.0.1" || host == "localhost") {
                    return false
                }
                if (request.isForMainFrame) {
                    return try {
                        startActivity(Intent(Intent.ACTION_VIEW, uri))
                        true
                    } catch (_: Exception) {
                        true
                    }
                }
                return false
            }

            override fun onPageFinished(view: WebView?, url: String?) {
                super.onPageFinished(view, url)
                if (url != null && url.startsWith("http://127.0.0.1")) {
                    wv.visibility = View.VISIBLE
                    splashOverlay.animate()
                        .alpha(0f)
                        .setDuration(180)
                        .withEndAction { splashOverlay.visibility = View.GONE }
                        .start()
                }
            }
        }

        wv.webChromeClient = object : WebChromeClient() {
            override fun onShowCustomView(view: View?, callback: CustomViewCallback?) {
                if (view == null) return
                if (customFullscreenView != null) {
                    callback?.onCustomViewHidden()
                    return
                }
                customFullscreenView = view
                customFullscreenCallback = callback
                rootContainer.addView(
                    view,
                    FrameLayout.LayoutParams(
                        ViewGroup.LayoutParams.MATCH_PARENT,
                        ViewGroup.LayoutParams.MATCH_PARENT
                    )
                )
                webView.visibility = View.GONE
                applyLandscapeImmersive(true)
            }

            override fun onHideCustomView() {
                val v = customFullscreenView ?: return
                rootContainer.removeView(v)
                customFullscreenView = null
                customFullscreenCallback?.onCustomViewHidden()
                customFullscreenCallback = null
                webView.visibility = View.VISIBLE
                applyLandscapeImmersive(false)
            }

            override fun onShowFileChooser(
                webView: WebView?,
                callback: ValueCallback<Array<Uri>>?,
                fileChooserParams: FileChooserParams?
            ): Boolean {
                filePathCallback?.onReceiveValue(null)
                filePathCallback = callback
                return try {
                    val intent = fileChooserParams?.createIntent() ?: Intent(Intent.ACTION_GET_CONTENT).apply {
                        addCategory(Intent.CATEGORY_OPENABLE)
                        type = "video/*"
                    }
                    fileChooserLauncher.launch(intent)
                    true
                } catch (_: Exception) {
                    filePathCallback = null
                    false
                }
            }
        }
    }

    private fun applyLandscapeImmersive(fullscreen: Boolean) {
        runOnUiThread {
            val controller = WindowCompat.getInsetsController(window, window.decorView)
            if (fullscreen) {
                requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_SENSOR_LANDSCAPE
                controller.systemBarsBehavior =
                    WindowInsetsControllerCompat.BEHAVIOR_SHOW_TRANSIENT_BARS_BY_SWIPE
                controller.hide(WindowInsetsCompat.Type.systemBars())
            } else {
                requestedOrientation = ActivityInfo.SCREEN_ORIENTATION_UNSPECIFIED
                controller.show(WindowInsetsCompat.Type.systemBars())
            }
        }
    }

    private fun getAppVersionCode(): Long {
        return try {
            val pkg = packageManager.getPackageInfo(packageName, 0)
            if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.P) {
                pkg.longVersionCode
            } else {
                @Suppress("DEPRECATION")
                pkg.versionCode.toLong()
            }
        } catch (_: Exception) {
            1L
        }
    }

    private fun bootEmbeddedPythonServer() {
        val curVerCode = getAppVersionCode()
        val prefs = getSharedPreferences("phe_app_meta", MODE_PRIVATE)
        val prevVerCode = prefs.getLong("last_ver_code", -1L)
        val isAppUpdated = curVerCode != prevVerCode

        thread(name = "PHExplorerBoot", isDaemon = true) {
            try {
                val extDir = getExternalFilesDir(null) ?: filesDir
                val dataDir = extDir.absolutePath
                val otaDir = File(extDir, "ota_patch")
                val crashGuard = File(otaDir, ".boot_crash_guard")
                val otaServerPy = File(otaDir, "server.py")

                if (isAppUpdated) {
                    // Force Chaquopy AssetFinder to re-extract fresh index.html & Python modules after an APK update
                    try {
                        File(filesDir, "chaquopy/AssetFinder/app").deleteRecursively()
                    } catch (_: Exception) {
                    }
                    // Purge any hot-patches targeted at an older APK versionCode
                    try {
                        otaDir.deleteRecursively()
                    } catch (_: Exception) {
                    }
                } else if (crashGuard.exists()) {
                    // Previous OTA server.py boot failed — auto-rollback to clean bundled APK server.py
                    try {
                        otaDir.deleteRecursively()
                    } catch (_: Exception) {
                    }
                }

                if (!Python.isStarted()) {
                    Python.start(AndroidPlatform(applicationContext))
                }
                val py = Python.getInstance()
                var usedOtaServer = false
                if (otaServerPy.exists() && otaServerPy.length() > 1024L) {
                    try {
                        crashGuard.writeText("1")
                        py.getModule("sys").get("path")?.callAttr("insert", 0, otaDir.absolutePath)
                        usedOtaServer = true
                    } catch (_: Exception) {
                    }
                }

                try {
                    py.getModule("server").callAttr("start_embedded_server", dataDir, 8765)
                } catch (otaBootErr: Throwable) {
                    if (usedOtaServer) {
                        try {
                            otaDir.deleteRecursively()
                            py.getModule("sys").get("path")?.callAttr("remove", otaDir.absolutePath)
                            py.getModule("sys").get("modules")?.callAttr("pop", "server", null)
                        } catch (_: Exception) {
                        }
                        usedOtaServer = false
                        py.getModule("server").callAttr("start_embedded_server", dataDir, 8765)
                    } else {
                        throw otaBootErr
                    }
                }

                // Wait until localhost health endpoint responds
                var ready = false
                for (i in 0 until 60) {
                    try {
                        val conn = (URL("http://127.0.0.1:8765/api/health").openConnection() as HttpURLConnection).apply {
                            connectTimeout = 400
                            readTimeout = 400
                        }
                        if (conn.responseCode == 200) {
                            ready = true
                            conn.disconnect()
                            break
                        }
                        conn.disconnect()
                    } catch (_: Exception) {
                    }
                    Thread.sleep(100)
                }

                if (ready && usedOtaServer) {
                    try {
                        crashGuard.delete()
                    } catch (_: Exception) {
                    }
                }

                runOnUiThread {
                    if (ready) {
                        if (isAppUpdated) {
                            try {
                                webView.clearCache(true)
                            } catch (_: Exception) {
                            }
                            prefs.edit().putLong("last_ver_code", curVerCode).apply()
                        }
                        webView.loadUrl("$localUrl?v=$curVerCode")
                    } else {
                        statusLabel.text = "Failed to bind local server on 127.0.0.1:8765"
                    }
                }
            } catch (e: Throwable) {
                runOnUiThread {
                    statusLabel.text = "Startup error: ${e.message ?: e.javaClass.simpleName}"
                }
            }
        }
    }

    private fun canInstallPackages(): Boolean {
        return if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
            packageManager.canRequestPackageInstalls()
        } else {
            true
        }
    }

    private fun postApkProgressToJs(pct: Int, message: String) {
        val safeMsg = JSONObject.quote(message)
        runOnUiThread {
            try {
                webView.evaluateJavascript(
                    "if(window.__onApkUpdateProgress){window.__onApkUpdateProgress($pct,$safeMsg);}",
                    null
                )
            } catch (_: Exception) {
            }
        }
    }

    private fun launchApkInstallerIntent(apkFile: File) {
        runOnUiThread {
            try {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O && !packageManager.canRequestPackageInstalls()) {
                    pendingApkFile = apkFile
                    postApkProgressToJs(100, "Allow 'Install unknown apps' for PH-Explorer to finish updating...")
                    val permIntent = Intent(
                        Settings.ACTION_MANAGE_UNKNOWN_APP_SOURCES,
                        Uri.parse("package:$packageName")
                    )
                    startActivity(permIntent)
                    return@runOnUiThread
                }
                val apkUri = FileProvider.getUriForFile(
                    this@MainActivity,
                    "${packageName}.fileprovider",
                    apkFile
                )
                val installIntent = Intent(Intent.ACTION_VIEW).apply {
                    setDataAndType(apkUri, "application/vnd.android.package-archive")
                    addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
                    addFlags(Intent.FLAG_ACTIVITY_NEW_TASK)
                }
                postApkProgressToJs(100, "Opening Android update installer...")
                startActivity(installIntent)
            } catch (e: Exception) {
                postApkProgressToJs(0, "Installer error: ${e.message ?: "Could not open APK"}")
            }
        }
    }

    inner class AndroidBridge {
        @JavascriptInterface
        fun isAndroid(): Boolean = true

        @JavascriptInterface
        fun setFullscreenLandscape(enable: Boolean) {
            applyLandscapeImmersive(enable)
        }

        @JavascriptInterface
        fun setKeepScreenOn(enable: Boolean) {
            runOnUiThread {
                rootContainer.keepScreenOn = enable
            }
        }

        @JavascriptInterface
        fun setPrivacyScreen(enable: Boolean) {
            val prefs = getSharedPreferences("phe_app_meta", MODE_PRIVATE)
            prefs.edit().putBoolean("privacy_screen_secure", enable).apply()
            runOnUiThread {
                if (enable) {
                    window.addFlags(WindowManager.LayoutParams.FLAG_SECURE)
                } else {
                    window.clearFlags(WindowManager.LayoutParams.FLAG_SECURE)
                }
            }
        }

        @JavascriptInterface
        fun isPrivacyScreenEnabled(): Boolean {
            return getSharedPreferences("phe_app_meta", MODE_PRIVATE)
                .getBoolean("privacy_screen_secure", false)
        }

        @JavascriptInterface
        fun downloadAndInstallApk(apkUrl: String) {
            val cleanUrl = apkUrl.trim()
            if (
                !cleanUrl.startsWith("https://github.com/Ultron20U/PH-Explorer/") &&
                !cleanUrl.startsWith("https://objects.githubusercontent.com/")
            ) {
                postApkProgressToJs(0, "Blocked untrusted APK update URL")
                return
            }
            if (!apkDownloadBusy.compareAndSet(false, true)) {
                return
            }

            thread(name = "PHExplorerApkUpdater", isDaemon = true) {
                try {
                    val baseCache = externalCacheDir ?: cacheDir
                    val updateDir = File(baseCache, "updates").apply { mkdirs() }
                    val outFile = File(updateDir, "PH-Explorer-Update.apk")
                    if (outFile.exists()) outFile.delete()

                    var currentUrl = cleanUrl
                    var conn: HttpURLConnection? = null
                    for (hop in 0 until 6) {
                        val parsedHop = URL(currentUrl)
                        val hopHost = (parsedHop.host ?: "").lowercase()
                        val allowedHost = hopHost == "github.com" ||
                            hopHost.endsWith(".github.com") ||
                            hopHost == "githubusercontent.com" ||
                            hopHost.endsWith(".githubusercontent.com")
                        if (parsedHop.protocol.lowercase() != "https" || !allowedHost) {
                            postApkProgressToJs(0, "Blocked untrusted update redirect host")
                            return@thread
                        }
                        val c = (parsedHop.openConnection() as HttpURLConnection).apply {
                            instanceFollowRedirects = false
                            connectTimeout = 15000
                            readTimeout = 30000
                            setRequestProperty("User-Agent", "PH-Explorer-Android-Updater")
                        }
                        val code = c.responseCode
                        if (code in listOf(301, 302, 303, 307, 308)) {
                            val loc = c.getHeaderField("Location") ?: break
                            c.disconnect()
                            currentUrl = URL(parsedHop, loc).toString()
                            continue
                        }
                        conn = c
                        break
                    }

                    if (conn == null || conn.responseCode != 200) {
                        val code = conn?.responseCode ?: 0
                        conn?.disconnect()
                        postApkProgressToJs(0, "Download failed (HTTP $code)")
                        return@thread
                    }

                    val totalBytes = conn.contentLengthLong
                    var downloaded = 0L
                    var lastPct = -1

                    conn.inputStream.use { input ->
                        FileOutputStream(outFile).use { output ->
                            val buf = ByteArray(64 * 1024)
                            while (true) {
                                val read = input.read(buf)
                                if (read <= 0) break
                                output.write(buf, 0, read)
                                downloaded += read
                                if (totalBytes > 0) {
                                    val pct = ((downloaded * 100L) / totalBytes).toInt().coerceIn(1, 99)
                                    if (pct != lastPct) {
                                        lastPct = pct
                                        val mbDone = String.format("%.1f", downloaded / (1024.0 * 1024.0))
                                        val mbTot = String.format("%.1f", totalBytes / (1024.0 * 1024.0))
                                        postApkProgressToJs(pct, "Downloading update... $pct% ($mbDone / $mbTot MB)")
                                    }
                                }
                            }
                        }
                    }
                    conn.disconnect()

                    if ((totalBytes > 0L && outFile.length() != totalBytes) || outFile.length() < 1024 * 1024) {
                        if (outFile.exists()) outFile.delete()
                        postApkProgressToJs(0, "Downloaded APK was incomplete — please retry")
                        return@thread
                    }
                    launchApkInstallerIntent(outFile)
                } catch (e: Exception) {
                    postApkProgressToJs(0, "Update error: ${e.message ?: e.javaClass.simpleName}")
                } finally {
                    apkDownloadBusy.set(false)
                }
            }
        }

        @JavascriptInterface
        fun enterPip() {
            runOnUiThread {
                if (Build.VERSION.SDK_INT >= Build.VERSION_CODES.O) {
                    try {
                        val params = PictureInPictureParams.Builder()
                            .setAspectRatio(Rational(16, 9))
                            .build()
                        enterPictureInPictureMode(params)
                    } catch (_: Exception) {
                    }
                }
            }
        }
    }

    override fun onDestroy() {
        webView.destroy()
        super.onDestroy()
    }
}
