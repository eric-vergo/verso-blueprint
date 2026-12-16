// Released under Apache 2.0 license as described in the file LICENSE.
// Authors: Eric Vergo, GPT-6.3 Astra (OpenAI)

// Run with Playwright installed using node --test tests/browser/equation-scroll.cjs
const assert = require("node:assert/strict");
const { readFileSync } = require("node:fs");
const { resolve } = require("node:path");
const { test } = require("node:test");
const { chromium, webkit } = require("playwright");

const read = path => readFileSync(resolve(__dirname, "../..", path), "utf8");
const block = "src/VersoBlueprint/Informal/Block/side-by-side";
const generated = 'tabindex="0" data-bp-display-stop="1"';
const display = (width, attrs = generated) => `<span class="bp_math display bp_math_static"
  data-bp-math-rendered="1" ${attrs}>
  <svg width="${width}" height="25"><text y="16">x</text></svg></span>`;

async function scrollRight(page, box) {
  // WebKit commits the scrolling layer asynchronously after Tab.
  for (let i = 0; i < 5 && !await box.evaluate(el => el.scrollLeft); i++) {
    await page.keyboard.press("ArrowRight", { delay: 100 });
  }
  assert.ok(await box.evaluate(el => el === document.activeElement && el.scrollLeft > 0));
}

async function checkWithoutScripts(browser) {
  const page = await browser.newPage({
    offline: true, javaScriptEnabled: false, viewport: { width: 320, height: 600 },
  });
  await page.route("**/*", route => route.abort());
  await page.setContent(`<!doctype html><style>
    .bp_math.display.bp_math_static { display: block; overflow-x: auto }
    ${read("static-web/math.css")}
    </style>
    <input><span class="bp_math inline">x</span>
    ${display(450)}
    <code class="bp_math display" ${generated}>${"x".repeat(100)}</code>
    <script>${read("static-web/math.js")}</script>`);
  await page.focus("input");
  for (const box of await page.locator(".display").all()) {
    await page.keyboard.press("Tab");
    await scrollRight(page, box);
  }
  await page.close();
}

async function checkPage(page, style, theme, columns) {
  const viewport = width => page.setViewportSize({ width, height: 600 });
  await viewport(320);
  await page.setContent(`<!doctype html><html data-theme="${theme}" data-bp-style="${style}">
    <meta name="verso-blueprint-default-style" content="sbs">
    <style>
      html { color-scheme: ${theme} }
      .bp_math.display.bp_math_static { display: block; overflow-x: auto }
      ${columns ? read(block + ".css") : ""}
      ${read("static-web/math.css")}
    </style>
    <main>
      <input id="start">
      ${display(80)}${display(450)}
      <input id="end">
      <details><summary>Proof</summary>${display(450)}</details>
      <code class="bp_math display" data-bp-math-rendered="1"><span class="katex-display"
        style="display:block"><span style="display:block;width:450px">x</span></span></code>
      ${display(450, 'id="authored" tabindex="-1"')}
      ${display(80, 'id="authored-zero" tabindex="0"')}
      ${columns ? `<div class="bp_sbs_informal"><div class="bp_content">${display(450)}</div></div>` : ""}
    </main>
    <script>${read("static-web/math.js")}</script>
    ${columns ? `<script>${read(block + ".js")}</script>` : ""}`);
  const waitForStops = count => page.waitForFunction(
    n => document.querySelectorAll('.display[tabindex="0"]:not(#authored-zero, details:not([open]) *)').length === n, count);
  const stops = columns ? 3 : 2;
  await waitForStops(stops);
  assert.equal(await page.locator(".katex-display").getAttribute("tabindex"), null);
  await page.focus("#start");
  await page.keyboard.press("Tab");
  const box = page.locator(".display").nth(1);
  assert.ok(await box.evaluate(el => el === document.activeElement &&
    getComputedStyle(el).outlineStyle !== "none"));
  await scrollRight(page, box);
  await viewport(800);
  await waitForStops(0);
  assert.ok(await box.evaluate(el => el === document.activeElement && el.tabIndex === -1));
  assert.equal(await page.locator("#authored-zero").getAttribute("tabindex"), "0");
  await viewport(320);
  await waitForStops(stops);
  assert.ok(await box.evaluate(el => el === document.activeElement && el.tabIndex === 0));
  await viewport(800);
  await waitForStops(0);
  await page.keyboard.press("Tab");
  assert.equal(await page.evaluate(() => document.activeElement.id), "end");
  assert.equal(await box.getAttribute("tabindex"), null);
  assert.equal(await page.locator("#authored").getAttribute("tabindex"), "-1");
  assert.equal(await page.locator("#authored-zero").getAttribute("tabindex"), "0");
  await viewport(320);
  await waitForStops(stops);
  await page.locator("summary").click();
  await waitForStops(stops + 1);
}

for (const engine of [webkit, chromium]) {
  test(engine.name(), async () => {
    const executablePath = process.env[engine.name().toUpperCase() + "_EXECUTABLE_PATH"];
    const browser = await engine.launch({ headless: true, executablePath });
    try {
      await checkWithoutScripts(browser);
      for (const style of ["sbs", "classic"]) {
        for (const theme of ["light", "dark"]) {
          for (const columns of [false, true]) {
            const page = await browser.newPage({ offline: true });
            const errors = [];
            page.on("pageerror", error => errors.push(error.message));
            await page.route("**/*", route => route.abort());
            page.setDefaultTimeout(5000);
            await checkPage(page, style, theme, columns);
            assert.deepEqual(errors, []);
            await page.close();
          }
        }
      }
    } finally {
      await browser.close();
    }
  });
}
