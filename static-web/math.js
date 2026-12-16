document.addEventListener("DOMContentLoaded", () => {
    const resolvePrelude = (node) => {
        const table =
            window.bpTexPreludeTable && typeof window.bpTexPreludeTable === "object"
                ? window.bpTexPreludeTable
                : {};
        const preludeId = (node.getAttribute("data-bp-tex-prelude-id") || "").trim();
        if (preludeId && typeof table[preludeId] === "string") {
            return table[preludeId].trim();
        }
        const fallback = (node.getAttribute("data-bp-tex-prelude") || "").trim();
        return fallback;
    };
    const renderMath = (node, displayMode) => {
        const tex = node.textContent || "";
        const prelude = resolvePrelude(node);
        const renderInput = prelude ? `${prelude}\n${tex}` : tex;
        katex.render(renderInput, node, { throwOnError: false, displayMode });
        node.setAttribute("data-bp-math-rendered", "1");
    };
    for (const m of document.querySelectorAll(".bp_math.inline")) {
        if (m.getAttribute("data-bp-math-rendered") === "1") continue;
        renderMath(m, false);
    }
    for (const m of document.querySelectorAll(".bp_math.display")) {
        if (m.getAttribute("data-bp-math-rendered") === "1") continue;
        renderMath(m, true);
    }
});

/*
 * Released under Apache 2.0 license as described in the file LICENSE.
 * Authors: Eric Vergo, Claude (Anthropic), GPT-6.3 Astra (OpenAI)
 */

(function () {
  // Display formulas wider than the informal column are set smaller to fit,
  // down to 70% of their size; wider ones still scroll inside the column.
  const minMathScale = 0.7;

  function fitDisplayMath(column) {
    column.querySelectorAll(".katex-display > .katex").forEach(function (math) {
      math.style.fontSize = "";
      const available = math.parentElement.clientWidth;
      const needed = math.scrollWidth;
      if (available <= 0 || needed <= available) return;
      const scale = Math.max(minMathScale, available / needed);
      const size = parseFloat(window.getComputedStyle(math).fontSize);
      math.style.fontSize = (size * scale).toFixed(2) + "px";
    });
  }

  // A wide equation must be scrollable by keyboard even in browsers that
  // skip scroll containers by default. Leave authored tab stops alone.
  const scrollStops = new WeakSet();

  function onEquationBlur(event) {
    updateScrollStop(event.currentTarget);
  }

  function updateScrollStop(box) {
    // Adopt the renderer's no-script stop once, unless the author changed it.
    if (box.hasAttribute("data-bp-display-stop")) {
      box.removeAttribute("data-bp-display-stop");
      if (box.getAttribute("tabindex") === "0") scrollStops.add(box);
    }
    const managed = scrollStops.has(box);
    if (box.hasAttribute("tabindex") && !managed) return;
    if (box.clientWidth && box.scrollWidth > box.clientWidth) {
      if (!managed || box.tabIndex === -1) {
        box.tabIndex = 0;
        scrollStops.add(box);
      }
    } else if (managed) {
      // Removing tabindex can blur the reader's current equation. Keep focus
      // until the reader moves on, then check whether it still needs a stop.
      if (document.activeElement === box) {
        if (box.tabIndex !== -1) box.tabIndex = -1;
        box.addEventListener("blur", onEquationBlur, { once: true });
      } else {
        scrollStops.delete(box);
        box.removeAttribute("tabindex");
      }
    }
  }

  function installMathFitting() {
    const columns = document.querySelectorAll(".bp_sbs_informal");
    // KaTeX can render inside a blueprint wrapper. Only the outer box scrolls.
    const boxes = ".bp_math.display, .katex-display:not(.bp_math.display *)";
    // The equation's content box changes with its em padding even if its
    // column stays the same width. Share one observer and only update that
    // equation's tab stop. Fitting KaTeX remains a column-width operation.
    const boxObserver = window.ResizeObserver && new ResizeObserver(function (entries) {
      entries.forEach(entry => updateScrollStop(entry.target));
    });
    const observed = new WeakSet();
    function updateScrollStops(root) {
      root.querySelectorAll(boxes).forEach(function (box) {
        if (boxObserver && !observed.has(box)) {
          observed.add(box);
          boxObserver.observe(box);
        }
        updateScrollStop(box);
      });
    }
    const fitAll = function () {
      columns.forEach(fitDisplayMath);
      updateScrollStops(document);
    };
    // A folded proof has no measurable content until the reader opens it.
    document.addEventListener("toggle", function (event) {
      if (!event.target.matches("details[open]")) return;
      const column = event.target.closest(".bp_sbs_informal");
      if (column) fitDisplayMath(column);
      updateScrollStops(column || event.target);
    }, true);
    // Formulas are typeset by a later script; fit them once the page has loaded
    // and whenever a column changes width.
    if (document.readyState === "complete") fitAll();
    else window.addEventListener("load", fitAll);
    if (window.ResizeObserver) {
      let lastWidths = new WeakMap();
      const observer = new ResizeObserver(function (entries) {
        entries.forEach(function (entry) {
          const width = Math.round(entry.contentRect.width);
          if (lastWidths.get(entry.target) === width) return;
          lastWidths.set(entry.target, width);
          fitDisplayMath(entry.target);
          updateScrollStops(entry.target);
        });
      });
      columns.forEach(function (column) {
        observer.observe(column);
      });
    } else {
      window.addEventListener("resize", fitAll);
    }
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", installMathFitting);
  } else {
    installMathFitting();
  }
})();
