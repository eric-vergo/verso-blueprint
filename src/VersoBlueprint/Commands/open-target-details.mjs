function defaultGlobalScope() {
  return typeof globalThis !== "undefined" ? globalThis : window;
}

export function openTargetDetailsFromHash(globalScope = defaultGlobalScope()) {
  const windowObj = globalScope && globalScope.window ? globalScope.window : globalScope;
  const documentObj = windowObj.document;
  if (!windowObj.location || !windowObj.location.hash || !documentObj) return;
  let id;
  try {
    id = decodeURIComponent(windowObj.location.hash.slice(1));
  } catch (_err) {
    // A truncated escape in a copied link must not prevent later navigation.
    return;
  }
  if (!id) return;
  const target = documentObj.getElementById(id);
  if (!target) return;
  let details = target.matches("details") ? target : target.closest("details");
  while (details) {
    if (!details.open) details.open = true;
    details = details.parentElement ? details.parentElement.closest("details") : null;
  }
}

const installed = new WeakSet();

export function installOpenTargetDetails(globalScope = defaultGlobalScope()) {
  const windowObj = globalScope && globalScope.window ? globalScope.window : globalScope;
  const documentObj = windowObj.document;
  if (!documentObj || installed.has(documentObj)) return;
  installed.add(documentObj);
  const openFromHash = function () {
    openTargetDetailsFromHash(windowObj);
  };
  if (documentObj.readyState === "loading") {
    documentObj.addEventListener("DOMContentLoaded", openFromHash, { once: true });
  } else {
    openFromHash();
  }
  windowObj.addEventListener("hashchange", openFromHash);
  // Repeating the current link does not fire hashchange. Leave the browser
  // in charge of focus, scrolling and history for both Enter and clicks.
  // Either script may load first. The side-by-side opener also synchronizes
  // linked proofs, so prefer it when both scripts are present.
  const repeatKey = Symbol.for("verso-blueprint.repeat-target");
  if (documentObj[repeatKey]) return;
  documentObj[repeatKey] = openFromHash;
  windowObj.addEventListener("click", function (event) {
    if (event.defaultPrevented || event.button !== 0 ||
        event.ctrlKey || event.metaKey || event.altKey || event.shiftKey) return;
    const link = event.target.closest?.("a[href]");
    if (!link || link.hasAttribute("download") || !windowObj.location.hash ||
        link.href !== windowObj.location.href) return;
    const target = link.getAttribute("target") ?? documentObj.querySelector("base[target]")?.target;
    if (target && target.toLowerCase() !== "_self") return;
    documentObj[repeatKey]();
  });
}

export const openTargetDetails = {
  openTargetDetailsFromHash,
  installOpenTargetDetails
};

export default openTargetDetails;
