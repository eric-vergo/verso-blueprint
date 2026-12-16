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
    details.open = true;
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
}

export const openTargetDetails = {
  openTargetDetailsFromHash,
  installOpenTargetDetails
};

export default openTargetDetails;
