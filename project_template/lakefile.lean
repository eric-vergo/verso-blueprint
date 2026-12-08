import Lake
open Lake DSL

-- A commit of the `v4.36.0` branch of the eric-vergo/verso-blueprint fork. In a project made
-- from this template, move to another commit by changing it here and running
-- `lake update VersoBlueprint`.
require VersoBlueprint from git "https://github.com/eric-vergo/verso-blueprint"@"b8fdbc69e2e9c1f1f8253a6c3d71f66a60b748b3"
package ProjectTemplate where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib ProjectTemplate where
