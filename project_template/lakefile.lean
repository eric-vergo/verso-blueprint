import Lake
open Lake DSL

-- A commit of the `v4.36.0` branch of the eric-vergo/verso-blueprint fork. In a project made
-- from this template, move to another commit by changing it here and running
-- `lake update VersoBlueprint`.
require VersoBlueprint from git "https://github.com/eric-vergo/verso-blueprint"@"6fd87960ffe6eb2145bc938fc62ed518cbc5f88a"
package ProjectTemplate where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib ProjectTemplate where
