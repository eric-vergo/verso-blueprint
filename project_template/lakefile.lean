import Lake
open Lake DSL

-- A commit of the `v4.36.0` branch of the eric-vergo/verso-blueprint fork. In a project made
-- from this template, move to another commit by changing it here and running
-- `lake update VersoBlueprint`.
require VersoBlueprint from git "https://github.com/eric-vergo/verso-blueprint"@"3d764508022b2b6897f4a957610223ef95fbed80"
package ProjectTemplate where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib ProjectTemplate where
