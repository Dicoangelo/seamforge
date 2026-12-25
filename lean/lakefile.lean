import Lake
open Lake DSL

package seamforge

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.12.0"

@[default_target]
lean_lib SeamForge where
  globs := #[.submodules `SeamForge]
