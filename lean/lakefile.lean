import Lake
open Lake DSL

package kilominx where
  moreLeancArgs := #["-O3"]

-- The program and the proofs that it is right. Compiled, so that the count runs fast.
@[default_target]
lean_lib Programs where
  roots := #[`Kilominx.Basic, `Kilominx.Class, `Kilominx.Count, `Kilominx.Data, `Kilominx.Defs, `Kilominx.Engine, `Kilominx.Fast, `Kilominx.Layers, `Kilominx.Lists, `Kilominx.Main, `Kilominx.Sound, `Kilominx.Spin, `Kilominx.SpinTables, `Kilominx.Upper]
  precompileModules := true

-- The count and the final theorems. Not precompiled: loading a compiled run would repeat the count.
@[default_target]
lean_lib Kilominx where
  roots := #[`Kilominx.Final]
  globs := #[.one `Kilominx.Final, .submodules `Kilominx.Runs]
