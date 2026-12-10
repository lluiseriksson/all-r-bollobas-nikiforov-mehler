import Lake
open Lake DSL

package «all-r-bollobas-nikiforov-mehler» where

@[default_target]
lean_lib «AllRBollobasNikiforovMehler» where
  srcDir := "lean"
  roots := #[`AllRBollobasNikiforovMehler]
