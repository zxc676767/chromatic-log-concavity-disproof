import Lake
open Lake DSL

package «chromatic-disproof» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «ChromaticDisproof» where
  roots := #[`ChromaticDisproof]
