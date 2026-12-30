import Lake

open Lake DSL

package nash_equilibria_in_large_random_games where
  leanOptions := #[⟨`autoImplicit, false⟩]

require "leanprover-community" / "mathlib" from git
  "https://github.com/leanprover-community/mathlib4" @
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib RandomGames where
  globs := #[`RandomGames.*]
