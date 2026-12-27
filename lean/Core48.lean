import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.Basic

namespace P48
variable {V : Type}
inductive Walk (E : V → V → Prop) : V → V → ℕ → Prop
  | nil (x : V) : Walk E x x 0
  | step {x y z : V} {k : ℕ} : E x y → Walk E y z k → Walk E x z (k+1)

def Wins (E : V → V → Prop) (s u v : V) : Prop :=
  ∃ k, Walk E s u k ∧ ∀ j, Walk E s v j → k < j

def Hits (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u v, u ≠ v → ∃ s ∈ S, Wins E s u v
end P48
