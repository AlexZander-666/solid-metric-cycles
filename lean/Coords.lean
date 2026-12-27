import Core48
namespace P48
variable {n : ℕ}
def off (a b : Fin n) : ℕ := if a.val ≤ b.val then b.val - a.val else n - a.val + b.val
def pos (a : Fin n) (i : ℕ) : Fin n :=
  if h : a.val + i < n then ⟨a.val+i,h⟩ else
  if h : a.val + i - n < n then ⟨a.val+i-n,h⟩ else a

def Adj (a b : Fin n) := off a b = 1 ∨ off b a = 1
def Cycle (E : Fin n → Fin n → Prop) := ∀ a b, (E a b ∨ E b a) ↔ Adj a b

lemma off_lt (a b : Fin n) : off a b < n := by unfold off; split <;> omega
@[simp] lemma off_self (a : Fin n) : off a a = 0 := by simp [off]
lemma off_zero (a b : Fin n) : off a b = 0 ↔ a = b := by
  unfold off; split <;> omega
lemma off_sum {a b : Fin n} (h : a ≠ b) : off a b + off b a = n := by
  unfold off; split_ifs <;> omega
lemma off_add (a b c : Fin n) :
    off a b + off b c = off a c ∨ off a b + off b c = off a c + n := by
  unfold off; split_ifs <;> omega
lemma off_pos (a : Fin n) {i : ℕ} (hi : i < n) : off a (pos a i) = i := by
  unfold pos; split_ifs <;> unfold off <;> (try dsimp only) <;> split <;> omega
lemma off_inj (a : Fin n) {b c : Fin n} (h : off a b = off a c) : b = c := by
  unfold off at h; split_ifs at h <;> omega
@[simp] lemma pos_off (a b : Fin n) : pos a (off a b) = b :=
  off_inj a (off_pos a (off_lt a b))

def dir (d : Bool) (a b : Fin n) := if d then off a b else off b a
def ray (d : Bool) (a : Fin n) (t : ℕ) := pos a (if d then t else if t = 0 then 0 else n-t)
lemma dir_lt (d : Bool) (a b : Fin n) : dir d a b < n := by
  unfold dir; split <;> apply off_lt
lemma dir_sum (d : Bool) {a b : Fin n} (h : a ≠ b) : dir d a b + dir (!d) a b = n := by
  cases d
  · exact off_sum (Ne.symm h)
  · exact off_sum h
lemma dir_rev (d : Bool) (a b : Fin n) : dir (!d) b a = dir d a b := by cases d <;> rfl
lemma dir_add (d : Bool) (a b c : Fin n) :
    dir d a b + dir d b c = dir d a c ∨ dir d a b + dir d b c = dir d a c + n := by
  cases d
  · rw [Nat.add_comm]; exact off_add c b a
  · exact off_add a b c
lemma dir_inj (d : Bool) (a : Fin n) {b c : Fin n} (h : dir d a b = dir d a c) : b = c := by
  cases d
  · change off b a = off c a at h
    unfold off at h; split_ifs at h <;> omega
  · exact off_inj a h
lemma dir_ray (d : Bool) (a : Fin n) {t : ℕ} (ht : t < n) : dir d a (ray d a t) = t := by
  cases d
  · by_cases z : t = 0
    · subst t
      have h := (off_zero a _).mp (off_pos a (show 0 < n by omega))
      simp [ray, dir, ← h]
    · have e := off_pos a (show n-t < n by omega)
      have h : a ≠ pos a (n-t) := fun eq => by have := (off_zero _ _).mpr eq; omega
      have := off_sum h
      simp only [ray, dir, Bool.false_eq_true, if_false, z]
      omega
  · exact off_pos a ht
@[simp] lemma ray_dir (d : Bool) (a b : Fin n) : ray d a (dir d a b) = b :=
  dir_inj d a (dir_ray d a (dir_lt d a b))
@[simp] lemma ray_zero (d : Bool) (a : Fin n) : ray d a 0 = a := by
  have h := ray_dir d a a
  simpa [dir] using h
end P48
