import Radii
import Arc
namespace P48
noncomputable section
variable {n : ℕ} {E : Fin n → Fin n → Prop} {u v : Fin n}

lemma one_side (hc : Cycle E) (h : u ≠ v) (d : Bool) (s : Fin n)
    (ht : dir d u s ≤ dir d u v) :
    Wins E s u v ↔ dir d u s ≤ radius E d u v := by
  have b := dir_lt d u v
  have inj : ∀ i j, i ≤ dir d u v → j ≤ dir d u v → ray d u i = ray d u j → i = j := by
    intro i j hi hj eq
    have hh := congrArg (dir d u) eq
    rwa [dir_ray _ _ (by omega), dir_ray _ _ (by omega)] at hh
  have a := arc_win E (ray d u) _ (dir_pos d u v h) inj (ray_adj E d u v hc) _ ht
  rw [ray_dir, ray_zero, ray_dir] at a
  exact a.trans (cutoff E d u v h ht)

lemma two_sides (hc : Cycle E) (h : u ≠ v) (s : Fin n) :
    Wins E s u v ↔ off s u ≤ radius E false u v ∨ off u s ≤ radius E true u v := by
  have f := one_side hc h false s
  have g := one_side hc h true s
  have r := radius_lt E true u v h
  have l := radius_lt E false u v h
  have a := off_sum h
  have b : off u s + off s u ≤ n := by
    by_cases e : u = s
    · simp [e]
    · exact (off_sum e).le
  simp only [dir, Bool.false_eq_true, if_false, if_true] at f g r l
  constructor
  · intro w
    by_cases e : off s u ≤ off v u
    · exact .inl ((f e).mp w)
    · exact .inr ((g (by omega)).mp w)
  · rintro (e | e)
    · exact (f (by omega)).mpr e
    · exact (g (by omega)).mpr e

variable (E) (u v)
def start := ray false u (radius E false u v)
def width := radius E false u v + radius E true u v
def leftEnd (p : Fin n) := off p (start E u v)
def rightEnd (p : Fin n) := leftEnd E u v p + width E u v
lemma width_bound (h : u ≠ v) : width E u v + 2 ≤ n := by
  have a := dir_sum false h
  have := radius_lt E false u v h
  have := radius_lt E true u v h
  unfold width
  simp only [Bool.not_false] at a
  omega

lemma start_eq (h : u ≠ v) : off (start E u v) u = radius E false u v :=
  dir_ray false u (lt_trans (radius_lt E false u v h) (dir_lt _ _ _))

variable {E u v}
theorem interval (hc : Cycle E) (h : u ≠ v) (s : Fin n) :
    Wins E s u v ↔ off (start E u v) s ≤ width E u v := by
  rw [two_sides hc h s]
  have a := off_add (start E u v) s u
  have b := off_add (start E u v) u s
  have c := start_eq E u v h
  have g := off_lt u s
  have g' := off_lt s u
  have k := off_lt (start E u v) s
  have w := width_bound E u v h
  unfold width at *
  omega
theorem crosses (hc : Cycle E) (h : u ≠ v) (p : Fin n) :
    Wins E p u v ↔ leftEnd E u v p = 0 ∨ n ≤ rightEnd E u v p := by
  rw [interval hc h p]
  unfold rightEnd leftEnd
  by_cases e : p = start E u v
  · simp [e]
  · have := off_sum e
    have := mt (off_zero _ _).mp e
    omega

theorem straight (hc : Cycle E) (h : u ≠ v) (p s : Fin n)
    (hr : rightEnd E u v p < n) :
    Wins E s u v ↔ leftEnd E u v p ≤ off p s ∧ off p s ≤ rightEnd E u v p := by
  rw [interval hc h s]
  unfold rightEnd leftEnd at *
  have := off_add p (start E u v) s
  have := off_lt (start E u v) s
  omega
end
end P48
