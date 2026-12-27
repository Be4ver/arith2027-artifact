import Rotation.PanelPacking

/- An independent appendix to the main proof graph, using the same slot,
   short-sum and rounding definitions. No device observations are assumed. -/
namespace Rotation.Align.Direct
open Local Dual Packing

theorem prefix_bound (v : List Slot) :
    |(v.map full).sum| ≤ (v.length : ℤ) * 8388608 := by
  induction v with
  | nil => simp
  | cons z v ih =>
    have hy : (2 : ℤ) * z.y ≤ 4096 := by have l := z.hi; omega
    have one : |full z| ≤ 8388608 := by
      rw [full, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * z.y)]
      exact mul_le_mul z.hx hy (by positivity) (by norm_num)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have tri := abs_add_le (full z) (v.map full).sum
    omega

/-- Four products can hit either endpoint of [-16,16]. -/
theorem prefix_exact (a : List Slot) (ha : a.length ≤ 4) :
    F32 (tick (a.map full).sum) := by
  have even : 2 ∣ (a.map full).sum := by
    rw [← preserve]
    exact dvd_add (even_tail a) (even_main a)
  have bound : |(a.map full).sum| ≤ 33554432 := by
    have h := prefix_bound a
    omega
  rcases lt_or_eq_of_le bound with h | h
  · exact repr_even even h
  refine ⟨1, by norm_num, 4, by norm_num, by norm_num, ?_⟩
  rw [tick, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ)<2) _),
      ← Int.cast_abs, h]
  norm_num

/-- Place the last min(k,16) direct products in the final group.
    Empty groups and zero slots are elided. As for the split layouts, the
    paper supplies the exponent bounds for the alignment rule. -/
theorem through_twenty {G : ℝ → ℝ} (g : Closest F32 G)
    (a b : List Slot) (ha : a.length ≤ 4) (hb : b.length ≤ 16)
    {e j f k : ℤ} (he : e ≤ 29) (hj : j ≤ 29) (hf : f ≤ 29) (hk : k ≤ 29) :
    (a ++ b).length ≤ 20 ∧
    step G f k (step G e j 0 ((a.map full).map tick)) ((b.map full).map tick)
      = G (tick ((a ++ b).map full).sum) := by
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  have h := prefix_exact a ha
  have init := step_grid g (a.map full) (n:=0) he hj (by norm_num)
  rw [show tick 0 = 0 by simp [tick], zero_add, keep g h] at init
  rw [init, grid g _ hf hk h, List.map_append, List.sum_append]

/-- Exact prefix of the ordered witness in units of 2^-20. -/
def total (j : ℕ) : ℕ :=
  if j ≤ 4 then j * (2048*2048)
  else 4*(2048*2048) + 1025*1025 + (min j 20 - 5)*(1024*1024)
       + if j = 21 then 1025*1026 else 0

def state (j : ℕ) : ℕ :=
  if j ≤ 4 then total j else if j ≤ 20 then total j - 1 else 33*1048576+5120

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem transitions : ∀ i j : Fin 22, i.val < j.val → j.val ≤ i.val + 16 →
    near (state i.val + (total j.val - total i.val)) = state j.val := by
  decide +kernel

/-- Reachable means that a sequence of nonempty consecutive groups of at
    most 16 products led to this state. We discard all-zero groups. -/
inductive Reachable : ℕ → ℕ → Prop where
  | start : Reachable 0 0
  | next {i j acc : ℕ} : Reachable i acc → i < j → j ≤ i + 16 → j ≤ 21 →
      Reachable j (near (acc + (total j - total i)))

theorem invariant {i s : ℕ} (h : Reachable i s) : s = state i := by
  induction h with
  | start => rfl
  | @next i j acc prev lt len hi ih =>
    rw [ih]
    exact transitions ⟨i, by omega⟩ ⟨j, by omega⟩ lt len

theorem no_padding {s : ℕ} (h : Reachable 21 s) :
    s = 34608128 ∧ near (total 21) = 34608132 ∧ s ≠ near (total 21) := by
  rw [invariant h]
  decide +kernel

end Rotation.Align.Direct

#print axioms Rotation.Align.Direct.prefix_bound
#print axioms Rotation.Align.Direct.prefix_exact
#print axioms Rotation.Align.Direct.through_twenty
#print axioms Rotation.Align.Direct.transitions
#print axioms Rotation.Align.Direct.invariant
#print axioms Rotation.Align.Direct.no_padding
