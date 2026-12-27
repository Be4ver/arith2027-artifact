import Rotation.Wide
noncomputable section
namespace Rotation.Align
open Local Dual

def quantum (e : ℤ) := (2:ℝ)^(e-50)
def chop (e : ℤ) (x : ℝ) :=
  if x < 0 then -(⌊-x / quantum e⌋:ℝ)*quantum e
  else (⌊x / quantum e⌋:ℝ)*quantum e

def tick (n : ℤ) : ℝ := (n:ℝ)*2^(-21:ℤ)

theorem quantum_pos (e : ℤ) : 0 < quantum e :=
  zpow_pos (by norm_num : (0:ℝ)<2) _

theorem chop_int (e k : ℤ) : chop e ((k:ℝ)*quantum e)=(k:ℝ)*quantum e := by
  unfold chop
  split
  · rw [← neg_mul,mul_div_cancel_right₀ _ (quantum_pos e).ne',← Int.cast_neg k,
      Int.floor_intCast,Int.cast_neg,neg_neg]
  rw [mul_div_cancel_right₀ _ (quantum_pos e).ne',Int.floor_intCast]

theorem on_grid (n e : ℤ) (he : e ≤ 29) : chop e (tick n)=tick n := by
  let k := (29-e).toNat
  have time : (k:ℤ)+(e-50) = -21 := by unfold k;omega
  have eq : tick n = ((n*2^k : ℤ):ℝ)*quantum e := by
    unfold tick quantum
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,mul_assoc,← zpow_natCast,
      ← zpow_add₀ (by norm_num : (2:ℝ)≠0),time]
  rw [eq,chop_int]

theorem repr32 {n : ℤ} (size : |n| < 16777216) : F32 (tick n) := by
  refine ⟨n.natAbs,by have nh := abs_lt.mp size; omega,-21,by norm_num,by norm_num,?_⟩
  unfold tick
  rw [abs_mul,abs_of_pos (zpow_pos (by norm_num : (0:ℝ)<2) _),Int.cast_natAbs,Int.cast_abs]

/-- A group with raw and feedback exponents e and j. -/
def step (G : ℝ → ℝ) (e j : ℤ) (a : ℝ) (v : List ℝ) : ℝ :=
  let b := (v.map (chop e)).sum
  if b=0 then a else G (chop j a + chop j b)

theorem sum_tick (v : List ℤ) (e : ℤ) (he : e ≤ 29) :
    ((v.map tick).map (chop e)).sum=tick v.sum := by
  induction v with
  | nil => simp [tick]
  | cons z zs ih =>
    simp only [List.map_cons,List.sum_cons,on_grid z e he,ih]
    simp only [tick,Int.cast_add,add_mul]

theorem step_grid {G : ℝ → ℝ} (g : Closest F32 G) (v : List ℤ)
    {e j n : ℤ} (he : e ≤ 29) (hj : j ≤ 29) (sn : |n| < 16777216) :
    step G e j (tick n) (v.map tick)=G (tick (n+v.sum)) := by
  have add : tick (n+v.sum)=tick n + tick v.sum := by
    rw [tick,tick,tick,Int.cast_add,add_mul]
  unfold step
  simp only [sum_tick v e he,add]
  split
  · rename_i hz
    rw [hz,add_zero,keep g (repr32 sn)]
  rw [on_grid _ _ hj,on_grid _ _ hj]

end Rotation.Align
