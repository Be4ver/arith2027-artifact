import Rotation.Guard
import Rotation.Boundary

namespace Rotation.Align.Packing
open Local Dual

/-- On the specified input band even the lower binade of the primary
uses only even ticks in units of 2^-11. -/
theorem parity {n : ℕ} (lo : 1024 ≤ n) (hi : n ≤ 2048) :
    2 ∣ high n ∧ 2 ∣ low n := by
  have hp : 2 ∣ high n := by
    unfold high
    split
    · exact dvd_mul_right _ _
    · have goal : q64 (126*n) = 2*n-32 := by
        unfold q64
        split <;> omega
      rw [goal]
      omega
  exact ⟨hp,by unfold low; omega⟩

theorem even_main (v : List Slot) : 2 ∣ (v.map main).sum := by
  induction v with
  | nil => simp
  | cons z v ih =>
    rw [List.map_cons,List.sum_cons]
    have h : (2:ℤ) ∣ (high z.y:ℤ) := by exact_mod_cast (parity z.lo z.hi).1
    exact dvd_add (dvd_mul_of_dvd_right h _) ih

theorem even_tail (v : List Slot) : 2 ∣ (v.map tail).sum := by
  induction v with
  | nil => simp
  | cons z v ih =>
    rw [List.map_cons,List.sum_cons]
    have h : (2:ℤ) ∣ (low z.y:ℤ) := by exact_mod_cast (parity z.lo z.hi).2
    exact dvd_add (dvd_mul_of_dvd_right h _) ih

theorem bound_main (v : List Slot) :
    |(v.map main).sum| ≤ (v.length:ℤ)*8388608 := by
  induction v with
  | nil => simp
  | cons z v ih =>
    have k : (high z.y:ℤ) ≤ 4096 := by
      have u := (panel_bounds z.lo z.hi).2.2
      omega
    have h : |main z| ≤ 8388608 := by
      rw [main,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ high z.y)]
      exact mul_le_mul z.hx k (by positivity) (by norm_num)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    have u := abs_add_le (main z) (v.map main).sum
    omega

theorem repr_even {n : ℤ} (he : 2 ∣ n) (sn : |n| < 33554432) : F32 (tick n) := by
  obtain ⟨r,rfl⟩ := he
  refine ⟨r.natAbs,by have bound := abs_lt.mp sn; omega,-20,by norm_num,by norm_num,?_⟩
  unfold tick
  rw [abs_mul,abs_of_pos (zpow_pos (by norm_num : (0:ℝ)<2) _),
      Int.cast_mul,abs_mul,Int.cast_natAbs,Int.cast_abs]
  norm_num
  ring

theorem grid {G : ℝ → ℝ} (g : Closest F32 G) (v : List ℤ)
    {e j n : ℤ} (he : e ≤ 29) (hj : j ≤ 29) (sn : F32 (tick n)) :
    step G e j (tick n) (v.map tick)=G (tick (n+v.sum)) := by
  have add : tick (n+v.sum)=tick n + tick v.sum := by
    rw [tick,tick,tick,Int.cast_add,add_mul]
  unfold step
  simp only [sum_tick v e he,add]
  split
  · rename_i hz
    rw [hz,add_zero,keep g sn]
  rw [on_grid _ _ hj,on_grid _ _ hj]

/-- Two concatenated panels fit a single group. Intervening or
trailing zero slots make no contribution. -/
theorem compact {G : ℝ → ℝ} (g : Closest F32 G) (v : List Slot)
    (hv : v.length ≤ 8) {e j : ℤ} (he : e ≤ 29) (hj : j ≤ 29) :
    (v.map tail ++ v.map main).length ≤ 16 ∧
    step G e j 0 ((v.map tail ++ v.map main).map tick)=G (tick (v.map full).sum) := by
  constructor
  · simp only [List.length_append,List.length_map]; omega
  have h := step_grid g (v.map tail ++ v.map main) (n:=0) he hj (by norm_num)
  rw [show tick 0=0 by simp [tick],zero_add,List.sum_append,preserve] at h
  exact h

/-- Split v after the first sixteen residuals and before the last
sixteen primary words. Thus v = a ++ b = c ++ d. The middle group
contains b's residuals, zero padding, and c's primaries. As in low_first,
the symbolic exponent limits hold for every allowed carry choice by
the absolute mass bound. Padded zeros are omitted in the list sums. -/
theorem right_justified {G : ℝ → ℝ} (g : Closest F32 G)
    (a b c d : List Slot) (same : a ++ b = c ++ d)
    (ha : a.length ≤ 16) (hb : b.length ≤ 3) (hc : c.length ≤ 3) (hd : d.length ≤ 16)
    {e f j k r s : ℤ} (he : e ≤ 29) (hf : f ≤ 29)
    (hj : j ≤ 29) (hk : k ≤ 29) (hr : r ≤ 29) (hs : s ≤ 29) :
    (b.map tail ++ c.map main).length ≤ 16 ∧ (d.map main).length ≤ 16 ∧
    step G r s
      (step G f k (step G e j 0 ((a.map tail).map tick))
        ((b.map tail ++ c.map main).map tick))
      ((d.map main).map tick) = G (tick ((a ++ b).map full).sum) := by
  constructor
  · simp only [List.length_append,List.length_map]; omega
  refine ⟨by simpa only [List.length_map] using hd, ?_⟩
  have init := step_grid g (a.map tail) (n:=0) he hj (by norm_num)
  have asz : |(a.map tail).sum| < 16777216 := by
    have h := small_tail a
    omega
  rw [show tick 0=0 by simp [tick],zero_add,keep g (repr32 asz)] at init
  have ev := dvd_add (even_tail a) (dvd_add (even_tail b) (even_main c))
  have sz : |(a.map tail).sum + ((b.map tail).sum+(c.map main).sum)| < 33554432 := by
    have s1 := small_tail a
    have s2 := small_tail b
    have s3 := bound_main c
    have s4 := abs_add_le (a.map tail).sum ((b.map tail).sum+(c.map main).sum)
    have s5 := abs_add_le (b.map tail).sum (c.map main).sum
    omega
  have rep := repr_even ev sz
  rw [init,step_grid g _ hf hk asz,List.sum_append,keep g rep,grid g _ hr hs rep]
  have total := preserve (a++b)
  rw [show ((a++b).map main).sum=((c++d).map main).sum by rw [same],
      List.map_append,List.sum_append,List.map_append,List.sum_append] at total
  rw [← total]
  simp only [add_assoc]

/-- Round a positive sum of 2^-20 ticks, all tested states below 64. -/
def near (x : ℕ) : ℕ :=
  let d := if x < 16777216 then 1 else if x < 33554432 then 2 else 4
  d*(x/d + if 2*(x%d)>d ∨ (2*(x%d)=d ∧ (x/d)%2=1) then 1 else 0)

def sq (n : ℕ) := n*n
def p (n : ℕ) := n*high n/2
def q (n : ℕ) := n*low n/2

theorem nine :
    let t := 7*sq 2047 + 2*sq 1025
    let s := 7*sq 2047 + 2*q 1025
    let l := 2*p 1025
    s = 29364263 ∧ l = 2068450 ∧ s+l=t ∧ near s=29364264 ∧
    near t=31432712 ∧ near (near s+l)=31432714 := by
  decide +kernel

theorem twenty :
    let a := 3*q 2048+q 2047+12*q 1024
    let b := 3*q 1024+q 1058+3*p 2048+p 2047
    let c := 15*p 1024+p 1058
    let d := 3*sq 2048+sq 2047+12*sq 1024
    let e := 3*sq 1024+sq 1058
    a=458720 ∧ near a=a ∧ b=16578147 ∧ c=16584258 ∧
    a+b+c=d+e ∧ near (near a+b)=17036868 ∧ near (d+e)=33621124 ∧
    near (near d+e)=33621124 ∧ near (near (near a+b)+c)=33621128 := by
  decide +kernel

end Rotation.Align.Packing
