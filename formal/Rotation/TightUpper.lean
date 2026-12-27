import Rotation.TwoUpper
import Mathlib.Order.LiminfLimsup

noncomputable section
namespace Rotation.Two
open Gemm Filter
variable {m p n : ℕ} {u r x s C : ℝ} {X : Set ℝ}

theorem by_regions (mp : 0 < m) (bits : m=2^p) (mu : u*(2*m)=1)
    (up : 0 < u) (rp : 0 < r) (sq : u=r^2)
    (sp : 0 < s) (phase : 4/3*s=(n:ℝ)+1/2) (hx : band X)
    (regions' : ∀ x : ℝ, 1 ≤ x → x ≤ 2 →
       ∃ (g : ℕ) (A B c S : ℝ), Region C s u r x g A B c S) :
    optimum m X ≤ C*(u*r) := by
  have sel (x : ℝ) : ∃ P Q, Word m P ∧ Word m Q ∧ (1 ≤ x → x ≤ 2 → valid C s u r x P Q) := by
    by_cases h : 1 ≤ x ∧ x ≤ 2
    · obtain ⟨P,Q,a,b,d⟩ := encode mp bits mu up rp sq sp phase
        (regions' x h.1 h.2) h.1 h.2
      exact ⟨P,Q,a,b,fun _ _ => d⟩
    exact ⟨0,0,.inl rfl,.inl rfl,fun a b => (h ⟨a,b⟩).elim⟩
  choose f g words pos ok using sel
  apply csInf_le ⟨0,fun _ h => scalar_nn hx h⟩
  refine ⟨f,g,f,g,s/(s+1),(3/4)^2/(s+1),fun x _ => words x,fun x _ => pos x,
    fun x _ => words x,fun x _ => pos x,?_⟩
  intro x xx y yy
  exact pair sp (hx.pos xx) (hx.pos yy) (ok x (hx.2 x xx).1 (hx.2 x xx).2)
    (ok y (hx.2 y yy).1 (hx.2 y yy).2)

/-- Write a target phase as the midpoint of the containing integral cell. -/
theorem phase_interval (rp : 0 < r) {a : ℝ} (ap : 0 < a) :
    ∃ s : ℝ, ∃ n : ℕ, 0 < s ∧ 4/3*s=(n:ℝ)+1/2 ∧
      a-3/8*r ≤ s*r ∧ s*r ≤ a+3/8*r := by
  let i := ⌊4*a/(3*r)⌋₊
  have h := (le_div_iff₀ (by positivity : 0 < 3*r)).mp
    (show (i:ℝ) ≤ 4*a/(3*r) from Nat.floor_le (by positivity))
  have j := (div_lt_iff₀ (by positivity : 0 < 3*r)).mp (Nat.lt_floor_add_one (4*a/(3*r)))
  change 4*a < ((i:ℝ)+1)*(3*r) at j
  refine ⟨3/4*((i:ℝ)+1/2),i,by positivity,by ring,?_,?_⟩ <;> linarith only [h,j]

theorem tighter (sp : 0 < s) (rp : 0 < r) (rs : r ≤ 1/4096)
    (us : u ≤ 1/16777216) (sq : u=r^2)
    (sl : 1164/1000 ≤ (s+1)*r) (sh : s*r ≤ 1165/1000)
    (xl : 1 ≤ x) (xh : x ≤ 2) :
    ∃ (g : ℕ) (A B c S : ℝ), Region (19/10) s u r x g A B c S := by
  have su : s*u ≤ 3/10000 := by
    rw [sq]
    linarith only [mul_le_mul sh rs rp.le (by norm_num)]
  have bot : 1164/1000*x^2 ≤ (s+1)*r*x^2 := by
    linarith only [mul_le_mul_of_nonneg_right sl (sq_nonneg x)]
  have near {P} (h : |P-x| ≤ 2*u) :
      1 ≤ target s x P ∧ target s x P ≤ 4/3*(x+6/10000) := by
    obtain ⟨l,k⟩ := abs_le.mp h
    unfold target
    constructor
    · linarith only [su,xl,mul_le_mul_of_nonneg_left k sp.le]
    · linarith only [su,mul_le_mul_of_nonneg_left l sp.le]
  rcases le_total x (1499/1000) with lo|hi
  · refine ⟨1,1165/1000,1290/1000,277/1000,1,.inl rfl,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
    · linarith only [sh,xl,sq_nonneg (x-1)]
    · norm_num
      linarith only [xl,sq_nonneg (x-1),bot,us,su]
    · intro P hp
      exact ⟨(near hp).1,by norm_num;linarith only [(near hp).2,lo]⟩
  · refine ⟨2,519/1000,1721/1000,415/1000,3/2,.inr rfl,by norm_num,by norm_num,
      by norm_num,by norm_num,by norm_num,?_,?_,?_⟩
    · linarith only [sh,hi,sq_nonneg (x-1499/1000)]
    · norm_num
      linarith only [hi,sq_nonneg (x-1499/1000),bot,us,su]
    · intro P hp
      exact ⟨(near hp).1,by norm_num;linarith only [(near hp).2,xh]⟩


/-- A uniform bound strictly below 1.922, at every binary precision t ≥ 24. -/
theorem finite_190 (mp : 0 < m) (bits : m=2^p) (mu : u*(2*m)=1)
    (up : 0 < u) (us : u ≤ 1/16777216) (rp : 0 < r) (sq : u=r^2)
    (hx : band X) : optimum m X ≤ 19/10*(u*r) := by
  have rs : r ≤ 1/4096 := by nlinarith only [sq,us,rp]
  obtain ⟨s,n,sp,phase,sl,sh⟩ := phase_interval rp (by norm_num : (0:ℝ)<1164/1000)
  apply by_regions mp bits mu up rp sq sp phase hx
  intro x xl xh
  exact tighter sp rp rs us sq (by linarith only [sl,rp]) (by linarith only [sh,rs]) xl xh

/-- p is the number of stored fraction bits. -/
def unit (p : ℕ) : ℝ := 1/(2*(2:ℝ)^p)
def scaled (X : Set ℝ) (p : ℕ) : ℝ :=
  optimum (2^p) X / (unit p * Real.sqrt (unit p))

theorem at_23 (hx : band X) (hp : 23 ≤ p) : scaled X p ≤ 19/10 := by
  have up : 0 < unit p := by unfold unit; positivity
  have mu : unit p*(2*(↑(2^p:ℕ):ℝ))=1 := by unfold unit;push_cast;field_simp
  have us : unit p ≤ 1/16777216 := by
    have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
    unfold unit
    exact one_div_le_one_div_of_le (by norm_num) (by norm_num at hh;linarith only [hh])
  have rp := Real.sqrt_pos.mpr up
  exact (div_le_iff₀ (mul_pos up rp)).mpr
    (finite_190 (by positivity) rfl mu up us rp (Real.sq_sqrt up.le).symm hx)

theorem limsup_190 (hx : band X) : limsup (scaled X) atTop ≤ 19/10 := by
  apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop (x:=(0:ℝ))
    (show ∀ p, 0 ≤ scaled X p from fun _ => div_nonneg (optimum_nn hx)
      (by unfold unit; positivity)))
  exact (eventually_ge_atTop (23:ℕ)).mono (fun _ h => at_23 hx h)

theorem interval_limsup : limsup (scaled (Set.Icc (1:ℝ) 2)) atTop ≤ 961/500 := by
  apply le_trans (limsup_190 (X:=Set.Icc (1:ℝ) 2) ⟨⟨1,by simp⟩,fun _ h => h⟩)
  norm_num
end Rotation.Two
