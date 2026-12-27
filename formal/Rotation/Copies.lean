import Rotation.Align
import Rotation.FiniteDot

noncomputable section
namespace Rotation.Align
open Local Dual Gemm

variable {G : ℝ → ℝ} {e j : ℕ → ℝ → ℤ} {x y z a : ℝ} {k : ℤ} {n i : ℕ}

structure Product (z : ℝ) : Prop where
  rep : ∃ n : ℕ, n < 4194304 ∧ ∃ k : ℤ, -48 ≤ k ∧ k ≤ 10 ∧ |z| = (n:ℝ)*2^k

theorem product (hx : F16 x) (hy : F16 y) : Product (x*y) := by
  obtain ⟨p,hp,l,lo,hi,px⟩ := hx
  obtain ⟨q,hq,r,rl,rh,qy⟩ := hy
  refine ⟨p*q,?_,l+r,by omega,by omega,?_⟩
  · exact Nat.mul_lt_mul_of_lt_of_lt hp hq
  rw [abs_mul,px,qy,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  push_cast
  ring

theorem block32 (p : Product z) (hi : i ≤ 4) : F32 (16*(i:ℝ)*z) := by
  obtain ⟨n,sz,k,u,v,h⟩ := p.rep
  refine ⟨i*n,?_,k+4,by omega,by omega,?_⟩
  · have l := Nat.mul_le_mul hi (show n ≤ 4194303 by omega)
    omega
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 16*i),h,
    zpow_add₀ (by norm_num : (2:ℝ)≠0)]
  norm_num
  ring

/-- Any alignment with exponent at most 50 above the least product bit is exact. -/
theorem exact_multiple {E : ℤ} (p : Product z) (h : (2:ℝ)^E ≤ 64*|z|) (b : ℕ) :
    chop E ((b:ℝ)*z) = (b:ℝ)*z := by
  obtain ⟨n,sz,k,_,_,a⟩ := p.rep
  have pp : 0 < (2:ℝ)^k := zpow_pos (by norm_num) _
  have small : 64*|z| < (2:ℝ)^(k+28) := by
    rw [a,zpow_add₀ (by norm_num : (2:ℝ)≠0)]
    have nn : (n:ℝ) < 4194304 := by exact_mod_cast sz
    norm_num
    linarith only [mul_lt_mul_of_pos_right nn pp]
  have le : E < k+28 := by
    by_contra! bad
    exact (h.trans_lt small).not_ge (zpow_le_zpow_right₀ (by norm_num) bad)
  obtain ⟨w,hw⟩ : ∃ w : ℤ, z=(w:ℝ)*2^k := by
    rcases le_total 0 z with l|l
    · exact ⟨n,by rw [abs_of_nonneg l] at a;simpa using a⟩
    exact ⟨-(n:ℤ),by rw [abs_of_nonpos l] at a;push_cast;linarith only [a]⟩
  let m := (k-(E-50)).toNat
  have eq : (m:ℤ)+(E-50)=k := by unfold m;omega
  have val : (b:ℝ)*z=(((b:ℤ)*w*2^m:ℤ):ℝ)*quantum E := by
    rw [hw,quantum]
    push_cast
    rw [mul_assoc _ ((2:ℝ)^m),← zpow_natCast,← zpow_add₀ (by norm_num : (2:ℝ)≠0),eq]
    ring
  rw [val,chop_int]

/-- E bounds the raw product. The feedback exponent may also use the
incoming state and the carried sum. This includes every nonnegative guard count. -/
def Permitted (e j : ℕ → ℝ → ℤ) (z : ℝ) : Prop :=
  ∀ i : ℕ, i<4 → ∀ a : ℝ, z≠0 →
    (2:ℝ)^(e i a) ≤ |z| ∧ (2:ℝ)^(j i a) ≤ max |a| (16*|z|)

def copies (G : ℝ → ℝ) (e j : ℕ → ℝ → ℤ) (z : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 =>
    let a := copies G e j z i
    step G (e i a) (j i a) a (List.replicate 16 z)

theorem four_groups (near : Closest F32 G) (p : Product z) (ok : Permitted e j z)
    (hi : i ≤ 4) : copies G e j z i=16*(i:ℝ)*z := by
  induction i with
  | zero => simp [copies]
  | succ i ih =>
    rw [copies,ih (by omega)]
    by_cases zero : z=0
    · have zero' (E : ℤ) : chop E 0=0 := by simpa using chop_int E 0
      simp [zero,step,zero']
    let a := 16*(i:ℝ)*z
    have ia : |a| ≤ 64*|z| := by
      have m : (i:ℝ) ≤ 4 := by exact_mod_cast (show i ≤ 4 by omega)
      unfold a
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 16*i)]
      exact mul_le_mul_of_nonneg_right (by linarith only [m]) (abs_nonneg z)
    obtain ⟨u,v⟩ := ok i (by omega) a zero
    have ce : chop (e i a) z=z := by
      simpa using exact_multiple p (u.trans (by linarith only [abs_nonneg z])) 1
    have jf := v.trans (max_le ia (by linarith only [abs_nonneg z]))
    have cj : chop (j i a) a=a := by
      simpa [a] using exact_multiple p jf (16*i)
    have cs : chop (j i a) (16*z)=16*z := by simpa using exact_multiple p jf 16
    have sum : ((List.replicate 16 z).map (chop (e i a))).sum=16*z := by
      rw [List.map_replicate,ce,List.sum_replicate]
      norm_num
    change step G (e i a) (j i a) a (List.replicate 16 z)=_
    unfold step
    simp only [sum,if_neg (mul_ne_zero (by norm_num : (16:ℝ)≠0) zero),cj,cs]
    rw [show a+16*z=16*((↑(i+1:ℕ)):ℝ)*z by unfold a;push_cast;ring]
    exact keep near (block32 p hi)

end Rotation.Align
