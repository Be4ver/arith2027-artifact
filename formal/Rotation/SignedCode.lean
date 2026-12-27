import Rotation.SignedSample
import Rotation.Minimax

noncomputable section
namespace Rotation.Gemm

variable {a b k m : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {e G s : ℝ}

def legal (m : ℕ) (X : Set ℝ) (K : ℝ → ℝ → ℝ) : Prop :=
  ∃ f g h j : ℝ → ℝ, ∃ w z : ℝ,
    (∀ x ∈ X, Word m (f x)) ∧ (∀ x ∈ X, Word m (g x)) ∧
    (∀ x ∈ X, Word m (h x)) ∧ (∀ x ∈ X, Word m (j x)) ∧
    ∀ x ∈ X, ∀ y ∈ X, K x y = w*f x*h y+z*g x*j y

def scalarBounds (m : ℕ) (X : Set ℝ) : Set ℝ := admissible m X (fun x y => |x*y|)
def optimum (m : ℕ) (X : Set ℝ) : ℝ := sInf (scalarBounds m X)

theorem scalar_iff : e ∈ scalarBounds m X ↔
    ∃ K, legal m X K ∧ ∀ x ∈ X, ∀ y ∈ X, |K x y-x*y| ≤ e*|x*y| := by
  constructor
  · rintro ⟨f,g,h,j,w,z,F,G',H,J,ok⟩
    exact ⟨fun x y => w*f x*h y+z*g x*j y,⟨f,g,h,j,w,z,F,G',H,J,fun _ _ _ _ => rfl⟩,ok⟩
  · rintro ⟨K,⟨f,g,h,j,w,z,F,G',H,J,equ⟩,ok⟩
    refine ⟨f,g,h,j,w,z,F,G',H,J,?_⟩
    intro x xx y yy
    rw [← equ x xx y yy]
    exact ok x xx y yy

theorem positive_values (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : band X) :
    {e : ℝ | ∃ K, legal m X K ∧
      ∀ A : Mat a k, ∀ B : Mat k b, inside A X → inside B X →
        fro (err K A B) ≤ e * fro (ref A B)} = scalarBounds m X := by
  ext e
  simp only [Set.mem_setOf_eq,scalar_iff,positive_equiv ha hb hk hx]

theorem scalar_nn (hx : band X) (he : e ∈ scalarBounds m X) : 0 ≤ e := by
  obtain ⟨_,_,h⟩ := scalar_iff.mp he
  obtain ⟨x,xx⟩ := hx.1
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (h x xx x xx))
    (abs_pos.mpr (mul_pos (hx.pos xx) (hx.pos xx)).ne')

theorem legal_zero : legal m X (fun _ _ => 0) := by
  have z : ∀ x ∈ X, Word m 0 := fun _ _ => Or.inl rfl
  exact ⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0,0,0,z,z,z,z,by simp⟩

theorem scalar_one : 1 ∈ scalarBounds m X :=
  scalar_iff.mpr ⟨_,legal_zero,by simp⟩

theorem optimum_nn (hx : band X) : 0 ≤ optimum m X :=
  le_csInf ⟨_,scalar_one⟩ (fun _ he => scalar_nn hx he)

def sgn (x : ℝ) := if 0 ≤ x then (1:ℝ) else -1

theorem sgn_abs (x : ℝ) : sgn x * |x| = x := by
  unfold sgn
  split
  · next h => rw [abs_of_nonneg h,one_mul]
  · next h => rw [abs_of_neg (not_le.mp h),neg_one_mul,neg_neg]

theorem abs_sgn (x : ℝ) : |sgn x| = 1 := by
  unfold sgn
  split <;> norm_num

def extend (K : ℝ → ℝ → ℝ) (x y : ℝ) := sgn x * sgn y * K |x| |y|

theorem legal.extend_code (h : legal m X K) : legal m (signed X) (extend K) := by
  obtain ⟨f,g,i,j,w,z,F,G',I,J,ok⟩ := h
  let lift := fun (f : ℝ → ℝ) (x : ℝ) => sgn x * f |x|
  have copy (t : ℝ → ℝ) (ht : ∀ x ∈ X, Word m (t x)) :
      ∀ x ∈ signed X, Word m (lift t x) := by
    intro x hx
    unfold lift
    rcases ht |x| hx with z|⟨n,l,h1,h2,h3⟩
    · exact Or.inl (by rw [z,mul_zero])
    · exact Or.inr ⟨n,l,h1,h2,by rw [abs_mul,abs_sgn,one_mul,h3]⟩
  refine ⟨lift f,lift g,lift i,lift j,w,z,copy _ F,copy _ G',copy _ I,copy _ J,?_⟩
  intro x hx y hy
  unfold extend lift
  rw [ok _ hx _ hy]
  ring

theorem extend_safe (he : 0 ≤ e)
    (h : ∀ x ∈ X, ∀ y ∈ X, |K x y-x*y| ≤ e*|x*y|) :
    signedBound X (extend K) a b k G (e*G) := by
  have ok : ∀ x ∈ signed X, ∀ y ∈ signed X, |extend K x y - x*y| ≤ e*|x*y| := by
    intro x xx y yy
    have ident : extend K x y - x*y = sgn x * sgn y * (K |x| |y| - |x| * |y|) := by
      unfold extend
      rw [mul_sub,show sgn x*sgn y*(|x| * |y|) = sgn x*|x| * (sgn y*|y|) by ring,
        sgn_abs,sgn_abs]
    rw [ident,abs_mul,abs_mul,abs_sgn,abs_sgn,one_mul,one_mul]
    simpa only [abs_mul,abs_abs] using h _ xx _ yy
  intro A B hA hB _ cap
  rw [mul_assoc]
  exact (transfer he ok hA hB).trans (mul_le_mul_of_nonneg_left cap he)

theorem legal.rescale (h : legal m (signed X) K) (hx : band X) (hs : |s| = 1)
    (c : ℝ) (ok : ∀ z ∈ ratios X K s, |c*z-1| ≤ e) :
    e ∈ scalarBounds m X := by
  obtain ⟨f,g,i,j,w,v,F,G',I,J,equ⟩ := h
  refine ⟨f,g,fun y => i (s*y),fun y => j (s*y),c*w/s,c*v/s,
    fun _ t => F _ (hx.first t),fun _ t => G' _ (hx.first t),
    fun _ t => I _ (hx.second hs t),fun _ t => J _ (hx.second hs t),?_⟩
  intro x xx y yy
  have sn : s ≠ 0 := abs_ne_zero.mp (by rw [hs]; norm_num)
  have xn := (hx.pos xx).ne'
  have yn := (hx.pos yy).ne'
  have test := mul_le_mul_of_nonneg_right
    (ok _ (ratio_mem (K:=K) hx hs xx yy)) (abs_nonneg (x*y))
  rw [← abs_mul,equ _ (hx.first xx) _ (hx.second hs yy)] at test
  refine le_trans (le_of_eq ?_) test
  congr 1
  field_simp

theorem lower_signed (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : band X)
    (hg : 1 ≤ G) (scheme : legal m (signed X) K) (he : 0 ≤ e)
    (safe : signedBound X K a b k G e) : min 1 (factor k G * optimum m X) ≤ e := by
  by_contra! bad
  obtain ⟨e1,small⟩ := lt_min_iff.mp bad
  have ge := factor_ge k G
  have sl : e/factor k G < optimum m X := by
    rw [div_lt_iff₀ (by linarith : 0 < factor k G),mul_comm]
    exact small
  have pair (t : ℝ) (ht : |t| = 1) :
      ∃ H ∈ ratios X K t, ∃ L ∈ ratios X K t, e*(H+L) < factor k G*(H-L) := by
    obtain ⟨x,xx⟩ := hx.1
    apply spread ⟨_,ratio_mem hx ht xx xx⟩ he e1 ge
    · intro z hz
      linarith only [(abs_le.mp (safe.single ha hb hk hx hg ht hz)).1]
    · intro c h
      exact sl.not_ge (csInf_le ⟨0,fun _ h' => scalar_nn hx h'⟩ (scheme.rescale hx ht c h))
  have hp : |(1:ℝ)| = 1 := abs_one
  have hn : |(-1:ℝ)| = 1 := by norm_num
  apply combine_signs he e1 (pair 1 hp) (pair (-1) hn)
  · exact safe.opposed ha hb hk hx hg hp
  · simpa only [neg_neg] using safe.opposed ha hb hk hx hg hn

end Rotation.Gemm
