import Rotation.Lattice

noncomputable section
namespace Rotation.Window
open Lattice

/-- A nonconstant sequence of separated real outputs cannot approximate
every point of a nontrivial interval more closely than half a gap.
Only the output values are constrained, with no regularity of the map. -/
theorem separation {x y c F : ℝ} (v : ℝ → ℝ)
    (wide : 2*c < y-x)
    (sep : ∀ s ∈ Set.Icc x y, ∀ t ∈ Set.Icc x y, v s = v t ∨ F ≤ |v s-v t|)
    (near : ∀ s ∈ Set.Icc x y, |v s - s| ≤ c) (cp : 0 < c) : F ≤ 2*c := by
  by_contra! bad
  have pos : 0 < F-2*c := by linarith
  have xy : x < y := by linarith
  obtain ⟨n,hn⟩ := exists_nat_gt ((y-x)/(F-2*c))
  have np : 0 < (n:ℝ) := lt_trans (div_pos (by linarith) pos) hn
  rw [div_lt_iff₀ pos] at hn
  let d := (y-x)/(n:ℝ)
  have dp : 0 < d := div_pos (by linarith) np
  have ds : d < F-2*c := (div_lt_iff₀ np).mpr (by linarith)
  have fin : x+n*d = y := by
    dsimp [d]
    field_simp
    ring
  have inside (i : ℕ) (hi : i ≤ n) : x+i*d ∈ Set.Icc x y := by
    have le : (i:ℝ) ≤ n := by exact_mod_cast hi
    exact ⟨le_add_of_nonneg_right (by positivity),
      (add_le_add_left (mul_le_mul_of_nonneg_right le dp.le) x).trans fin.le⟩
  have const (i : ℕ) (hi : i ≤ n) : v (x+i*d) = v x := by
    induction i with
    | zero => simp
    | succ i ih =>
      have left := inside i (by omega)
      have right := inside (i+1) hi
      apply Eq.trans _ (ih (by omega))
      rcases sep _ right _ left with h|h
      · exact h
      exfalso
      obtain ⟨b₁,b₂⟩ := abs_le.mp (near _ left)
      obtain ⟨e₁,e₂⟩ := abs_le.mp (near _ right)
      apply not_lt_of_ge h
      apply abs_lt.mpr
      push_cast at *
      constructor <;> linarith
  have q := const n le_rfl
  rw [fin] at q
  have f := (abs_le.mp (near y ⟨xy.le,le_rfl⟩)).1
  rw [q] at f
  linarith only [wide, f, (abs_le.mp (near x ⟨le_rfl,xy.le⟩)).2]

/-- A strip narrower than two first-channel steps forces a subinterval
with just one first-channel value. Therefore the second-channel spacing
cannot exceed twice the error. -/
theorem one_word {l h A B D F c a : ℝ} (P V : ℝ → ℝ)
    (ap : 0 < A) (dp : 0 < D) (cp : 0 < c) (ab : A ≤ B)
    (space : D + 4*A*c ≤ A*(h-l)) (width : (B-A)*h+4*B*c < 2*D)
    (strip : ∀ x ∈ Set.Icc l h, A*x ≤ P x ∧ P x ≤ B*x)
    (grid : ∀ x ∈ Set.Icc l h, On D (P x))
    (sep : ∀ x ∈ Set.Icc l h, ∀ y ∈ Set.Icc l h, V x = V y ∨ F ≤ |V x-V y|)
    (near : ∀ x ∈ Set.Icc l h, |a*P x+V x-x| ≤ c) : F ≤ 2*c := by
  let n := ⌊A*l/D⌋+1
  have h₁ : A*l/D < n := by
    dsimp [n]
    push_cast
    exact Int.lt_floor_add_one _
  have h₂ : (n:ℝ) ≤ A*l/D+1 := by
    dsimp [n]
    push_cast
    exact add_le_add_right (Int.floor_le _) 1
  rw [div_lt_iff₀ dp] at h₁
  have h₃ : (n:ℝ)-1 ≤ A*l/D := by linarith
  rw [le_div_iff₀ dp] at h₃
  let z := n*D/A
  have za : A*z=n*D := mul_div_cancel₀ _ ap.ne'
  have lz : l < z := lt_of_mul_lt_mul_left (by rw [za]; linarith) ap.le
  have zh : z+4*c ≤ h := le_of_mul_le_mul_left (by linarith only [za,space,h₃]) ap
  have inside {x : ℝ} (hx : x ∈ Set.Icc (z+c) (z+4*c)) : x ∈ Set.Icc l h :=
    ⟨by linarith only [hx.1,lz,cp],hx.2.trans zh⟩
  have fixed {x : ℝ} (hx : x ∈ Set.Icc (z+c) (z+4*c)) : P x = ((n:ℝ)+1)*D := by
    obtain ⟨lo,hi⟩ := strip x (inside hx)
    have ax := mul_lt_mul_of_pos_left (show z < x by linarith only [hx.1,cp]) ap
    have bx := mul_le_mul_of_nonneg_left (inside hx).2 (sub_nonneg.mpr ab)
    have az := mul_le_mul_of_nonneg_left hx.2 ap.le
    have big := mul_le_mul_of_nonneg_right ab cp.le
    have close : |P x-((n:ℝ)+1)*D| < D := by
      apply abs_lt.mpr
      constructor <;> linarith only [lo,hi,za,ax,bx,az,big,width]
    have on : On D (((n:ℝ)+1)*D) := ⟨n+1, by push_cast; rfl⟩
    exact sub_eq_zero.mp (((grid x (inside hx)).sub on).zero close)
  apply separation (x:=z+c) (y:=z+4*c) (fun x => a*P x+V x) (by linarith) _ _ cp
  · intro x hx y hy
    dsimp only
    rw [fixed hx, fixed hy, add_sub_add_left_eq_sub]
    rcases sep _ (inside hx) _ (inside hy) with q|q
    · left; rw [q]
    · exact Or.inr q
  · intro x hx
    exact near x (inside hx)

/-- Algebra of the two one-word tests at the limiting binade edges. -/
theorem edges {W B c L : ℝ} (cp : 0 < c) (lo : 1 ≤ L) (hi : L ≤ 2)
    (first : 2 ≤ W) (scale : W^2=4*c*B) (count : B ≤ c*W)
    (edge₁ : W < 4 → B*L ≤ 2*c)
    (edge₂ : W*L < 4 → B ≤ c) : 1 ≤ c := by
  by_contra! small
  have wp : 0 < W := by linarith
  have lp : 0 < L := by linarith
  have cc : c*c < 1 := by nlinarith
  have w4 : W < 4 := by
    apply lt_of_mul_lt_mul_right _ wp.le
    linarith only [scale,mul_le_mul_of_nonneg_left count cp.le,
      mul_lt_mul_of_pos_right cc wp]
  have wL : 4 ≤ W*L := by
    by_contra! bad
    nlinarith only [first,scale,mul_le_mul_of_nonneg_left (edge₂ bad) cp.le,cc]
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4) wL 2
  linarith only [sq,congrArg (fun z : ℝ => z*L^2) scale,
    mul_le_mul_of_nonneg_left (edge₁ w4) (mul_pos cp lp).le,
    mul_lt_mul_of_pos_right cc lp, hi]

end Rotation.Window
