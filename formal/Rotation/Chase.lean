import Rotation.Lattice

noncomputable section
namespace Rotation.Chase
open Lattice

/-- Step just beyond the previous output's error interval. The map need not
be continuous or monotone. The chosen outputs increase over a span below F. -/
theorem chase {z c F : ℝ} {n : ℕ} (L : ℝ → ℝ) (cp : 0 < c)
    (near : ∀ s ∈ Set.Ioc z (z+F), |L s - s| ≤ c)
    (room : (n:ℝ)*(2*c) < F) :
    ∃ x : Fin (n+1) → ℝ, (∀ i, x i ∈ Set.Ioc z (z+F)) ∧
      ∀ i j, i < j → L (x i) < L (x j) ∧ L (x j) - L (x i) < F := by
  let d := (F-n*(2*c))/((n:ℝ)+1)
  have dp : 0 < d := div_pos (sub_pos.mpr room) (by positivity)
  have full : d+n*(2*c+d)=F := by
    have eq := div_mul_cancel₀ (F-n*(2*c)) (by positivity : (n:ℝ)+1≠0)
    unfold d
    linarith only [eq]
  let y : ℕ → ℝ := Nat.rec (z+d) (fun _ t => L t+c+d)
  have succ (i : ℕ) : y (i+1)=L (y i)+c+d := rfl
  have H (i : ℕ) (hi : i ≤ n) :
      y i ∈ Set.Ioc z (z+F) ∧ y i ≤ z+d+i*(2*c+d) := by
    have b : z+d+i*(2*c+d) ≤ z+F := by
      have le : (i:ℝ) ≤ n := by exact_mod_cast hi
      linarith only [full,mul_le_mul_of_nonneg_right le (show 0 ≤ 2*c+d by positivity)]
    suffices m : z < y i ∧ y i ≤ z+d+i*(2*c+d) from ⟨⟨m.1,m.2.trans b⟩,m.2⟩
    clear b
    induction i with
    | zero => simp only [show y 0=z+d from rfl,Nat.cast_zero,zero_mul,add_zero]; exact ⟨by linarith,le_rfl⟩
    | succ i ih =>
      obtain ⟨lo,up⟩ := ih (by omega)
      have le : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
      have inb : y i ≤ z+F := by
        linarith only [up,full,mul_le_mul_of_nonneg_right le (show 0 ≤ 2*c+d by positivity)]
      obtain ⟨a,b⟩ := abs_le.mp (near _ ⟨lo,inb⟩)
      rw [succ,Nat.cast_succ]
      exact ⟨by linarith only [a,lo,dp], by linarith only [b,up]⟩
  refine ⟨fun i => y i.val,fun i => (H i.val (by omega)).1,?_⟩
  have inc (i j : ℕ) (ij : i < j) (jn : j ≤ n) : L (y i) < L (y j) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have h := (abs_le.mp (near _ (H _ jn).1)).1
      rw [succ] at h
      have step : L (y j) < L (y (j+1)) := by rw [succ]; linarith only [h,dp]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ij) with eq|lt
      · rw [eq]; exact step
      exact (ih lt (by omega)).trans step
  intro i j ij
  refine ⟨inc i.val j.val ij (by omega),?_⟩
  have next : L (y 0) ≤ L (y i.val) := by
    rcases Nat.eq_zero_or_pos i.val with h|h
    · rw [h]
    exact (inc _ _ h (by omega)).le
  have ub : L (y j.val) - L (y i.val) ≤ (j.val:ℝ)*(2*c+d) := by
    have pair (k : ℕ) (hk : k ≤ n) :
        L (y k) - L (y 0) ≤ (k:ℝ)*(2*c+d) := by
      induction k with
      | zero => simp
      | succ k ih =>
        have test := (abs_le.mp (near _ (H _ hk).1)).2
        rw [Nat.cast_succ]
        linarith only [test,succ k,ih (by omega)]
    have test := pair j.val (by omega)
    linarith only [next,test]
  have le : (j.val:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  dsimp only
  linarith only [full,ub,dp,mul_le_mul_of_nonneg_right le (show 0 ≤ 2*c+d by positivity)]

end Rotation.Chase
