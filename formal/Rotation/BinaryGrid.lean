import Rotation.GridSlots
import Rotation.FloatGrid
import Rotation.SignedCode

noncomputable section
namespace Rotation.Gemm

def binaryInputs : Set ℝ := {x | 1 ≤ x ∧ x ≤ 2 ∧ Local.F32 x}

theorem grid_point {n : ℕ} (l : 8388608 ≤ n) (h : n ≤ 16777216) :
    (n:ℝ)/8388608 ∈ binaryInputs := by
  have lo : 8388608 ≤ (n:ℝ) := by exact_mod_cast l
  have hi : (n:ℝ) ≤ 16777216 := by exact_mod_cast h
  refine ⟨by linarith,by linarith,?_⟩
  rcases h.eq_or_lt with eq|lt
  · subst n
    exact ⟨8388608,by norm_num,-22,by norm_num,by norm_num,by norm_num⟩
  · refine ⟨n,lt,-23,by norm_num,by norm_num,?_⟩
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)/8388608)]
    norm_num
    ring

theorem input_brackets : brackets binaryInputs (1/8388608) := by
  have l : (1:ℝ) ∈ binaryInputs := by
    simpa using (grid_point (n:=8388608) (by norm_num) (by norm_num))
  have h : (2:ℝ) ∈ binaryInputs := by
    convert grid_point (n:=16777216) (by norm_num) (by norm_num) using 1
    norm_num
  refine ⟨l,h,?_⟩
  intro t tl th
  rcases th.eq_or_lt with eq|lt
  · subst t
    exact ⟨2,h,2,h,by norm_num,le_rfl,le_rfl,by norm_num⟩
  let n := ⌊t*8388608⌋₊
  have small : (n:ℝ) ≤ t*8388608 := Nat.floor_le (by linarith)
  have large : t*8388608 < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have lo : 8388608 ≤ n := Nat.le_floor (by norm_num; linarith)
  have hi : n < 16777216 := by
    exact_mod_cast (show (n:ℝ) < 16777216 by linarith)
  refine ⟨_,grid_point lo hi.le,_,grid_point (n:=n+1) (by omega) (by omega),?_⟩
  push_cast
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem input_basic : band binaryInputs :=
  ⟨⟨1,input_brackets.1⟩, fun _ h => ⟨h.1,h.2.1⟩⟩

theorem scalar_floor : (2865:ℝ)/1000000000 ≤ optimum 1024 binaryInputs := by
  let r := Real.sqrt (1/2048)
  have rp : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have sq : (1:ℝ)/2048=r^2 := (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2048)).symm
  have span : Local.Band binaryInputs 2 (1/2048*r) := by
    refine ⟨input_brackets.2.1,by norm_num,by norm_num,input_basic.2,?_⟩
    intro t tl th
    obtain ⟨n,a,b,c⟩ := Local.mesh (s:=8388608) (x:=t) (l:=8388608) (h:=16777216)
      (by norm_num) (by norm_num; linarith only [tl]) (by norm_num; linarith only [th])
    exact ⟨_,grid_point a b,c.trans (by nlinarith only [sq,rp])⟩
  have v := minimax (m:=1024) (u:=1/2048) (by norm_num) (by norm_num) (by norm_num)
    le_rfl rp sq span
  exact le_trans (by nlinarith only [sq,rp]) v.2.1

end Rotation.Gemm
