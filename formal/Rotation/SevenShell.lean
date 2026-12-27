import Rotation.Rounded

/-! A seven-step binary32 diagonal tolerance at y = 9/8.  The integer search only uses
necessary conditions.  The two square comparisons in each row verify the
proposed root, so no property of the iteration is assumed. -/
namespace Rotation.Shell.Seven
open Local

def proposal (m : ℕ) : ℕ :=
  let f := step (1358955456 - 256*m*m)
  let g := fun x => f (f (f (f x)))
  g (g (g 32768))

def row (m : ℕ) : Bool :=
  let z := proposal m
  let s := 256*m*m
  decide (s+z*z ≤ 1358955456 ∧ 1358955456 < s+(z+1)*(z+1) ∧
    (1358953536 ≤ s+z*z → ¬ ((2048 ≤ m → 2 ∣ m) ∧ permitted (2*z))))

def check : ℕ → Bool
  | 0 => true
  | n+1 => row (1629+n) && check n

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2500000 in
theorem certificate : check 674 = true := by decide +kernel

theorem all_rows (i m : ℕ) (pass : check i = true) (mi : 1629 ≤ m) (ma : m < 1629+i) :
    row m = true := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [check,Bool.and_eq_true] at pass
    by_cases e : m=1629+i
    · exact e.symm ▸ pass.1
    exact ih pass.2 (by omega)

theorem excluded {m n : ℕ} (ml : 1629 ≤ m) (mh : m ≤ 2302) (nl : 1535 ≤ n)
    (ok : (2048 ≤ m → 2 ∣ m) ∧ permitted (2*n)) (lo : 1358953536 ≤ 256*m*m+n*n)
    (hi : 256*m*m+n*n ≤ 1358955456) : False := by
  have cert := all_rows 674 m certificate ml (by omega)
  unfold row at cert
  dsimp only at cert
  obtain ⟨up,down,finish⟩ := of_decide_eq_true cert
  have e : proposal m=n := by
    rcases lt_trichotomy (proposal m) n with lt|eq|gt
    · have bad := Nat.mul_self_le_mul_self (show proposal m+1 ≤ n by omega)
      omega
    · exact eq
    have bad := Nat.mul_self_le_mul_self (show n+1 ≤ proposal m by omega)
    have plus : (n+1)*(n+1)=n*n+2*n+1 := by ring
    omega
  rw [e] at finish
  exact finish lo ok

theorem aligned {a b : ℝ} (fa : F16 a) (fb : F16 b) (ba : b ≤ a)
    (bp : 0 ≤ b) (aa : |81/64-(a^2+b^2)| ≤ 15/16777216) : a=9/8 ∧ b ≤ 1/1024 := by
  obtain ⟨hi,lo⟩ := abs_le.mp aa
  have lb : 1629 ≤ 2048*a := by
    nlinarith only [bp,ba,lo,pow_le_pow_left₀ bp ba 2]
  obtain ⟨m,ma⟩ := integral (s:=2048) fa (-11) (by norm_num) (by linarith) (by norm_num)
  have ml : 1629 ≤ m := by exact_mod_cast (show 1629 ≤ (m:ℝ) by linarith)
  by_cases big : 2304 ≤ m
  · have t : m < 2305 := by
      exact_mod_cast (show (m:ℝ) < 2305 by nlinarith only [ma,hi,sq_nonneg b])
    rw [show m=2304 by omega] at ma
    norm_num at ma
    have ay : a=9/8 := by linarith
    rw [ay] at hi
    exact ⟨ay,by nlinarith only [hi]⟩
  have mh : m ≤ 2302 := by
    by_contra! bad
    rw [show m=2303 by omega] at ma
    norm_num at ma
    exact between (s:=1024) (-10) (k:=1151) fa (by norm_num) (by norm_num)
      (by norm_num) (by norm_num;linarith) (by norm_num;linarith)
  have ah : 2048*a ≤ 2302 := by rw [ma];exact_mod_cast mh
  have bl : 1535 ≤ 32768*b := by nlinarith only [lo,ah,lb,bp]
  obtain ⟨n,nb⟩ := integral (s:=32768) fb (-15) (by norm_num) (by linarith) (by norm_num)
  have nl : 1535 ≤ n := by exact_mod_cast (show 1535 ≤ (n:ℝ) by linarith)
  have small : 1358953536 ≤ 256*m*m+n*n := by
    exact_mod_cast (show (1358953536:ℝ) ≤ 256*m*m+n*n by rw [← ma,← nb];linarith only [lo])
  have high : 256*m*m+n*n ≤ 1358955456 := by
    exact_mod_cast (show (256:ℝ)*m*m+n*n ≤ 1358955456 by rw [← ma,← nb];linarith only [hi])
  have even : 2048 ≤ m → 2 ∣ m := by
    intro eq
    have bound : (2048:ℝ) ≤ m := by exact_mod_cast eq
    obtain ⟨k,hk⟩ := integral (s:=1024) fa (-10) (by norm_num) (by linarith) (by norm_num)
    have mk : m=2*k := by exact_mod_cast (show (m:ℝ)=2*k by linarith)
    exact ⟨k,mk⟩
  have ticks := spaced_tick (n:=2*n) fb (by push_cast; linarith only [nb])
  exact (excluded ml mh nl ⟨even,ticks⟩ small high).elim
end Rotation.Shell.Seven
