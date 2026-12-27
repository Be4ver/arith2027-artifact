import Rotation.TickAxis
noncomputable section
namespace Rotation.Ticks
open Lattice
variable {m : ℕ} {u a b z p q : ℝ}

theorem unseen (g : Grid m u) (bp : 0 ≤ b) (bh : b ≤ u/2)
    (atZ : |z-(1+u)| ≤ u/1000) (wp : Word m p) :
    9/10*u ≤ |p+b*q-z| ∨ 9/10*u ≤ |p^2+q^2-z^2| := by
  have up := g.up
  have zo := abs_le.mp atZ
  have zl : 1 ≤ z := by linarith only [zo.1,up]
  have zh : z ≤ 101/100 := by linarith only [zo.2,g.small]
  by_contra! bad
  have d := abs_lt.mp bad.1
  have d₁ := (abs_lt.mp bad.2).2
  have norm : (q-z*b)^2 ≤ (15/100)^2 := by
    have sq := mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans zl) zh 2)
      (pow_le_pow_left₀ bp bh 2) (sq_nonneg _) (by norm_num)
    have h := mul_le_mul_of_nonneg_left d.1.le (zero_le_one.trans zl)
    linarith only [d₁,sq,h,sq_nonneg (p-z),mul_le_mul_of_nonneg_right zh up.le,
      pow_le_pow_left₀ up.le g.small 2,g.small]
  have t : |q-z*b| ≤ 15/100 := by nlinarith only [norm,sq_abs (q-z*b)]
  have l : |q| ≤ 16/100 := by
    have c := mul_le_mul zh bh bp (by norm_num)
    have te := absErr t
    rw [abs_of_nonneg (mul_nonneg (zero_le_one.trans zl) bp)] at te
    linarith only [te,c,g.small]
  have v := abs_le.mp (mulAbs (show |b| ≤ u/2 by rwa [abs_of_nonneg bp]) l)
  have pl : 1 < p := by linarith only [d.1,v.2,zo.1,up]
  have ph : p < 1+2*u := by linarith only [d.2,v.1,zo.2,up]
  have on : On (2*u) 1 := ⟨m,by rw [Int.cast_natCast];linarith only [g.unit]⟩
  have z0 := ((g.big wp pl.le).sub on).zero (by rw [abs_of_pos (sub_pos.mpr pl)];linarith only [ph])
  linarith only [z0,pl]

theorem sorted (g : Grid m u) (wa : Word m a) (ord : b ≤ a) (bp : 0 ≤ b)
    (norm : |a^2+b^2-1| ≤ u^2/4) {P Q : ℝ → ℝ} (tests : Tests m u a b P Q)
    (atZ : |z-(1+u)| ≤ u/1000) (wp : Word m p) :
    9/10*u ≤ |a*p+b*q-z| ∨ 9/10*u ≤ |p^2+q^2-z^2| := by
  obtain ⟨e,bh⟩ := force_axis g wa ord bp norm tests
  rw [e,one_mul]
  exact unseen g bp bh atZ wp

theorem ordered (g : Grid m u) (wa : Word m a) (ord : |b| ≤ |a|)
    (norm : |a^2+b^2-1| ≤ u^2/4) {P Q : ℝ → ℝ} (tests : Tests m u a b P Q)
    (atZ : |z-(1+u)| ≤ u/1000) (wp : Word m p) :
    9/10*u ≤ |a*p+b*q-z| ∨ 9/10*u ≤ |p^2+q^2-z^2| := by
  let ref (a z : ℝ) := if a < 0 then -z else z
  have wref {z : ℝ} (a : ℝ) (h : Word m z) : Word m (ref a z) := by
    unfold ref
    split
    · rcases h with h|⟨n,k,l,r,v⟩
      · left;simp [h]
      exact .inr ⟨n,k,l,r,by rwa [abs_neg]⟩
    exact h
  have lem (a z : ℝ) : |a| * ref a z=a*z := by
    unfold ref
    split
    · rename_i h
      rw [abs_of_neg h,neg_mul_neg]
    rename_i h
    rw [abs_of_nonneg (not_lt.mp h)]
  have sq (a z : ℝ) : (ref a z)^2=z^2 := by unfold ref;split <;> simp
  have e : ref a a=|a| := by
    unfold ref
    split
    · rename_i ha;rw [abs_of_neg ha]
    rename_i ha;rw [abs_of_nonneg (not_lt.mp ha)]
  have tt : Tests m u |a| |b| (fun x => ref a (P x)) (fun x => ref b (Q x)) := by
    intro x test
    obtain ⟨v,w,t⟩ := tests x test
    refine ⟨wref a v,wref b w,?_,?_⟩
    · simpa only [lem] using t.linear
    simpa only [sq] using t.square
  have out := sorted g (by rw [← e];exact wref a wa) ord (abs_nonneg b)
    (by rwa [sq_abs,sq_abs]) tt atZ (wref a wp) (q:=ref b q)
  simpa only [lem,sq] using out

/-- Seven approximate equalities on four dyadic anchors force a large
absolute error at one of the two additional products. No sign convention. -/
theorem seven_tests (g : Grid m u) (wa : Word m a) (wb : Word m b)
    (norm : |a^2+b^2-1| ≤ u^2/4) {P Q : ℝ → ℝ} (tests : Tests m u a b P Q)
    (atZ : |z-(1+u)| ≤ u/1000) (wp : Word m p) (wq : Word m q) :
    9/10*u ≤ |a*p+b*q-z| ∨ 9/10*u ≤ |p^2+q^2-z^2| := by
  rcases le_total |b| |a| with h|h
  · exact ordered g wa h norm tests atZ wp
  have t : Tests m u b a Q P := by
    intro x hx
    obtain ⟨v,w,ok⟩ := tests x hx
    refine ⟨w,v,?_,?_⟩
    · rw [add_comm (b*Q x)];exact ok.linear
    rw [add_comm (Q x^2)];exact ok.square
  rw [add_comm (a*p),add_comm (p^2)]
  exact ordered g wb h (by rwa [add_comm (b^2)]) t atZ wq

end Rotation.Ticks
