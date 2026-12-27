import Rotation.SignedSample

noncomputable section
namespace Rotation.Gemm

variable {a b k : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {G e s P Q T : ℝ}

def realizes (X : Set ℝ) (K : ℝ → ℝ → ℝ) (k : ℕ) (s P Q T : ℝ) : Prop :=
  ∃ x y : Fin k → ℝ, (∀ i, x i ∈ signed X) ∧ (∀ i, y i ∈ signed X) ∧
    (∑ i, x i * y i) = s*(P-Q) ∧ (∑ i, |x i * y i|) = P+Q ∧
    (∑ i, K (x i) (y i)) = s*T

theorem realizes.add {x y p q t : ℝ} (h : realizes X K k s P Q T)
    (xx : x ∈ signed X) (yy : y ∈ signed X)
    (r : x*y = s*(p-q)) (m : |x*y| = p+q) (v : K x y = s*t) :
    realizes X K (k+1) s (P+p) (Q+q) (T+t) := by
  obtain ⟨u,w,hu,hw,rr,mm,tt⟩ := h
  let u' : Fin (k+1) → ℝ := Fin.cons x u
  let w' : Fin (k+1) → ℝ := Fin.cons y w
  refine ⟨u',w',?_,?_,?_,?_,?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [u'] using xx
    · simpa [u'] using hu j
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [w'] using yy
    · simpa [w'] using hw j
  · rw [Fin.sum_univ_succ]
    simp only [u',w',Fin.cons_zero,Fin.cons_succ,rr,r]
    ring
  · rw [Fin.sum_univ_succ]
    simp only [u',w',Fin.cons_zero,Fin.cons_succ,mm,m]
    ring
  · rw [Fin.sum_univ_succ]
    simp only [u',w',Fin.cons_zero,Fin.cons_succ,tt,v]
    ring

theorem realizes.check (h : realizes X K k s P Q T)
    (safe : signedBound X K a b k G e) (ha : 0 < a) (hb : 0 < b) (hs : |s| = 1)
    (gap : 0 < P-Q) (pm : 0 < P+Q) (hi : P+Q ≤ G*(P-Q)) :
    |T-(P-Q)| ≤ e*(P-Q) := by
  obtain ⟨x,y,hx,hy,rr,mm,tt⟩ := h
  have ab : |s*(P-Q)| = P-Q := by rw [abs_mul,hs,one_mul,abs_of_pos gap]
  have out := safe.test ha hb x y hx hy rr mm tt (by rw [ab];exact gap)
    (by rw [ab,abs_of_pos pm];exact hi)
  rwa [← mul_sub,abs_mul,hs,one_mul,ab] at out

theorem realizes.blocks {x y v w H L : ℝ} {j : ℕ} (hj : j < k) (hx : band X)
    (hs : |s| = 1) (hx₁ : x ∈ X) (hy₁ : y ∈ X) (hv : v ∈ X) (hw : w ∈ X)
    (Hdef : K x (s*y) = s*(x*y)*H) (Ldef : K v (-s*w) = -s*(v*w)*L) :
    let P := ((k:ℝ)-j)*(x*y)
    let Q := (j:ℝ)*(v*w)
    realizes X K k s P Q (P*H-Q*L) := by
  let P := ((k:ℝ)-j)*(x*y)
  let Q := (j:ℝ)*(v*w)
  let u := fun i : Fin k => if i.val < j then v else x
  let t := fun i : Fin k => if i.val < j then -s*w else s*y
  have hu : ∀ i, u i ∈ signed X := fun i => by
    unfold u
    split
    · exact hx.first hv
    · exact hx.first hx₁
  have ns : |-s| = 1 := by rwa [abs_neg]
  have ht : ∀ i, t i ∈ signed X := fun i => by
    unfold t
    split
    · exact hx.second ns hw
    · exact hx.second hs hy₁
  have rr : (∑ i, u i * t i) = s*(P-Q) := by
    rw [sum_two hj (-s*(v*w)) (s*(x*y)) (fun i => u i * t i)
      (fun i hi' => by simp only [u,t,if_pos hi'];ring)
      (fun i hi' => by simp only [u,t,if_neg (not_lt.mpr hi')];ring)]
    unfold P Q
    ring
  have mm : (∑ i, |u i * t i|) = P+Q := by
    rw [sum_two hj (v*w) (x*y) (fun i => |u i * t i|)
      (fun i hi' => by simp only [u,t,if_pos hi',mul_left_comm v (-s),abs_mul,
        ns,one_mul,abs_of_pos (hx.pos hv),abs_of_pos (hx.pos hw)])
      (fun i hi' => by simp only [u,t,if_neg (not_lt.mpr hi'),mul_left_comm x s,
        abs_mul,hs,one_mul,abs_of_pos (hx.pos hx₁),abs_of_pos (hx.pos hy₁)])]
    exact add_comm Q P
  have tt : (∑ i, K (u i) (t i)) = s*(P*H-Q*L) := by
    rw [sum_two hj (-s*(v*w)*L) (s*(x*y)*H) (fun i => K (u i) (t i))
      (fun i hi' => by simp only [u,t,if_pos hi',Ldef])
      (fun i hi' => by simp only [u,t,if_neg (not_lt.mpr hi'),Hdef])]
    unfold P Q
    ring
  exact ⟨u,t,hu,ht,rr,mm,tt⟩

end Rotation.Gemm
