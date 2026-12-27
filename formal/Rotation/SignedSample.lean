import Rotation.Matrix
import Rotation.Spread

noncomputable section
namespace Rotation.Gemm

variable {a b k : ℕ} {X : Set ℝ} {K : ℝ → ℝ → ℝ} {e G s : ℝ}

def signed (X : Set ℝ) : Set ℝ := {x | |x| ∈ X}

def signedBound (X : Set ℝ) (K : ℝ → ℝ → ℝ) (a b k : ℕ) (G e : ℝ) : Prop :=
  ∀ A : Mat a k, ∀ B : Mat k b, inside A (signed X) → inside B (signed X) →
    0 < fro (ref A B) → fro (mass A B) ≤ G * fro (ref A B) →
    fro (err K A B) ≤ e * fro (ref A B)

def ratios (X : Set ℝ) (K : ℝ → ℝ → ℝ) (s : ℝ) : Set ℝ :=
  {z | ∃ x ∈ X, ∃ y ∈ X, K x (s*y) = s*(x*y)*z}

theorem band.first (hx : band X) {x : ℝ} (h : x ∈ X) : x ∈ signed X := by
  change |x| ∈ X
  rwa [abs_of_pos (hx.pos h)]

theorem band.second (hx : band X) (hs : |s| = 1) {x : ℝ} (h : x ∈ X) :
    s*x ∈ signed X := by
  change |s*x| ∈ X
  rwa [abs_mul,hs,one_mul,abs_of_pos (hx.pos h)]

theorem ratio_mem (hx : band X) (hs : |s| = 1) {x y : ℝ} (h : x ∈ X) (v : y ∈ X) :
    K x (s*y) / (s*(x*y)) ∈ ratios X K s := by
  have sn : s ≠ 0 := abs_ne_zero.mp (by rw [hs]; norm_num)
  have t := mul_ne_zero sn (mul_pos (hx.pos h) (hx.pos v)).ne'
  exact ⟨x,h,y,v,(mul_div_cancel₀ _ t).symm⟩

/-- Repeat one dot product in every output entry. -/
theorem signedBound.test (safe : signedBound X K a b k G e)
    (ha : 0 < a) (hb : 0 < b) (x y : Fin k → ℝ)
    (sx : ∀ i, x i ∈ signed X) (sy : ∀ i, y i ∈ signed X)
    {R M T : ℝ} (r : (∑ i, x i * y i) = R) (m : (∑ i, |x i * y i|) = M)
    (t : (∑ i, K (x i) (y i)) = T)
    (p : 0 < |R|) (bound : |M| ≤ G * |R|) : |T-R| ≤ e * |R| := by
  have c : 0 < Real.sqrt ((a:ℝ)*b) := by positivity
  have h := safe (fun _ i => x i) (fun i _ => y i) (fun _ i => sx i) (fun i _ => sy i)
  unfold err mass ref prod at h
  simp only [r,m,t,fro_const] at h
  rw [mul_left_comm G,mul_le_mul_iff_right₀ c,mul_left_comm e,mul_le_mul_iff_right₀ c] at h
  exact h (mul_pos c p) bound

theorem signedBound.single (safe : signedBound X K a b k G e)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : band X) (hG : 1 ≤ G)
    (hs : |s| = 1) {z : ℝ} (hz : z ∈ ratios X K s) : |z-1| ≤ e := by
  obtain ⟨x,h,y,v,defz⟩ := hz
  have hxy := mul_pos (hx.pos h) (hx.pos v)
  have z0 : 0 < (k:ℝ)*(x*y) := by positivity
  have eq : |(k:ℝ)*(s*(x*y))| = k*(x*y) := by
    rw [abs_mul,Nat.abs_cast,abs_mul,hs,one_mul,abs_of_pos hxy]
  have win := safe.test ha hb (fun _ => x) (fun _ => s*y)
    (fun _ => hx.first h) (fun _ => hx.second hs v)
    (R:=k*(s*(x*y))) (M:=k*(x*y)) (T:=k*(s*(x*y))*z)
    (by simp [mul_left_comm x s])
    (by simp [mul_left_comm x s,abs_mul,hs,abs_of_pos (hx.pos h),abs_of_pos (hx.pos v)])
    (by simp [defz,mul_assoc])
    (by rwa [eq])
    (by rw [eq,abs_of_pos z0]; exact le_mul_of_one_le_left z0.le hG)
  rw [← (mul_sub_one _ _),abs_mul,eq,mul_comm e] at win
  exact (mul_le_mul_iff_right₀ z0).mp win

theorem sum_two {j : ℕ} (h : j < k) (v w : ℝ) (F : Fin k → ℝ)
    (first : ∀ i, i.val < j → F i = v) (last : ∀ i, j ≤ i.val → F i = w) :
    ∑ i, F i = (j:ℝ)*v + ((k:ℝ)-j)*w := by
  let f := fun t : ℕ => if t < j then v else w
  have eq : (∑ i, F i) = ∑ i : Fin k, f i.val := by
    apply Finset.sum_congr rfl
    intro i _
    unfold f
    split
    · exact first i (by assumption)
    · exact last i (by omega)
  have r : (∑ i ∈ Finset.range j, f i) = j*v := by
    suffices (∑ i ∈ Finset.range j, f i) = ∑ _i ∈ Finset.range j, v by simpa using this
    exact Finset.sum_congr rfl (fun _ hi => if_pos (Finset.mem_range.mp hi))
  have l : (∑ i ∈ Finset.range (k-j), f (j+i)) = ((k:ℝ)-j)*w := by
    suffices (∑ i ∈ Finset.range (k-j), f (j+i)) = ∑ _i ∈ Finset.range (k-j), w by
      simpa [Nat.cast_sub h.le] using this
    exact Finset.sum_congr rfl (fun _ _ => if_neg (by omega))
  rw [eq,← Finset.sum_range f,← r,← l,← Finset.sum_range_add,Nat.add_sub_of_le h.le]

theorem signedBound.opposed (safe : signedBound X K a b k G e)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hx : band X) (hG : 1 ≤ G)
    (hs : |s| = 1) :
    ∀ H ∈ ratios X K s, ∀ L ∈ ratios X K (-s),
    |(factor k G+1)*H-(factor k G-1)*L-2| ≤ 2*e := by
  intro H h L l
  have base := safe.single ha hb hk hx hG hs h
  obtain ⟨x,hx₁,y,hy₁,Hdef⟩ := h
  obtain ⟨v,hv,w,hw,Ldef⟩ := l
  obtain ⟨j,hj,gap,hi,lo⟩ := floor_mix hk hG (hx.pair hx₁ hy₁) (hx.pair hv hw)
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
  have hxy := mul_pos (hx.pos hx₁) (hx.pos hy₁)
  have hvw := mul_pos (hx.pos hv) (hx.pos hw)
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
  have non : 0 ≤ Q := mul_nonneg (by positivity) hvw.le
  have pm : 0 < P+Q := by change 0 < P-Q at gap; linarith only [non,gap]
  have ab : |s*(P-Q)| = P-Q := by rw [abs_mul,hs,one_mul,abs_of_pos gap]
  have out := safe.test ha hb u t hu ht rr mm tt (by rw [ab];exact gap)
    (by rw [ab,abs_of_pos pm];exact hi)
  rw [← mul_sub,abs_mul,hs,one_mul,ab] at out
  exact interpolate gap (factor_ge k G) lo base out

end Rotation.Gemm
