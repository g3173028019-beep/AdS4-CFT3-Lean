import AdS4CFT3.MellinOddKKQuadraticWallis
/-!
# Charge-uniform second correction with explicit cubic error

Write u=1/J and w=J/(J+n). After tensor and charge normalization, the
squared primary divided by its scaling shape is uniformly
  1 + u(1−w)/4 + u²(1−w)²/32 + error,    |error| ≤ u³/16.
The bound retains finite w even when the charge path oscillates or its
ratio to spin is unbounded; no rate of convergence of either ratio
is necessary. At fixed w the would-be second correction to its
logarithm therefore cancels.
-/
namespace AdS4CFT3.MellinOddKKUniformNextProfile
open Real Set Filter
open scoped Topology
open MellinOddKKWallisEnvelope (amp shape)
open MellinOddKKQuadraticWallis
noncomputable section

def cube (a u w:ℝ):ℝ:=
  (-a/(32*(1+a*u)) + a*w^3/(32*(1+a*u*w)) -
   (1-w)*w^2/(128*(1+a*u*w)) -
   ((1-w)^2/32)*(w/4+u*w^2/(32*(1+a*u*w))))/small a (u*w)

theorem cubic_identity {a u w:ℝ} (ha:0≤a) (hu:0≤u) (hw:0≤w) :
    second a u w=(1-w)^2/32+u*cube a u w := by
  unfold second cube small;field_simp (disch:=positivity);ring

theorem small_one {a u:ℝ} (ha:0≤a) (hu:0≤u):1≤small a u := by
  unfold small;nlinarith [show 0≤u^2/(32*(1+a*u)) by positivity]

theorem cube_bound {a u w:ℝ}
    (ha:a∈Set.Icc (0:ℝ) 1) (hu:u∈Set.Icc (0:ℝ) 1) (hw:w∈Set.Icc (0:ℝ) 1) :
    |cube a u w|≤1/16 := by
  have smallFrac {x d A:ℝ} (hx:x∈Set.Icc (0:ℝ) 1) (hd:1≤d) (hp:0<A):
      0≤x/(A*d) ∧ x/(A*d)≤1/A := by
    have pos:0<d:=zero_lt_one.trans_le hd
    exact ⟨div_nonneg hx.1 (mul_pos hp pos).le,(div_le_div_iff₀ (mul_pos hp pos) hp).2
      (by simpa only [one_mul,mul_comm A] using mul_le_mul_of_nonneg_right (hx.2.trans hd) hp.le)⟩
  have one1:1≤1+a*u:=le_add_of_nonneg_right (mul_nonneg ha.1 hu.1)
  have one2:1≤1+a*u*w:=le_add_of_nonneg_right (mul_nonneg (mul_nonneg ha.1 hu.1) hw.1)
  have W2:w^2∈Set.Icc (0:ℝ) 1:=⟨pow_nonneg hw.1 _,pow_le_one₀ hw.1 hw.2⟩
  have W3:w^3∈Set.Icc (0:ℝ) 1:=⟨pow_nonneg hw.1 _,pow_le_one₀ hw.1 hw.2⟩
  have h:1-w∈Set.Icc (0:ℝ) 1:=⟨sub_nonneg.mpr hw.2,by linarith [hw.1]⟩
  have pr {r s:ℝ} (hr:r∈Set.Icc (0:ℝ) 1) (hs:s∈Set.Icc (0:ℝ) 1):r*s∈Set.Icc (0:ℝ) 1:=
    ⟨mul_nonneg hr.1 hs.1,(mul_le_of_le_one_left hs.1 hr.2).trans hs.2⟩
  have A:=smallFrac ha one1 (show (0:ℝ)<32 by norm_num)
  have B:=smallFrac (pr ha W3) one2 (show (0:ℝ)<32 by norm_num)
  have C:=smallFrac (pr h W2) one2 (show (0:ℝ)<128 by norm_num)
  have D:=smallFrac (pr hu W2) one2 (show (0:ℝ)<32 by norm_num)
  have e:0≤(1-w)^2/32:=by positivity
  have f:(1-w)^2/32≤1/32:=div_le_div_of_nonneg_right (pow_le_one₀ h.1 h.2) (by norm_num)
  have z:0≤w/4+u*w^2/(32*(1+a*u*w)):=by linarith [hw.1,D.1]
  have z':w/4+u*w^2/(32*(1+a*u*w))≤1/4+1/32:=by linarith [hw.2,D.2]
  have E₀:=mul_nonneg e z
  have E₁:=mul_le_mul f z' z (by norm_num)
  have s:=small_one ha.1 (mul_nonneg hu.1 hw.1)
  have sp:=small_pos ha.1 (mul_nonneg hu.1 hw.1)
  unfold cube
  rw [neg_div]
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ sp).2
    linarith only [A.2,B.1,C.2,E₁,s]
  · apply (div_le_iff₀ sp).2
    linarith only [A.1,B.2,C.1,E₀,s]

def target (u w:ℝ):ℝ:=1+u*(1-w)/4+u^2*(1-w)^2/32

theorem model_error {a u w:ℝ}
    (ha:a∈Set.Icc (0:ℝ) 1) (hu:u∈Set.Icc (0:ℝ) 1) (hw:w∈Set.Icc (0:ℝ) 1) :
    |small a u/small a (u*w)-target u w|≤u^3/16 := by
  rw [scaled_split ha.1 hu.1 hw.1,cubic_identity ha.1 hu.1 hw.1]
  have v:1+u*(1-w)/4+u^2*((1-w)^2/32+u*cube a u w)-target u w=u^3*cube a u w:=by unfold target;ring
  rw [v,abs_mul,abs_of_nonneg (pow_nonneg hu.1 _)]
  convert mul_le_mul_of_nonneg_left (cube_bound ha hu hw) (pow_nonneg hu.1 3) using 1 <;> ring

theorem domain {j:ℕ} (hj:0<j) (n:ℕ) :
    1/(j:ℝ)∈Set.Icc (0:ℝ) 1 ∧ shape j n∈Set.Icc (0:ℝ) 1 := by
  have pos:(0:ℝ)<j:=by exact_mod_cast hj
  have one:(1:ℝ)≤j:=by exact_mod_cast hj
  refine ⟨⟨by positivity,(div_le_one pos).2 one⟩,⟨(MellinOddKKWallisEnvelope.shape_pos hj n).le,?_⟩⟩
  unfold shape;apply (div_le_one (by positivity)).2;exact le_add_of_nonneg_right (Nat.cast_nonneg n)

/-- The central finite two-label certificate. Its ordinate is the actual
squared relative primary, not the elementary bounding ratio. -/
theorem uniform (j n:ℕ) (hj:0<j) :
    |amp j n^2/shape j n-target (1/(j:ℝ)) (shape j n)|≤(1/(j:ℝ))^3/16 := by
  have d:=domain hj n
  have e:=envelope j n
  have p:=MellinOddKKWallisEnvelope.shape_pos hj n
  have low:=div_le_div_of_nonneg_right e.1 p.le
  have up:=div_le_div_of_nonneg_right e.2 p.le
  rw [scaled_bound (by norm_num) hj n] at low
  rw [scaled_bound (by norm_num) hj n] at up
  have A:=abs_le.mp (model_error (a:=1/2) (by constructor <;> norm_num) d.1 d.2)
  have B:=abs_le.mp (model_error (a:=1/4) (by constructor <;> norm_num) d.1 d.2)
  exact abs_le.mpr ⟨by linarith [A.1],by linarith [B.2]⟩

#print axioms uniform
end
end AdS4CFT3.MellinOddKKUniformNextProfile
