import AdS4CFT3.AnnularHRTLorentzGram
import AdS4CFT3.AnnularRTDisconnectedCaps
import AdS4CFT3.AnnularRTAngularArea

/-!
# A nonstatic maximin slice and its genuine vacuum cap area

The achronal Cauchy graph T=τ+λ(z−δ), |λ|<1, meets the full circular
cutoff plane at the prescribed lab time. Its pullback on a lifted
hemisphere is not the Euclidean RT density: it is exactly
√[b²(1−λ²)+λ²z²]/z². The finite inner cutoff is essential when
comparing different slices; their individual divergences can differ.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularHRT
open AdS4CFT3.AnnularRT

def radialTilt (τ δ k : ℝ) (K : k^2≤1) : TimeGraph where
  time := fun p=>τ+k*(p.z-δ)
  slope := fun _=>⟨0,0,k⟩
  differential := by
    intro f v s h _
    have D := (((h.z.sub_const δ).const_mul k).const_add τ)
    simpa only [dot3,zero_mul,zero_add] using D
  achronal := by intro p _; simpa [dot3,norm3,pow_two] using K

theorem tilt_pins_full_plane (τ δ k : ℝ) (K : k^2≤1) (p : UpperCoord) (Z : p.z=δ) :
    (radialTilt τ δ k K).time p=τ := by simp [radialTilt,Z]

def capPoint (b z φ : ℝ) := cylindricalPoint (hemisphereR b z) z φ
def capVert (b z φ : ℝ) := spinTangent (hemisphereR b z) φ (-z/hemisphereR b z) 1 0
def capLong (b z φ : ℝ) := spinTangent (hemisphereR b z) φ 0 0 1

theorem exact_cap_jets {b z : ℝ} (Z : z∈Ioo (0:ℝ) b) (φ : ℝ) :
    VelocityAt (fun h=>capPoint b h φ) (capVert b z φ) z ∧ VelocityAt (capPoint b z) (capLong b z φ) φ := by
  have D := hemisphereR_deriv Z
  constructor
  · refine ⟨?_,?_,hasDerivAt_id' z⟩
    · simpa [capPoint,cylindricalPoint,capVert,spinTangent] using D.mul_const (cos φ)
    · simpa [capPoint,cylindricalPoint,capVert,spinTangent] using D.mul_const (sin φ)
  · refine ⟨?_,?_,hasDerivAt_const φ z⟩
    · apply ((hasDerivAt_cos φ).const_mul (hemisphereR b z)).congr_deriv; simp [capLong,spinTangent]
    · apply ((hasDerivAt_sin φ).const_mul (hemisphereR b z)).congr_deriv; simp [capLong,spinTangent]

def tiltedCapDensity (b k z : ℝ) := sqrt (b^2*(1-k^2)+k^2*z^2)/z^2

theorem tilted_cap_pullback {b z : ℝ} (Z : z∈Ioo (0:ℝ) b) (τ δ k φ : ℝ) (K : k^2≤1) :
    (radialTilt τ δ k K).density (capPoint b z φ) (capVert b z φ) (capLong b z φ)=tiltedCapDensity b k z := by
  have rp := sqrt_pos.mpr (hemi_pos Z)
  have rr : hemisphereR b z^2=b^2-z^2 := sq_sqrt (hemi_pos Z).le
  rw [graph_density_formula _ (show 0<(capPoint b z φ).z from Z.1)]
  have X : dot3 ((radialTilt τ δ k K).slope (capPoint b z φ)) (capVert b z φ)=k := by simp [dot3,radialTilt,capVert,spinTangent]
  have Y : dot3 ((radialTilt τ δ k K).slope (capPoint b z φ)) (capLong b z φ)=0 := by simp [dot3,radialTilt,capLong,spinTangent]
  rw [X,Y]
  have E : covariantGram (capVert b z φ) (capLong b z φ) k 0=b^2*(1-k^2)+k^2*z^2 := by
    unfold covariantGram norm3 capVert capLong; simp only [spinning_inner]
    have h : hemisphereR b z≠0 := rp.ne'
    field_simp [h]
    linear_combination (norm:=ring_nf) -(k^2-1)*hemisphereR b z^2*rr
  rw [E]; rfl

def normalTiltFactor (k : ℝ) := sqrt (1-k^2)
def tiltRemainder (b k z : ℝ) := k^2/(sqrt (b^2*(1-k^2)+k^2*z^2)+b*normalTiltFactor k)

theorem tilt_exact_subtraction {b k z : ℝ} (bp : 0<b) (K : k^2<1) (nz : z≠0) :
    tiltedCapDensity b k z=b*normalTiltFactor k/z^2+tiltRemainder b k z := by
  have p : 0<normalTiltFactor k := sqrt_pos.mpr (sub_pos.mpr K)
  have q : 0≤b^2*(1-k^2)+k^2*z^2 := add_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr K.le)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  let R := sqrt (b^2*(1-k^2)+k^2*z^2)
  have rn : 0≤R := sqrt_nonneg _
  have Rs : R^2=b^2*(1-k^2)+k^2*z^2 := sq_sqrt q
  have S : (normalTiltFactor k)^2=1-k^2 := sq_sqrt (sub_nonneg.mpr K.le)
  change R/z^2=b*normalTiltFactor k/z^2+k^2/(R+b*normalTiltFactor k)
  field_simp [nz,(add_pos_of_nonneg_of_pos rn (mul_pos bp p)).ne']
  linear_combination (norm:=ring_nf) Rs-b^2*S

theorem tilt_remainder_uniform {b k : ℝ} (bp : 0<b) (K : k^2<1) (z : ℝ) :
    0≤tiltRemainder b k z ∧ tiltRemainder b k z≤k^2/(b*normalTiltFactor k) := by
  have p := mul_pos bp (sqrt_pos.mpr (sub_pos.mpr K))
  refine ⟨div_nonneg (sq_nonneg _) (add_nonneg (sqrt_nonneg _) p.le),?_⟩
  exact div_le_div_of_nonneg_left (sq_nonneg _) p (le_add_of_nonneg_left (sqrt_nonneg _))

#print axioms tilted_cap_pullback
#print axioms tilt_exact_subtraction
end AdS4CFT3.AnnularHRT
