import AdS4CFT3.D4FluxM2TorusTopology
import AdS4CFT3.D4FluxM2TorusNoether
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Actual calibrated north/south sheets of the rotating M2

Interior points of the meridian found above yield differentiable explicit
curves r=eˣ, θ=asin A(x) and π−asin A(x). Verify the DBI calibration
and strictly positive induced Lorentzian determinant on both. Orientation
is crucial: the closed meridian travels in the increasing-x direction on
the northern sheet and the decreasing-x direction on the southern one.
The two endpoints, where asin is singular as an x-coordinate chart, are
not passed off as differentiable in this chart. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusSmoothSheets
open Real Set
open D4FluxM2TorusCalibration
open D4FluxM2TorusFirstIntegral
open D4FluxM2TorusMeridian
open D4FluxM2TorusTopology (Window)
def height (w C x:ℝ):ℝ:=Real.sqrt (1-(amplitude w C x)^2)
def speed (w C x:ℝ):ℝ:=amplitude w C x*slope w x/height w C x
theorem amp_jet {w:ℝ} (h:0<w) (C x:ℝ) :
    HasDerivAt (amplitude w C) (amplitude w C x*slope w x) x :=
  ((shape_jet h x).sub_const C).exp
theorem ratio {w C x:ℝ} (i:shape w x<C) : 0<amplitude w C x ∧ amplitude w C x<1 := by
  refine ⟨exp_pos _,?_⟩;rw [amplitude,exp_lt_one_iff];linarith
theorem height_pos {w C x:ℝ} (i:shape w x<C):0<height w C x := by
  obtain ⟨lo,hi⟩:=ratio i
  apply Real.sqrt_pos.mpr;nlinarith [mul_pos (sub_pos.mpr hi) (show 0<1+amplitude w C x by linarith)]
theorem jets {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    HasDerivAt (northAngle w C) (speed w C x) x ∧ HasDerivAt (southAngle w C) (-speed w C x) x := by
  obtain ⟨lo,hi⟩:=ratio i
  have a:=(Real.hasDerivAt_arcsin (by linarith : amplitude w C x≠ -1) hi.ne).comp x (amp_jet h C x)
  have N:HasDerivAt (northAngle w C) (speed w C x) x:=by
    convert a using 1 <;> first | rfl | (unfold speed height;ring)
  refine ⟨N,?_⟩;unfold southAngle;exact N.const_sub π
theorem latitude {w C x:ℝ} (i:shape w x<C) :
    sin (northAngle w C x)=amplitude w C x ∧ cos (northAngle w C x)=height w C x ∧
    sin (southAngle w C x)=amplitude w C x ∧ cos (southAngle w C x)= -height w C x := by
  obtain ⟨a,b⟩:=ratio i
  have n:sin (northAngle w C x)=amplitude w C x:=Real.sin_arcsin (by linarith) b.le
  exact ⟨n,Real.cos_arcsin _,by rw [southAngle,sin_pi_sub,n],by rw [southAngle,cos_pi_sub,northAngle,cos_arcsin];rfl⟩
theorem north_eq {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    defect (exp x) (northAngle w C x) (exp x) (speed w C x) w=0 := by
  obtain ⟨s,c,_,_⟩:=latitude i
  unfold defect speed D4FluxM2TorusFirstIntegral.slope;rw [s,c,radial_square]
  unfold g;field_simp [h.ne',(height_pos i).ne',(by positivity:1+exp x^2≠0)];ring
theorem south_eq {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    defect (exp x) (southAngle w C x) (-exp x) (speed w C x) w=0 := by
  have n:=north_eq h i;obtain ⟨s,c,s',c'⟩:=latitude i
  unfold defect at *;rw [s,c] at n;rw [s',c'];linear_combination -n
theorem orientation_identity {r θ u v w:ℝ} (d:defect r θ u v w=0) :
    calibration r θ u v w*(2*w*g r*cos θ)=
      u*(4*w^2*g r*(cos θ)^2+(r^2-2*w)^2*(sin θ)^2) := by
  unfold calibration primitiveSlope potential;unfold defect at d
  linear_combination -((r^2-2*w)*sin θ)*d
theorem positive_north {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    0<calibration (exp x) (northAngle w C x) (exp x) (speed w C x) w := by
  have e:=orientation_identity (north_eq h i)
  have c:0<cos (northAngle w C x):=by rw [(latitude i).2.1];exact height_pos i
  have gp:=positive_g (exp x)
  have RHS:0<exp x*(4*w^2*g (exp x)*cos (northAngle w C x)^2+
      (exp x^2-2*w)^2*sin (northAngle w C x)^2):=by positivity
  exact pos_of_mul_pos_left (e ▸ RHS) (by positivity)
theorem reflected {w C x:ℝ} (i:shape w x<C) :
    calibration (exp x) (southAngle w C x) (-exp x) (speed w C x) w=
      calibration (exp x) (northAngle w C x) (exp x) (speed w C x) w := by
  obtain ⟨s,c,s',c'⟩:=latitude i;unfold calibration primitiveSlope potential;rw [s,c,s',c'];ring
theorem both_regular {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    0<radicand (exp x) (northAngle w C x) (exp x) (speed w C x) w (w+1/2) ∧
    0<radicand (exp x) (southAngle w C x) (-exp x) (speed w C x) w (w+1/2) := by
  have c:=positive_north h i
  rw [square,square,north_eq h i,south_eq h i,reflected i];simp [sq_pos_of_pos c]
theorem actual_densities {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    density (exp x) (northAngle w C x) (exp x) (speed w C x) w (w+1/2)=
      calibration (exp x) (northAngle w C x) (exp x) (speed w C x) w ∧
    density (exp x) (southAngle w C x) (-exp x) (speed w C x) w (w+1/2)=
      calibration (exp x) (southAngle w C x) (-exp x) (speed w C x) w := by
  have c:=positive_north h i
  exact ⟨(saturated ..).mpr ⟨north_eq h i,c.le⟩,(saturated ..).mpr ⟨south_eq h i,(reflected i).symm ▸ c.le⟩⟩
end AdS4CFT3.D4FluxM2TorusSmoothSheets
#print axioms AdS4CFT3.D4FluxM2TorusSmoothSheets.actual_densities
