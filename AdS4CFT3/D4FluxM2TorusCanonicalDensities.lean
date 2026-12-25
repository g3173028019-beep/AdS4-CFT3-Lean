import AdS4CFT3.D4FluxM2TorusImproperBPS
import AdS4CFT3.D4FluxM2TorusFoldIntegrability

/-! # Canonical momenta evaluated on the actual toroidal meridian

Solving the calibrated radial ODE inside the induced line element cancels
the apparently worse inverse-height squared pole in the differentiated
action. The factor 1/(1+r²) survives: dropping it would give the wrong
Hopf momentum at large radius. With the correct orientations both
sheets contribute the same positive momentum. These are the variational
charges of the M2 action and not arbitrary assigned BPS densities. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusCanonicalDensities
open Real
open D4FluxM2TorusCalibration
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusMeridian
open D4FluxM2TorusSmoothSheets
open D4FluxM2TorusNoether (J S E momentum momentum_y spin_lock)
open D4FluxM2TorusImproperBPS (dz)
abbrev Observable:=ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ
def north (O:Observable) (w C x:ℝ):ℝ:=
  O (exp x) (northAngle w C x) (exp x) (speed w C x) w (w+1/2)
def south (O:Observable) (w C x:ℝ):ℝ:=
  O (exp x) (southAngle w C x) (-exp x) (speed w C x) w (w+1/2)
def paired (O:Observable) (w C x:ℝ):ℝ:=north O w C x+south O w C x
def jNum (w C x:ℝ):ℝ:=
  2*(w+1/2)*(exp x)^3*(amplitude w C x)^2/(w*g (exp x))
def zNum (w C x:ℝ):ℝ:=exp x*(1-(amplitude w C x)^2)-
    exp x*(amplitude w C x)^2*D4FluxM2TorusFirstIntegral.slope w x
theorem line_ratio {r θ u v w:ℝ} (d:defect r θ u v w=0) :
    2*w*g r*cos θ*lineSq r u v=u*calibration r θ u v w := by
  have p:g r*lineSq r u v=u^2+g r*r^2*v^2:=by
    unfold lineSq;field_simp [(positive_g r).ne'] <;> ring
  calc
    _=2*w*cos θ*(g r*lineSq r u v):=by ring
    _=_:=by rw [p];unfold calibration primitiveSlope potential;unfold defect at d;linear_combination -r*v*d
theorem momentum_chart {r θ u v w:ℝ} (h:0<w) (d:defect r θ u v w=0)
    (c:0<calibration r θ u v w) (co:cos θ≠0) (reg:0<radicand r θ u v w (w+1/2)) :
    J r θ u v w (w+1/2)=2*(w+1/2)*u*r^2*(sin θ)^2/(w*g r*cos θ) := by
  rw [J,momentum_y reg,momentum,(saturated ..).mpr ⟨d,c.le⟩,az]
  apply (div_eq_div_iff c.ne' (mul_ne_zero (mul_ne_zero h.ne' (positive_g r).ne') co)).mpr
  linear_combination 2*(w+1/2)*r^2*(sin θ)^2*(line_ratio d)
theorem both_J {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    north J w C x=jNum w C x/height w C x ∧ south J w C x=jNum w C x/height w C x := by
  obtain ⟨a,b⟩:=both_regular h i;obtain ⟨sn,cn,ss,cs⟩:=latitude i
  have p:=positive_north h i;have ps:0<calibration (exp x) (southAngle w C x) (-exp x) (speed w C x) w:=by rw [reflected i];exact p
  have H:height w C x≠0:=(height_pos i).ne'
  constructor
  · rw [north,momentum_chart h (north_eq h i) p (cn ▸ H) a,sn,cn,jNum];ring
  · rw [south,momentum_chart h (south_eq h i) ps (cs ▸ neg_ne_zero.mpr H) b,ss,cs,jNum]
    simp only [mul_neg,div_neg];ring
theorem positive_J {w C x:ℝ} (h:0<w) (i:shape w x<C) : 0<paired J w C x := by
  rw [paired,(both_J h i).1,(both_J h i).2,jNum]
  have a:0<amplitude w C x:=exp_pos _
  positivity [positive_g (exp x),height_pos i]
theorem dz_value {w C x:ℝ} (i:shape w x<C) : dz w C x=zNum w C x/height w C x := by
  have ht:height w C x^2=1-(amplitude w C x)^2:=Real.sq_sqrt (D4FluxM2TorusFoldIntegrability.F_positive i).le
  rw [dz,primitiveSlope,(latitude i).1,(latitude i).2.1,zNum,speed]
  field_simp [(height_pos i).ne'];linear_combination ht
theorem paired_S {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    paired S w C x=w*paired J w C x := by
  unfold paired north south;rw [spin_lock (both_regular h i).1,spin_lock (both_regular h i).2];ring
theorem paired_E {w C x:ℝ} (h:0<w) (i:shape w x<C) :
    paired E w C x=(w+1/2)*paired J w C x+4*w*dz w C x := by
  have q:=D4FluxM2TorusImproperBPS.actual h i
  have s:=paired_S h i
  unfold D4FluxM2TorusImproperBPS.total D4FluxM2TorusImproperBPS.localSurplus at q
  unfold paired north south at s ⊢;linear_combination q+s
theorem continuous_amp (w C:ℝ):Continuous (amplitude w C):=
  continuous_exp.comp ((shape_continuous w).sub continuous_const)
theorem continuous_slope {w:ℝ} (h:0<w):Continuous (D4FluxM2TorusFirstIntegral.slope w) := by
  have e:Continuous (fun x:ℝ=>exp (2*x)):=continuous_exp.comp (continuous_const.mul continuous_id)
  exact (e.sub continuous_const).div (continuous_const.mul (continuous_const.add e))
    (fun x=>by change 2*w*(1+exp (2*x))≠0;positivity)
theorem continuous_jNum {w:ℝ} (h:0<w) (C:ℝ):Continuous (jNum w C) := by
  apply (((continuous_const.mul (continuous_exp.pow 3)).mul ((continuous_amp w C).pow 2))).div
  · exact continuous_const.mul (continuous_const.add (continuous_exp.pow 2))
  · intro x;exact mul_ne_zero h.ne' (positive_g _).ne'
theorem continuous_zNum {w:ℝ} (h:0<w) (C:ℝ):Continuous (zNum w C) :=
  (continuous_exp.mul (continuous_const.sub ((continuous_amp w C).pow 2))).sub
    ((continuous_exp.mul ((continuous_amp w C).pow 2)).mul (continuous_slope h))
end AdS4CFT3.D4FluxM2TorusCanonicalDensities
#print axioms AdS4CFT3.D4FluxM2TorusCanonicalDensities.both_J
#print axioms AdS4CFT3.D4FluxM2TorusCanonicalDensities.paired_E
