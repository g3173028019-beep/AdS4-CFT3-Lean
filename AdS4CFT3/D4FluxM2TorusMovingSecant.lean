import AdS4CFT3.D4FluxM2TorusCanonicalDensities
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # A jointly continuous desingularizer for moving equatorial folds

Separate continuity of a divided difference isn't enough when its base
point moves with the shape. Represent the secant as an integral of the
known derivative of 1−A² along the straight segment between its two
arguments. It stays jointly continuous including the diagonal and can
be evaluated on either moving half of the actual membrane. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusMovingSecant
open Real MeasureTheory Set
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusFoldIntegrability (F F_jet L R)
open D4FluxM2TorusCanonicalDensities (continuous_slope)
def affine (a b t:ℝ):ℝ:=a+t*(b-a)
def rate (w C x:ℝ):ℝ:= -2*(amplitude w C x)^2*D4FluxM2TorusFirstIntegral.slope w x
def smoothSlope (w C a b:ℝ):ℝ:=∫t:ℝ in 0..1,rate w C (affine a b t)
theorem affine_jet (a b t:ℝ):HasDerivAt (affine a b) (b-a) t := by
  unfold affine;simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (b-a)).const_add a
theorem rate_cont {X:Type*} [TopologicalSpace X] {w:ℝ} (h:0<w) {C x:X→ℝ}
    (c:Continuous C) (r:Continuous x) : Continuous fun z=>rate w (C z) (x z) :=
  (continuous_const.mul ((continuous_exp.comp (((shape_continuous w).comp r).sub c)).pow 2)).mul
    ((continuous_slope h).comp r)
theorem smooth_cont {X:Type*} [TopologicalSpace X] {w:ℝ} (h:0<w) {C a b:X→ℝ}
    (c:Continuous C) (l:Continuous a) (u:Continuous b) :
    Continuous fun z=>smoothSlope w (C z) (a z) (b z) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply rate_cont h (c.comp continuous_fst)
  exact (l.comp continuous_fst).add (continuous_snd.mul ((u.comp continuous_fst).sub (l.comp continuous_fst)))
theorem secant_identity {w:ℝ} (h:0<w) (C a b:ℝ) :
    (b-a)*smoothSlope w C a b=F w C b-F w C a := by
  have d (t:ℝ):HasDerivAt (fun y=>F w C (affine a b y)) (rate w C (affine a b t)*(b-a)) t:=
    (F_jet h C _).comp t (affine_jet a b t)
  have c:Continuous (affine a b):=continuous_const.add (continuous_id.mul continuous_const)
  have i:IntervalIntegrable (fun t=>rate w C (affine a b t)*(b-a)) volume 0 1:=
    ((rate_cont h continuous_const c).mul continuous_const).intervalIntegrable ..
  have q:=intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t (_:t∈uIcc (0:ℝ) 1)=>d t) i
  rw [intervalIntegral.integral_mul_const] at q
  simp only [affine,one_mul,add_sub_cancel,zero_mul,add_zero] at q
  unfold smoothSlope;rw [mul_comm];convert q using 2 <;> congr 1 <;> ring
theorem equals_dslope {w:ℝ} (h:0<w) (C a b:ℝ) :
    smoothSlope w C a b=dslope (F w C) a b := by
  rcases eq_or_ne b a with rfl|ne
  · rw [dslope_same,(F_jet h C _).deriv,smoothSlope]
    simp [affine,rate]
  · apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    rw [secant_identity h C a b]
    simpa only [smul_eq_mul] using (sub_smul_dslope (F w C) a b).symm
theorem at_left {w C:ℝ} (h:0<w) (W:D4FluxM2TorusTopology.Window w C) (x:ℝ) :
    smoothSlope w C W.lo x=L W x:=equals_dslope h .. 
theorem at_right {w C:ℝ} (h:0<w) (W:D4FluxM2TorusTopology.Window w C) (x:ℝ) :
    -smoothSlope w C W.hi x=R W x:=congrArg Neg.neg (equals_dslope h ..)
end AdS4CFT3.D4FluxM2TorusMovingSecant
#print axioms AdS4CFT3.D4FluxM2TorusMovingSecant.equals_dslope
