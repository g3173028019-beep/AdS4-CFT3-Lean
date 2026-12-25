import AdS4CFT3.D4FluxM2TorusMovingSecant
import AdS4CFT3.D4FluxM2TorusFiniteCharges
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! # Square-coordinate charts at the moving equators

Move from an equatorial endpoint a towards the regular central latitude
by x=a+d t², t∈[0,1]. The common formula uses signed d; this gives the
correct opposite orientation at the outer equator. After multiplying by
dx/dt the exact canonical two-sheet integrand extends continuously to
t=0 even though the graph velocity in the x chart need not exist there. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusSquareCharts
open Real Set MeasureTheory
open D4FluxM2TorusCalibration (g positive_g)
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusFoldIntegrability (F pivot_inside L_positive R_positive)
open D4FluxM2TorusSmoothSheets (height)
open D4FluxM2TorusMovingSecant (smoothSlope smooth_cont)
open D4FluxM2TorusCanonicalDensities
open D4FluxM2TorusTopology (Window)
open D4FluxM2TorusNoether (J)
def quad (a d t:ℝ):ℝ:=a+d*t^2
def corrected (w C a d t:ℝ):ℝ:=
  4*d*jNum w C (quad a d t)/sqrt (d*smoothSlope w C a (quad a d t))
theorem quad_jet (a d t:ℝ):HasDerivAt (quad a d) (2*d*t) t := by
  convert ((((hasDerivAt_id' t).pow 2).const_mul d).const_add a) using 1 <;> first |rfl|ring
theorem quad_cont {X:Type*} [TopologicalSpace X] {a d t:X→ℝ}
    (ca:Continuous a) (cd:Continuous d) (ct:Continuous t) :
    Continuous fun z=>quad (a z) (d z) (t z):=ca.add (cd.mul (ct.pow 2))
theorem num_cont {X:Type*} [TopologicalSpace X] {w:ℝ} (h:0<w) {C x:X→ℝ}
    (c:Continuous C) (r:Continuous x):Continuous fun z=>jNum w (C z) (x z) := by
  have a:Continuous fun z=>amplitude w (C z) (x z):=
    continuous_exp.comp (((shape_continuous w).comp r).sub c)
  exact ((continuous_const.mul ((continuous_exp.comp r).pow 3)).mul (a.pow 2)).div
    (continuous_const.mul (continuous_const.add ((continuous_exp.comp r).pow 2)))
    fun z=>mul_ne_zero h.ne' (positive_g _).ne'
theorem corrected_cont {X:Type*} [TopologicalSpace X] {w:ℝ} (h:0<w) {C a d t:X→ℝ}
    (cc:Continuous C) (ca:Continuous a) (cd:Continuous d) (ct:Continuous t)
    (pos:∀z,0<d z*smoothSlope w (C z) (a z) (quad (a z) (d z) (t z))) :
    Continuous fun z=>corrected w (C z) (a z) (d z) (t z) := by
  have q:=quad_cont ca cd ct
  exact ((continuous_const.mul cd).mul (num_cont h cc q)).div
    (continuous_sqrt.comp (cd.mul (smooth_cont h cc ca q))) fun z=>(sqrt_pos.mpr (pos z)).ne'
theorem regularized {w C a d t:ℝ} (h:0<w) (root:F w C a=0) (openT:0<t)
    (inside:shape w (quad a d t)<C) (sgn:0<d*smoothSlope w C a (quad a d t)) :
    paired J w C (quad a d t)*(2*d*t)=corrected w C a d t := by
  let z:=quad a d t
  have split:F w C z=t^2*(d*smoothSlope w C a z):=by
    have e:=D4FluxM2TorusMovingSecant.secant_identity h C a z;rw [root,sub_zero] at e
    have p:z-a=d*t^2:=by unfold z quad;ring
    rw [p] at e;linear_combination -e
  have sqrtSplit:height w C z=t*sqrt (d*smoothSlope w C a z):=by
    change sqrt (F w C z)=_;rw [split,sqrt_mul (sq_nonneg _),sqrt_sq openT.le]
  change paired J w C z*(2*d*t)=4*d*jNum w C z/sqrt (d*smoothSlope w C a z)
  rw [paired,(both_J h inside).1,(both_J h inside).2,sqrtSplit]
  field_simp [openT.ne',(sqrt_pos.mpr sgn).ne'];ring
theorem substitute {w C a d:ℝ} (h:0<w) (root:F w C a=0)
    (inside:∀t∈Ioo 0 1,shape w (quad a d t)<C)
    (sgn:∀t∈Ioo 0 1,0<d*smoothSlope w C a (quad a d t)) :
    (∫x:ℝ in a..a+d,paired J w C x)=∫t:ℝ in 0..1,corrected w C a d t := by
  have c:Continuous (quad a d):=quad_cont continuous_const continuous_const continuous_id
  have id:(∫t:ℝ in 0..1,((paired J w C)∘(quad a d)) t*(2*d*t))=
      ∫x:ℝ in (quad a d 0)..(quad a d 1),paired J w C x:=by
    rcases le_total 0 d with P|P
    · apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg c.continuousOn (fun x _=>quad_jet a d x)
      intro x hx;have x0:0<x:=by simpa using hx.1
      positivity
    · apply intervalIntegral.integral_comp_mul_deriv_of_deriv_nonpos c.continuousOn (fun x _=>quad_jet a d x)
      intro x hx;have x0:0<x:=by simpa using hx.1
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) P) x0.le
  have ends0:quad a d 0=a:=by simp [quad]
  have ends1:quad a d 1=a+d:=by simp [quad]
  rw [ends0,ends1] at id;rw [←id]
  exact intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun t ht=>
    regularized h root ht.1 (inside t ht) (sgn t ht)
theorem both_ranges {w C:ℝ} (h:0<w) (W:Window w C) {t:ℝ} (ht:t∈Icc 0 1) :
    quad W.lo (pivot w-W.lo) t∈Icc W.lo (pivot w) ∧
    quad W.hi (pivot w-W.hi) t∈Icc (pivot w) W.hi := by
  obtain ⟨l,u⟩:=pivot_inside h W
  have min:0≤t^2:=sq_nonneg _
  have max:t^2≤1:=by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]
  unfold quad;constructor
  · exact ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr l.le) min),
      by linarith [mul_le_of_le_one_right (sub_nonneg.mpr l.le) max]⟩
  · exact ⟨by linarith [mul_le_of_le_one_right (sub_nonneg.mpr u.le) max],
      add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr u.le) min)⟩
theorem both_inside {w C:ℝ} (h:0<w) (W:Window w C) {t:ℝ} (ht:t∈Ioo 0 1) :
    shape w (quad W.lo (pivot w-W.lo) t)<C ∧ shape w (quad W.hi (pivot w-W.hi) t)<C := by
  obtain ⟨l,u⟩:=pivot_inside h W
  obtain ⟨L,R⟩:=both_ranges h W ⟨ht.1.le,ht.2.le⟩
  exact ⟨(W.inside _).mpr ⟨lt_add_of_pos_right _ (mul_pos (sub_pos.mpr l) (sq_pos_of_pos ht.1)),L.2.trans_lt u⟩,
    (W.inside _).mpr ⟨l.trans_le R.1,add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr u) (sq_pos_of_pos ht.1))⟩⟩
theorem both_signs {w C:ℝ} (h:0<w) (W:Window w C) {t:ℝ} (ht:t∈Icc 0 1) :
    0<(pivot w-W.lo)*smoothSlope w C W.lo (quad W.lo (pivot w-W.lo) t) ∧
    0<(pivot w-W.hi)*smoothSlope w C W.hi (quad W.hi (pivot w-W.hi) t) := by
  obtain ⟨l,u⟩:=pivot_inside h W;obtain ⟨L,R⟩:=both_ranges h W ht
  rw [D4FluxM2TorusMovingSecant.at_left h W]
  refine ⟨mul_pos (sub_pos.mpr l) (L_positive h W L),?_⟩
  have sr:=D4FluxM2TorusMovingSecant.at_right h W (quad W.hi (pivot w-W.hi) t)
  exact mul_pos_of_neg_of_neg (sub_neg.mpr u) (neg_pos.mp (sr ▸ (R_positive h W R)))
end AdS4CFT3.D4FluxM2TorusSquareCharts
#print axioms AdS4CFT3.D4FluxM2TorusSquareCharts.substitute
#print axioms AdS4CFT3.D4FluxM2TorusSquareCharts.both_signs
