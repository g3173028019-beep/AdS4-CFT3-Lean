import AdS4CFT3.ThermalHairShearFourierDual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The geometric shear subtraction coordinate at the AdS boundary

The zero-energy odd pencil has a second reference solution with
unit electric flux: f=1+∫r²/S. Its slope tends to one in the unit
boundary clock, hence f/r→1. The reference changes by an additive
constant under a choice of integration origin, as appropriate for
a contact-term change, and does not assume an expansion in r⁻¹.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Shear
open Set Filter MeasureTheory
open scoped Topology Interval

theorem asymptotic_slope {F d : ℝ→ℝ} {l : ℝ}
    (H : ∀ᶠ x in atTop,HasDerivAt F (d x) x) (T : Tendsto d atTop (𝓝 l)) :
    Tendsto (fun x=>F x/x) atTop (𝓝 l) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have ne:∀ᶠ x in atTop,‖d x-l‖<ε/2:=by
    simpa only [Real.dist_eq,Real.norm_eq_abs] using (Metric.tendsto_nhds.mp T (ε/2) (half_pos ep))
  obtain ⟨b,hb⟩:=eventually_atTop.mp (H.and (ne.and (eventually_ge_atTop (0:ℝ))))
  let g:=fun x=>F x-l*x
  have B:Tendsto (fun x : ℝ=>|g b|/x) atTop (𝓝 0):=by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.const_mul (|g b|))
  filter_upwards [eventually_gt_atTop b,B.eventually (Iio_mem_nhds (half_pos ep))] with x xb tail
  have bp:0≤b:=(hb b le_rfl).2.2
  have xp:0<x:=bp.trans_lt xb
  have c:=Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=g) (f':=fun x=>d x-l)
    (fun y (e : y∈Ici b)=>by
      have q:=((hb y e).1.fun_sub ((hasDerivAt_id' y).const_mul l)).hasDerivWithinAt (s:=Ici b)
      simpa only [mul_one] using q) (fun y e=>(hb y e).2.1.le) (convex_Ici b)
    (show b∈Ici b from (le_refl b)) (show x∈Ici b from xb.le)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr xb)] at c
  have triangle:=abs_add_le (g x-g b) (g b)
  rw [sub_add_cancel] at triangle
  have tx:|g b| < ε/2*x:=(div_lt_iff₀ xp).mp tail
  have gx:|g x|<ε*x:=by nlinarith [mul_nonneg (half_pos ep).le bp]
  rw [Real.dist_eq,show F x/x-l=g x/x by dsimp [g]; field_simp [xp.ne'],abs_div,abs_of_pos xp]
  exact (div_lt_iff₀ xp).mpr gx

def height (R : ℝ) (S : ℝ→ℝ) (x : ℝ) := 1+∫t in (R+1)..x,(shearP S t)⁻¹
variable {R : ℝ} {S : ℝ→ℝ}

lemma shearP_cont (R0 : 0<R) (C : ContinuousOn S (Ioi R)) : ContinuousOn (shearP S) (Ioi R) :=
  C.div (continuousOn_id.pow 2) (fun x p=>pow_ne_zero 2 (R0.trans p).ne')
lemma shearP_pos (R0 : 0<R) (B : ∀ r,R<r → 0<S r) {r : ℝ} (e : R<r) :
    0<shearP S r := div_pos (B r e) (sq_pos_of_pos (R0.trans e))

lemma height_jet (R0 : 0<R) (C : ContinuousOn S (Ioi R)) (B : ∀ r,R<r → 0<S r) {x : ℝ} (e : R<x) :
    HasDerivAt (height R S) (shearP S x)⁻¹ x := by
  have d:ContinuousOn (fun t=>(shearP S t)⁻¹) (Ioi R):=(shearP_cont R0 C).inv₀
    (fun y h=>(shearP_pos R0 B h).ne')
  apply HasDerivAt.const_add 1
  apply intervalIntegral.integral_hasDerivAt_right _ _ (d.continuousAt (Ioi_mem_nhds e))
  · apply (d.mono ?_).intervalIntegrable
    intro y h; exact (lt_min (lt_add_one _) e).trans_le h.1
  · exact ⟨Ioi R,Ioi_mem_nhds e,d.aestronglyMeasurable measurableSet_Ioi⟩

theorem height_boundary (R0 : 0<R) (C : ContinuousOn S (Ioi R)) (B : ∀ r,R<r → 0<S r)
    (UV : Tendsto (shearP S) atTop (𝓝 1)) :
    Tendsto (fun x=>height R S x/x) atTop (𝓝 1) ∧ Tendsto (height R S) atTop atTop := by
  have dv:∀ᶠ x in atTop,HasDerivAt (height R S) (shearP S x)⁻¹ x:=(eventually_gt_atTop R).mono (fun x h=>height_jet R0 C B h)
  have l:=(asymptotic_slope dv (UV.inv₀ one_ne_zero))
  rw [inv_one] at l
  refine ⟨l,?_⟩
  have t:=l.pos_mul_atTop zero_lt_one (show Tendsto (fun x : ℝ=>x) atTop atTop from tendsto_id)
  apply t.congr'; filter_upwards [eventually_gt_atTop (0:ℝ)] with x h
  exact div_mul_cancel₀ _ h.ne'

#print axioms height_boundary
end AdS4CFT3.Scalar.Thermal.Shear
