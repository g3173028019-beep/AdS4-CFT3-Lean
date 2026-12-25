import AdS4CFT3.ThermalHairJostBackground
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Boundary-normalized regular radial primitive for static reconstruction

A true exterior load L with a finite tip derivative value
and an O(r^-3) tail admits a unique normalized primitive.
Fill only its removable single tip value; this lets ordinary
integral calculus construct the primitive without assigning
a false exterior field below the moving horizon. The resulting
primitive is continuous and has the actual one-sided
regular derivative trace. This will fix the physical lapse
of the independent static thermal-charge solution.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter MeasureTheory Complex
open scoped Topology Interval

theorem normalized_regular_radial_primitive
    {R a C:ℝ} (ar:R<a) (a0:0<a) (Cp:0≤C)
    {L:ℝ→ℂ} {Lh:ℂ}
    (Cont:ContinuousOn L (Ioi R))
    (tip:Tendsto L (𝓝[>]R) (𝓝 Lh))
    (tail:∀r≥a,‖L r‖≤C/r^3):
    ∃ρ:ℝ→ℂ,Continuous ρ∧
      (∀r>R,HasDerivAt ρ (L r) r)∧Tendsto ρ atTop (𝓝 0)∧
      Tendsto (deriv ρ) (𝓝[>]R) (𝓝 Lh):=by
  have fillCont:ContinuousOn (Jost.tipFill R Lh L) (Ici R):=Jost.tipFill_cont tip Cont
  let Lfull:=fun r:ℝ=>Jost.tipFill R Lh L (max R r)
  have fullCont:Continuous Lfull:=fillCont.comp_continuous (continuous_const.max continuous_id)
    (fun r=>mem_Ici.mpr (le_max_left R r))
  have same(r:ℝ)(hr:R<r):Lfull r=L r:=by
    unfold Lfull
    rw [max_eq_right hr.le]
    simp only [Jost.tipFill,if_neg hr.ne']
  have cap:IntegrableOn (fun r:ℝ=>C/r^3) (Ioi a):=by
    have V:IntegrableOn (fun r:ℝ=>r^(-3:ℝ)) (Ioi a):=
      integrableOn_Ioi_rpow_of_lt (by norm_num) a0
    have H:IntegrableOn (fun r:ℝ=>C*r^(-3:ℝ)) (Ioi a):=V.const_mul _
    apply H.congr_fun _ measurableSet_Ioi
    intro r hr
    change C*r^(-3:ℝ)=C/r^3
    rw [Real.rpow_neg (a0.trans hr).le]
    simp only [Real.rpow_ofNat,div_eq_mul_inv]
  have Int:IntegrableOn Lfull (Ioi a):=cap.mono' fullCont.aestronglyMeasurable (by
    filter_upwards [ae_restrict_mem (μ:=volume) (s:=Ioi a) measurableSet_Ioi] with r hr
    simpa only [same r (ar.trans hr)] using tail r hr.le)
  let ρ:=fun r:ℝ=>(∫t in a..r,Lfull t)-(∫t in Ioi a,Lfull t)
  have ρcont:Continuous ρ:=(intervalIntegral.continuous_primitive (fullCont.intervalIntegrable) a).sub continuous_const
  have D(r:ℝ)(hr:R<r):HasDerivAt ρ (L r) r:=by
    have I:=intervalIntegral.integral_hasDerivAt_right (fullCont.intervalIntegrable a r)
      fullCont.stronglyMeasurable.stronglyMeasurableAtFilter fullCont.continuousAt
    exact (I.sub_const _).congr_deriv (same r hr)
  have uv:Tendsto ρ atTop (𝓝 0):=by
    have H:=intervalIntegral_tendsto_integral_Ioi a Int tendsto_id
    simpa only [ρ,id_eq,sub_self] using H.sub_const (∫t in Ioi a,Lfull t)
  refine ⟨ρ,ρcont,D,uv,?_⟩
  apply tip.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (D r hr).deriv.symm

theorem normalized_radial_primitive_unique {R:ℝ} {L ρ σ:ℝ→ℂ}
    (F:∀r>R,HasDerivAt ρ (L r) r) (G:∀r>R,HasDerivAt σ (L r) r)
    (F0:Tendsto ρ atTop (𝓝 0)) (G0:Tendsto σ atTop (𝓝 0)):
    EqOn ρ σ (Ioi R):=by
  let d:=fun r=>ρ r-σ r
  have D(r:ℝ)(hr:R<r):HasDerivAt d 0 r:=by
    simpa only [d,sub_self] using (F r hr).fun_sub (G r hr)
  obtain ⟨c,C⟩:=isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr=>(D r hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>(D r hr).deriv)
  have L:Tendsto d atTop (𝓝 c):=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop R] with r hr;exact (C r hr).symm)
  have Z:Tendsto d atTop (𝓝 0):=by simpa only [d,sub_zero] using F0.sub G0
  have e:=tendsto_nhds_unique L Z
  intro r hr
  exact sub_eq_zero.mp ((C r hr).trans e)

#print axioms normalized_regular_radial_primitive
#print axioms normalized_radial_primitive_unique
end AdS4CFT3.Scalar.Thermal.Homogeneous
