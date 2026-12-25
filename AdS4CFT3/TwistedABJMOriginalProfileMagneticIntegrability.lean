import AdS4CFT3.TwistedABJMOriginalProfileSplitIntegral
import AdS4CFT3.TwistedABJMWeightedSignedForceExhaustion
import Mathlib.MeasureTheory.Integral.Prod
/-! # Measurability and integrability of the actual full profile magnetic moments
The physical phase stays in the original closed voltage interval even
outside the support. Its explicit piecewise chart is measurable. The
two annular kernels are measurable *before* integration, so the
parameterized finite-band integrals are measurable without requiring
a separate regularity premise. The actual rho² and first radial
moment are integrable by the existing whole-line cell theorem. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.RadialBethe

theorem original_phase_measurable (D:Charges)(μ:ℝ):Measurable (FlavorCertificate.phase D μ):=by
  unfold FlavorCertificate.phase site
  simp only [apply_ite (fun s:Site=>s.v)]
  unfold siteL siteM siteR
  dsimp
  unfold pull midCell mix
  apply Measurable.ite
  · exact measurableSet_lt measurable_id measurable_const
  · exact measurable_const
  · apply Measurable.ite
    · exact measurableSet_lt measurable_id measurable_const
    · exact measurable_const
    · apply Measurable.ite
      · exact measurableSet_lt measurable_id measurable_const
      · fun_prop
      · apply Measurable.ite
        · exact measurableSet_lt measurable_id measurable_const
        · exact measurable_const
        · exact measurable_const

theorem actual_level_phase_measurable (D:Charges)(k:ℝ):Measurable (physicalLevelPhase D k):=
  (original_phase_measurable D (physicalLevelPrice D)).comp (measurable_const.mul measurable_id)

theorem actual_level_voltage_chamber {α β η k:ℝ}(H:(sortedChemicalCharges α β η).positive)(K:0<k)(t:ℝ):
    η-physicalLevelPhase (sortedChemicalCharges α β η) k t∈closedChamber α β:=by
  let D:=sortedChemicalCharges α β η
  have P:0<D.prod:=by rcases H with ⟨a,b,c,d⟩;unfold D Charges.prod;positivity
  have mp:0<physicalLevelPrice D:=sqrt_pos.mpr (by positivity)
  have E:volt D (physicalLevelPhase D k t):=(site_kkt H mp (sqrt k*t)).angle
  have l:=E.1;have r:=E.2
  unfold closedChamber
  change -D.c≤physicalLevelPhase D k t at l
  change physicalLevelPhase D k t≤D.a at r
  change _≤η-physicalLevelPhase D k t ∧ η-physicalLevelPhase D k t≤_
  change -(π/2-η-β)≤physicalLevelPhase D k t at l
  change physicalLevelPhase D k t≤π/2+η-α at r
  exact ⟨by linarith [r],by linarith [l]⟩

theorem actual_level_square_integrable {D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    Integrable (fun t=>physicalLevelDensity D k t^2):=by
  let d:=sqrt k;let μ:=physicalLevelPrice D
  have P:0<D.prod:=by rcases H with ⟨a,b,c,e⟩;unfold Charges.prod;positivity
  have mp:0<μ:=sqrt_pos.mpr (by positivity)
  have dp:0<d:=sqrt_pos.mpr K
  have U:Integrable (fun t:ℝ=>rho D μ t^2):=evalSite_integrable (F:=fun _ r _=>r^2)
    H O mp (by simp) (by unfold continuousTest;fun_prop)
  apply (((U.comp_mul_left' dp.ne').const_mul (d^2))).congr
  filter_upwards with t
  change d^2*(rho D μ (d*t))^2=(d*rho D μ (d*t))^2
  ring

theorem actual_level_first_work_integrable {D:Charges}(H:D.positive)(O:D.ordered){k:ℝ}(K:0<k):
    Integrable (fun t=>t*physicalLevelDensity D k t):=by
  let d:=sqrt k;let μ:=physicalLevelPrice D
  have P:0<D.prod:=by rcases H with ⟨a,b,c,e⟩;unfold Charges.prod;positivity
  have mp:0<μ:=sqrt_pos.mpr (by positivity)
  have dp:0<d:=sqrt_pos.mpr K
  have U:Integrable (fun t:ℝ=>t*rho D μ t):=evalSite_integrable (F:=fun t r _=>t*r)
    H O mp (by simp) (by unfold continuousTest;fun_prop)
  apply (U.comp_mul_left' dp.ne').congr
  filter_upwards with t
  change d*t*rho D μ (d*t)=t*(d*rho D μ (d*t))
  ring

theorem split_mass_continuous (b:Bool)(α β:ℝ):Continuous (fullSplitMass b α β):=by
  cases b <;> unfold fullSplitMass <;> simp only [if_true,if_false,Bool.false_eq_true] <;>fun_prop
theorem weighted_mass_continuous (b:Bool)(α β η:ℝ):Continuous (weightedSignedMass b α β η):=by
  unfold weightedSignedMass
  exact ((split_signed_selector_cont b α β).mul
    (continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id)))).div_const 2

theorem actual_profile_split_moments_integrable {α β η k:ℝ}(A:0<α)(B:0<β)(S:α+β<π)
    (H:(sortedChemicalCharges α β η).positive)(K:0<k)(b:Bool):
    let D:=sortedChemicalCharges α β η
    let q:=fun t=>η-physicalLevelPhase D k t
    let ρ:=physicalLevelDensity D k
    Integrable (fun t=>fullSplitMass b α β (q t)*ρ t^2) ∧
    Integrable (fun t=>signedSelector b α β (q t)*k*t*ρ t) ∧
    Integrable (fun t=>weightedSignedMass b α β η (q t)*ρ t^2):=by
  intro D q ρ
  have O:D.ordered:=by unfold D sortedChemicalCharges ordered;dsimp;constructor <;>linarith
  have Q(t:ℝ):q t∈closedChamber α β:=actual_level_voltage_chamber H K t
  have M:Measurable q:=measurable_const.sub (actual_level_phase_measurable D k)
  have I:Integrable (fun t=>ρ t^2):=actual_level_square_integrable H O K
  have J:Integrable (fun t=>t*ρ t):=actual_level_first_work_integrable H O K
  have bounded(F:ℝ→ℝ)(C:Continuous F):∃L:ℝ,∀t,|F (q t)|≤L:=by
    obtain ⟨L,hL⟩:=isCompact_Icc.bddAbove_image (K:=closedChamber α β) C.abs.continuousOn
    exact ⟨L,fun t=>hL (mem_image_of_mem _ (Q t))⟩
  obtain ⟨L,l⟩:=bounded (fullSplitMass b α β) (split_mass_continuous b α β)
  obtain ⟨R,r⟩:=bounded (weightedSignedMass b α β η) (weighted_mass_continuous b α β η)
  refine ⟨I.bdd_mul ((split_mass_continuous b α β).measurable.comp M).aestronglyMeasurable (ae_of_all _ l),?_,
    I.bdd_mul ((weighted_mass_continuous b α β η).measurable.comp M).aestronglyMeasurable (ae_of_all _ r)⟩
  apply (((J.const_mul k).bdd_mul ((split_signed_selector_cont b α β).measurable.comp M).aestronglyMeasurable
    (ae_of_all _ (fun t=>closed_selector_bound A B S b (Q t))))).congr
  filter_upwards with t
  simp only [Function.comp_apply]
  ring

#print axioms actual_profile_split_moments_integrable
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk
