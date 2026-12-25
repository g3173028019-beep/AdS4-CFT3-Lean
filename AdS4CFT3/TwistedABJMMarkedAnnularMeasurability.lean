import AdS4CFT3.TwistedABJMOriginalProfileMagneticIntegrability
import Mathlib.MeasureTheory.Integral.Prod
/-! # Measurability of parameterized physical annuli even on pole loci -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.IndependentDisk
open Real Set MeasureTheory
open AdS4CFT3.Twisted.CyclicSector.SplitDiagonal
open AdS4CFT3.Twisted.RadialBethe
theorem joint_disk_log_measurable:
    Measurable (fun z:ℝ×ℝ=>diskLog z.1 z.2):=by
  have E:Continuous (fun z:ℝ×ℝ=>node z.1 (-z.2)):=by unfold node RadialBethe.phase;fun_prop
  exact Real.measurable_log.comp E.norm.measurable

set_option maxHeartbeats 800000 in
theorem actual_split_band_measurable (b:Bool)(α β:ℝ)(q:ℝ→ℝ)(Q:Measurable q)(m:ℕ):
    AEStronglyMeasurable (fun t:ℝ=>∫s in cutoffSet m,splitKernel b α β (q t) s) volume:=by
  let f:ℝ×ℝ→ℝ:=fun z=>splitKernel b α β (q z.1) z.2
  have L (θ:ℝ→ℝ)(M:Measurable θ):Measurable (fun z:ℝ×ℝ=>diskLog (θ (q z.1)) z.2):=by
    have h1:Measurable (fun z:ℝ×ℝ=>θ (q z.1)):=M.comp (Q.comp measurable_fst)
    have h2:Measurable (fun z:ℝ×ℝ=>(θ (q z.1),z.2)):=h1.prodMk measurable_snd
    change Measurable ((fun z:ℝ×ℝ=>diskLog z.1 z.2) ∘ (fun z:ℝ×ℝ=>(θ (q z.1),z.2)))
    exact joint_disk_log_measurable.comp h2
  have U:Measurable f:=by
    cases b
    · exact (L (highRight β) (show Measurable (highRight β) from ((continuous_const.sub continuous_id).add continuous_const).measurable)).sub
        (L (highLeft β) (show Measurable (highLeft β) from ((continuous_const.sub continuous_id).sub continuous_const).measurable))
    · exact (L (lowLeft α) (show Measurable (lowLeft α) from ((continuous_const.sub continuous_id).sub continuous_const).measurable)).sub
        (L (lowRight α) (show Measurable (lowRight α) from ((continuous_const.sub continuous_id).add continuous_const).measurable))
  have Z:StronglyMeasurable f:=U.stronglyMeasurable
  have W:StronglyMeasurable (fun t:ℝ=>∫s:ℝ,f (t,s) ∂(volume.restrict (cutoffSet m))):=
    Z.integral_prod_right'
  exact W.aestronglyMeasurable

set_option maxHeartbeats 800000 in
theorem actual_signed_band_measurable (b:Bool)(α β:ℝ)(q:ℝ→ℝ)(Q:Measurable q)(m:ℕ):
    AEStronglyMeasurable (fun t:ℝ=>∫s in cutoffSet m,weightedSignedDisk b α β (q t) s) volume:=by
  let f:ℝ×ℝ→ℝ:=fun z=>weightedSignedDisk b α β (q z.1) z.2
  have L (θ:ℝ→ℝ)(M:Measurable θ):Measurable (fun z:ℝ×ℝ=>diskLog (θ (q z.1)) z.2):=by
    have h1:Measurable (fun z:ℝ×ℝ=>θ (q z.1)):=M.comp (Q.comp measurable_fst)
    have h2:Measurable (fun z:ℝ×ℝ=>(θ (q z.1),z.2)):=h1.prodMk measurable_snd
    change Measurable ((fun z:ℝ×ℝ=>diskLog z.1 z.2) ∘ (fun z:ℝ×ℝ=>(θ (q z.1),z.2)))
    exact joint_disk_log_measurable.comp h2
  have U:Measurable f:=
    ((split_signed_selector_cont b α β).measurable.comp (Q.comp measurable_fst)).mul
    ((((L (lowLeft α) (show Measurable (lowLeft α) from ((continuous_const.sub continuous_id).sub continuous_const).measurable)).add (L (lowRight α) (show Measurable (lowRight α) from ((continuous_const.sub continuous_id).add continuous_const).measurable))).sub
      (L (highLeft β) (show Measurable (highLeft β) from ((continuous_const.sub continuous_id).sub continuous_const).measurable))).sub (L (highRight β) (show Measurable (highRight β) from ((continuous_const.sub continuous_id).add continuous_const).measurable)))
  have Z:StronglyMeasurable f:=U.stronglyMeasurable
  have W:StronglyMeasurable (fun t:ℝ=>∫s:ℝ,f (t,s) ∂(volume.restrict (cutoffSet m))):=
    Z.integral_prod_right'
  exact W.aestronglyMeasurable

#print axioms actual_split_band_measurable
#print axioms actual_signed_band_measurable
end AdS4CFT3.Twisted.CyclicSector.IndependentDisk
