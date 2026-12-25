import AdS4CFT3.TwistedFlavorAnnulusExhaustion
/-! # The exhausted microscopic disk law equals the physical KKT density
The unsigned phase integral and the signed phase integral are explicitly
different Fourier masses. Only after combining the latter with the
original CS term can the complementary wall multiplier be removed.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set MeasureTheory Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate RadialBethe
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem original_channel_integrability (p:Region) (q d:ℝ) :
    IntegrableOn (pairDiskKernel p q d) (Ioi (0:ℝ)) ∧ IntegrableOn (signedDisk p q) (Ioi (0:ℝ)) := by
  have meas(θ:ℝ):Measurable (fun s:ℝ=>realLog θ (-s)):=by unfold realLog node;fun_prop
  have A:Measurable (pairDiskKernel p q d):=by
    simp_rw [funext (fun s=>pair_from_realLog p q d s)]
    exact (((((meas d).const_mul 4).sub (meas _)).sub (meas _)).sub (meas _)).sub (meas _)
  have B:Measurable (signedDisk p q):=((meas _ |>.add (meas _)).sub (meas _)).sub (meas _)
  constructor
  · apply (majorant_integrable.const_mul 8).mono' A.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs;exact (physical_disk_abs p q d hs).1
  · apply (majorant_integrable.const_mul 4).mono' B.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ)))] with s hs;exact (physical_disk_abs p q 0 hs).2

def selectedBulkDensity (p:Region) (η v:ℝ) :=
  let D:=sortedD p η
  2*handleMass p (η-v) 0+wallSelector p (η-v)*(D.e-D.sum*v)

theorem selected_bulk_cont (p:Region) (η:ℝ):Continuous (selectedBulkDensity p η):=by
  have H:=wall_selector_cont p
  unfold selectedBulkDensity handleMass;fun_prop

theorem integral_of_both_disk_channels {p:Region} {η v:ℝ} (hv:volt (sortedD p η) v) :
    2*fullDiagMass p η v=selectedBulkDensity p η v := by
  let D:=sortedD p η;let q:=η-v
  have I:=original_channel_integrability p q 0
  unfold fullDiagMass;simp_rw [mixed_disk_diagonal]
  rw [integral_add I.1 (I.2.const_mul _),integral_const_mul,physical_kernel_mass
    ((sorted_volt p η v).mp hv) (by simp;positivity)]
  have z:=true_signed_disk_mass hv
  change 2*(∫s:ℝ in Ioi 0,signedDisk p q s)=D.e-D.sum*v at z
  change 2*(handleMass p q 0+wallSelector p q*(∫s:ℝ in Ioi 0,signedDisk p q s))=
    2*handleMass p q 0+wallSelector p q*(D.e-D.sum*v)
  linarith only [congrArg (fun u:ℝ=>wallSelector p q*u) z]

theorem selected_bulk_sum_rule {p:Region} {η k:ℝ} (h:Independent.allowed p η) (kp:0<k) :
    continuumSelectedWork p η k+fullSelectedDisk p η k=predictedHandleCoefficient (sortedD p η) k := by
  let D:=sortedD p η;let r:=rhoLevel D k;let z:=phaseLevel D k;let R:=chartRadius D k
  let W:=fun t:ℝ=>k*t*wallSelector p (η-z t)
  let V:=fun t:ℝ=>selectedBulkDensity p η (z t)
  have H:=sorted_pos h;have ord:=sorted_order p η;have vc:Continuous z:=voltage_cont H ord
  have cw:Continuous (fun t:ℝ=>k*chartClamp R t*wallSelector p (η-z t)):=
    (continuous_const.mul (chart_clamp_cont R)).mul ((wall_selector_cont p).comp (continuous_const.sub vc))
  obtain ⟨B,bp,b⟩:=selector_global_cap p
  have wb(t:ℝ):|k*chartClamp R t*wallSelector p (η-z t)|≤k*R*B:=by
    rw [abs_mul,abs_mul,abs_of_pos kp]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (abs_le.mpr (chart_clamp_mem (chart_pos D k).le t)) kp.le)
      (b _) (abs_nonneg _) (mul_nonneg kp.le (chart_pos D k).le)
  have iwork:Integrable (fun t=>W t*r t):=by
    apply ((level_rho_int H ord kp).bdd_mul cw.aestronglyMeasurable (ae_of_all _ wb)).congr
    filter_upwards with t
    change k*chartClamp R t*wallSelector p (η-z t)*r t=W t*r t
    by_cases inside:t∈Set.Icc (-R) R
    · simp only [chart_clamp_id inside,W]
    · have out:t<start D k ∨ stop D k≤t:=by
        by_contra! yes;apply inside
        obtain ⟨lo,hi⟩:=clipping_extremes D k;exact ⟨lo.le.trans yes.1,yes.2.le.trans hi.le⟩
      have e:r t=0:=outside_zero H ord kp out;rw [e];ring
  have vi:Integrable (fun t=>V t*(r t)^2):=by
    have cv:=selected_bulk_cont p η
    obtain ⟨L,cap⟩:=isCompact_Icc.bddAbove_image (K:=Set.Icc (-D.c) D.a) cv.abs.continuousOn
    exact weighted_profile_integrable H ord kp (cv.comp vc)
      (fun t=>cap (mem_image_of_mem _ (level_point H kp t).angle))
  have disk:fullSelectedDisk p η k=∫t:ℝ,V t*(r t)^2:=by
    unfold fullSelectedDisk weightedSquareProfile;rw [←integral_const_mul]
    apply integral_congr_ae;filter_upwards with t
    change 2*(fullDiagMass p η (z t)*(r t)^2)=V t*(r t)^2
    rw [←mul_assoc,integral_of_both_disk_channels (level_point H kp t).angle]
  change (∫t:ℝ,W t*r t)+fullSelectedDisk p η k=_
  rw [disk,←integral_add iwork vi,←exact_continuum_handle_coefficient h kp]
  apply integral_congr_ae;filter_upwards with t
  have K:=complementary_selector h (level_point H kp t)
  change r t*|k*t+(D.e-D.sum*z t)*r t|=r t*wallSelector p (η-z t)*(k*t+(D.e-D.sum*z t)*r t) at K
  change k*t*wallSelector p (η-z t)*r t+(2*handleMass p (η-z t) 0+wallSelector p (η-z t)*(D.e-D.sum*z t))*(r t)^2=
    2*(r t)^2*handleMass p (η-z t) 0+r t*|k*t+(D.e-D.sum*z t)*r t|
  rw [K];ring

#print axioms original_channel_integrability
#print axioms selected_bulk_sum_rule
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
