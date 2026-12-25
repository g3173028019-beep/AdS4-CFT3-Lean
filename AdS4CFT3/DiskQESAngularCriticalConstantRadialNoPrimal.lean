import AdS4CFT3.DiskQESAngularCriticalConstantRadialInversePole

/-!
# Critical constant radial source: finite exact entropy infimum but no actual weak QES

The unique full physical dual optimizer exists at
the sharp critical amplitude. Its weighted inverse
radial component has the true one-sided quadratic
energy pole at the interior saturation peak, and
hence fails L² on the actual product disk measure.
No physical periodic finite-energy minimizer can
exist, independently of angular symmetry of trial
surfaces: any attained primal's normalized current
would have to be the unique dual optimizer.
This exhibits a genuine strict distinction between
finite original entropy infimum and QES attainment.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance : IsFiniteMeasure fullCircleVolume:=by unfold fullCircleVolume;infer_instance

theorem general_radial_inverse_weighted_representative {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ):
    (fun x=>(generalRadialNaturalCurrent S eps) 0 x/sqrt (actualWeakDualGap (generalRadialNaturalCurrent S eps) x))
      =ᵐ[diskMeasure] (fun x=>actualRadialInverseWeighted eps F x.1) := by
  filter_upwards [(general_radial_natural_current_representatives S eps).1,
    general_radial_natural_current_gap S eps] with x R G
  unfold actualRadialInverseWeighted
  rw [R,G]

theorem actual_radial_inverse_L2_implies_one_dimensional_square {F : ℝ→ℝ} (S : PrescribedRadialAffineSource F)
    (eps : ℝ) (I : PhysicalDualInverseIntegrable (generalRadialNaturalCurrent S eps)):
    IntegrableOn (fun t=>(actualRadialInverseWeighted eps F t)^2) (Ioo (0:ℝ) 1) volume := by
  have L:MemLp (fun x=>actualRadialInverseWeighted eps F x.1) 2 diskMeasure:=
    (I 0).ae_eq (general_radial_inverse_weighted_representative S eps)
  have Z:fullCircleVolume≠0:=by
    intro H
    have M:=full_circle_real_mass
    rw [H] at M
    simp [Measure.real] at M
  exact (Integrable.comp_fst_iff Z).mp L.integrable_sq

theorem actual_critical_radial_inverse_not_L2 {eps M : ℝ}
    (A : (eps*M)^2*constantRadialPeakCapacity=1):
    ¬PhysicalDualInverseIntegrable (generalRadialNaturalCurrent (prescribed_constant_radial_source M) eps) := by
  intro I
  let a:=constantRadialPeakDepth
  let c:=constantRadialPeakCapacity
  let w:=criticalRadialPoleWidth
  have C:0<c:=constant_radial_peak_capacity_pos
  have W:0<w:=critical_radial_pole_width_pos
  have L:=actual_radial_inverse_L2_implies_one_dimensional_square (prescribed_constant_radial_source M) eps I
  have J:IntegrableOn (fun t=>(actualRadialInverseWeighted eps (fun _=>M) t)^2) (Ioo a (a+w)) volume:=
    L.mono_set (fun t T=>critical_radial_pole_strip T)
  have H:IntegrableOn (fun t=>(c/20)/(t-a)^2) (Ioo a (a+w)) volume:=by
    apply J.mono'
    · exact (show Measurable (fun t:ℝ=>(c/20)/(t-a)^2) by fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t T
      rw [Real.norm_of_nonneg (div_nonneg (by positivity) (sq_nonneg _))]
      exact actual_critical_radial_inverse_weighted_pole A T
  have HI:IntervalIntegrable (fun t=>(c/20)/(t-a)^2) volume a (a+w):=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (by linarith only [W])).mpr H
  have K:=HI.comp_add_right a
  have KI:IntervalIntegrable (fun x:ℝ=>(c/20)/x^2) volume 0 w:=by
    simpa only [add_sub_cancel_right,add_sub_cancel_left,sub_self] using K
  have KU:IntervalIntegrable (fun x:ℝ=>20/c*((c/20)/x^2)) volume 0 w:=KI.const_mul _
  have U:IntervalIntegrable (fun x:ℝ=>1/x^2) volume 0 w:=by
    have Q:(fun x:ℝ=>20/c*((c/20)/x^2))=(fun x:ℝ=>1/x^2):=by
      funext x
      rw [←mul_div_assoc]
      congr 1
      field_simp [C.ne']
    rwa [Q] at KU
  have V:IntegrableOn (fun x:ℝ=>1/x^2) (Ioo (0:ℝ) w) volume:=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le W.le).mp U
  have V0:IntegrableOn (fun x:ℝ=>x^(-2:ℝ)) (Ioo (0:ℝ) w) volume:=by
    apply V.congr_fun _ measurableSet_Ioo
    intro x X
    change 1/x^2=x^(-2:ℝ)
    rw [rpow_neg X.1.le,rpow_two,one_div]
  have Impossible:= (intervalIntegral.integrableOn_Ioo_rpow_iff W).mp V0
  norm_num at Impossible

theorem actual_critical_constant_radial_no_primal_qes {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) {eps M : ℝ} (E : 0<eps)
    (A : (eps*M)^2*constantRadialPeakCapacity=1):
    ¬∃u:periodicPhysicalClosure H P,exactPeriodicQESResidual H P u
      (generalRadialDiskForce (prescribed_constant_radial_source M)) eps=0 := by
  rintro ⟨u,U⟩
  let S:=prescribed_constant_radial_source M
  let F:=generalRadialDiskForce S
  let j:=generalRadialNaturalCurrent S eps
  let k:=exactWeakAreaForceVector u.1
  have G:∀t∈Ioo (0:ℝ) 1,0≤exactRadialCurrentGap t (radialAffineStateCurrent eps (fun _=>M) t):=
    fun _ T=>actual_constant_radial_critical_gap_nonneg A.le T
  have J:=general_radial_current_certificate H P S eps G
  have M0:=actual_general_radial_nonsupercritical_dual_optimal H P S E G
  obtain ⟨K,_,M1⟩:=actual_exact_affine_qes_dual_attainment H P F E u U
  have B:j=k:=actual_affine_dual_minimum_unique H P F eps J K M0 M1
  have I:PhysicalDualInverseIntegrable k:=actual_weak_area_force_inverse_integrable u.1
  rw [←B] at I
  exact actual_critical_radial_inverse_not_L2 A I

#print axioms actual_critical_radial_inverse_not_L2
#print axioms actual_critical_constant_radial_no_primal_qes
end AdS4CFT3.DiskQES.Angular
