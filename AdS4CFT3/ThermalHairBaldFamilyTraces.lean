import AdS4CFT3.ThermalHairBaldFamilyBF

/-!
# Both physical BF coefficients and one-sided horizon data

The physical scalar at general vacuum radius carries source R^(3/2);
its boundary response is R^(3/2) κ_vac(R,μ). We pull the strengthened
compact derivative estimate out to infinity along z=R/r. At the other
end, the field and its first *physical* derivative have finite
one-sided limits. Neither calculation replaces R by the temperature.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

def qSchwTrace (R μ : ℝ) : QBFTrace := ⟨R^(3/2:ℝ),R^(3/2:ℝ)*qRadiusRobin μ R⟩

lemma qSchwX_coord {R r : ℝ} (A : 0<R) (P : 0<r) :
    qBFScaledX (qSchwMode R) r=R^(3/2:ℝ)*qSchwCompactX (qShapeShift R) (qSchwZ R r) := by
  unfold qBFScaledX qSchwMode qRadiusField qStatic qSchwCompactX
  have E : r^(3/2:ℝ)*(qSchwZ R r^2)^(3/4:ℝ)=R^(3/2:ℝ) := qWeight_coord A P
  linear_combination (norm:=ring_nf) (qRed (qSchwZ R r^2)*qRadiusRel (qShapeShift R) (qSchwZ R r))*E

lemma qSchwY_coord {R r : ℝ} (A : 0<R) (p : R<r) (T : qRadiusSmall (qShapeShift R)) :
    qBFScaledY (qSchwMode R) r=R^(3/2:ℝ)*qSchwCompactY (qShapeShift R) (qSchwZ R r) := by
  have D := qBFScaledX_jet (A.trans p) ((qSchwMode_master A T).scalar r p)
  have K := (((qSchwCompactX_jet T (Ioo_subset_Ioc_self (qSchwZ_mem A p))).differentiableAt.hasDerivAt.comp r
    (qSchwZ_jet (R:=R) (A.trans p).ne')).const_mul (R^(3/2:ℝ)))
  have E : qBFScaledX (qSchwMode R)=ᶠ[𝓝 r] (fun x => R^(3/2:ℝ)*qSchwCompactX (qShapeShift R) (qSchwZ R x)) := by
    filter_upwards [Ioi_mem_nhds (A.trans p)] with x h using qSchwX_coord A h
  have J := D.unique (K.congr_of_eventuallyEq E)
  unfold qSchwCompactY; unfold qSchwZ at *
  field_simp [(A.trans p).ne'] at J ⊢
  linear_combination J

theorem qSchwMode_trace {μ R : ℝ} (A : 0<R) (M : 0<μ) (T : qRadiusSmall (qShapeShift R)) :
    QBFScalarTraceAt μ (qSchwMode R) (qSchwTrace R μ) := by
  let t := qShapeShift R
  have S := qSchwZ_uv A
  constructor
  · have J := ((radius_branch_boundary_trace M A T).comp S).const_mul (R^(3/2:ℝ))
    apply J.congr'
    filter_upwards [eventually_gt_atTop R] with r p
    let z := qSchwZ R r
    have h := qSchwZ_mem A p
    have V : μ*z/R=(r/μ)⁻¹ := by unfold z qSchwZ; field_simp [A.ne',(A.trans p).ne',M.ne']
    have E : r^(3/2:ℝ)*(z^2)^(3/4:ℝ)=R^(3/2:ℝ) := qWeight_coord A (A.trans p)
    change R^(3/2:ℝ)*(qRadiusField t z/(z^2)^(3/4:ℝ)+Real.log (μ*z/R))=
      r^(3/2:ℝ)*qRadiusField t z-R^(3/2:ℝ)*Real.log (r/μ)
    have nz : (z^2)^(3/4:ℝ)≠0 := (Real.rpow_pos_of_pos (sq_pos_of_pos h.1) _).ne'
    rw [V,Real.log_inv,←E]; field_simp [nz] <;> ring
  · have J := ((qSchwCompact_flux_refined T (Real.log (R/μ))).comp S).const_mul (R^(3/2:ℝ))
    rw [mul_zero] at J
    apply J.congr'
    filter_upwards [eventually_gt_atTop R] with r p
    change R^(3/2:ℝ)*((qLarge (qSchwZ R r^2)+Real.log (R/μ))*(qSchwCompactY t (qSchwZ R r)-1))=
      qRadLog μ r*(qBFScaledY (qSchwMode R) r-R^(3/2:ℝ))
    rw [qLog_coord A M (A.trans p),qSchwY_coord A p T]; change _=(qLarge (qSchwZ R r^2)+Real.log (R/μ))*_; ring

def qSchwCompactSlope (t z : ℝ) :=
  2*z*deriv qStatic (z^2)*qRadiusRel t z+qRadiusBase z*(-t*qWS (qRadiusWeight t) (qRadiusLoad t) z)

lemma qSchwCompactSlope_cont {t z : ℝ} (T : qRadiusSmall t) (p : z∈Ioc (0:ℝ) 1) :
    ContinuousAt (qSchwCompactSlope t) z := by
  have sq : ContinuousAt (fun x : ℝ => x^2) z := continuousAt_id.pow 2
  have v := ContinuousAt.comp (f:=fun x : ℝ => x^2) (x:=z) (qStatic_diff2 (sq_pos_of_pos p.1)).continuousAt sq
  have w := (qLoad_cont (qRadiusWeight_cont T.1)).continuousAt.mul (qSlope_cont (qRadiusLoad_cont t) p.1)
  exact ((((continuousAt_const.mul continuousAt_id).mul v).mul (qRadiusRel_jet T p).continuousAt).add
    ((qRadiusBase_jet p.1).continuousAt.mul (continuousAt_const.mul w)))

lemma qSchw_deriv_phys {R r : ℝ} (A : 0<R) (p : R<r) (T : qRadiusSmall (qShapeShift R)) :
    deriv (qSchwMode R) r=qSchwCompactSlope (qShapeShift R) (qSchwZ R r)*(-R/r^2) :=
  ((qSchwMode_zjet T (Ioo_subset_Ioc_self (qSchwZ_mem A p))).comp r (qSchwZ_jet (A.trans p).ne')).deriv

lemma qSchw_derivative_cont {R : ℝ} (A : 0<R) (T : qRadiusSmall (qShapeShift R)) :
    ContinuousOn (deriv (qSchwMode R)) (Ioi R) := by
  have C : ContinuousOn (fun r => qSchwCompactSlope (qShapeShift R) (qSchwZ R r)*(-R/r^2)) (Ioi R) := by
    intro r p
    exact (((qSchwCompactSlope_cont T (Ioo_subset_Ioc_self (qSchwZ_mem A p))).comp
      (qSchwZ_jet (A.trans p).ne').continuousAt).mul
        (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 (A.trans p).ne'))).continuousWithinAt
  exact C.congr (fun _ p => qSchw_deriv_phys A p T)

theorem qSchwMode_horizon {R : ℝ} (A : 0<R) (T : qRadiusSmall (qShapeShift R)) :
    Tendsto (qSchwMode R) (𝓝[>]R) (𝓝 (qRadiusField (qShapeShift R) 1)) ∧
    Tendsto (deriv (qSchwMode R)) (𝓝[>]R) (𝓝 (qSchwCompactSlope (qShapeShift R) 1*(-R/R^2))) := by
  have Z := (qSchwZ_horizon A).mono_right nhdsWithin_le_nhds
  have I : Tendsto id (𝓝[>]R) (𝓝 R) := tendsto_id.mono_left nhdsWithin_le_nhds
  have L := (qSchwCompactSlope_cont T (show (1:ℝ)∈Ioc 0 1 from ⟨zero_lt_one,le_rfl⟩)).tendsto.comp Z
  refine ⟨(radius_field_regular T).continuousAt.tendsto.comp Z,?_⟩
  apply (L.mul (tendsto_const_nhds.div (I.pow 2) (pow_ne_zero 2 A.ne'))).congr'
  filter_upwards [self_mem_nhdsWithin] with r p using (qSchw_deriv_phys A p T).symm

#print axioms qSchwMode_trace
#print axioms qSchwMode_horizon
end
end AdS4CFT3.Scalar.Thermal
