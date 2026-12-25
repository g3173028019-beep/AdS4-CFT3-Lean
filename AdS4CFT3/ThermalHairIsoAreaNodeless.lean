import AdS4CFT3.ThermalHairIsoAreaBranch
import AdS4CFT3.ThermalHairSymplecticFlux

/-!
# A nodeless tangent of a genuine finite-amplitude hairy solution

A generic smooth perturbation of a positive function tending to zero
need not remain positive on a noncompact exterior. The Banach variables
resolve this by factoring out the same positive archived Euler mode
on the *entire* compactified interval, including both endpoints.
The normalized tangent ratio is uniformly close to one in C⁰.
Linearity of the Green reconstruction also identifies its full strong
BF trace, not just the coefficient of the leading logarithm.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- The source-free radial reconstruction of the normalized ratio. -/
def qTangentGreen : QProfile →L[ℝ] QProfile := qIGOp.comp ((-2:ℝ) • qZOp)

def qIsoAreaSourceZ (g γ a : ℝ) : QProfile := a^3 • (qIsoAreaY g γ a).1

def qIsoAreaTangentField (g γ a : ℝ) : ℝ → ℝ := qPDot (qIsoAreaField g γ) a

lemma qRatioP_source_splitting (a : ℝ) (y : QSY) :
    qRatioP a y=a • (1:QProfile)+qTangentGreen (a^3 • y.1) := by
  unfold qRatioP qHSection qTangentGreen qPSolve
  change a • (1+a^2 • qIGOp ((-2:ℝ) • qZOp y.1))=
    a • (1:QProfile)+qIGOp ((-2:ℝ) • qZOp (a^3 • y.1))
  simp only [smul_add,map_smul,smul_smul]
  congr 1
  ring_nf

lemma qIsoAreaSourceZ_C1 (g γ : ℝ) : ContDiffAt ℝ 1 (qIsoAreaSourceZ g γ) 0 :=
  (show ContDiffAt ℝ 1 (fun a : ℝ => a^3) 0 by fun_prop).smul (contDiffAt_fst.comp 0 (qIsoAreaY_C1 g γ))

lemma qIsoAreaSourceZ_zero_jet (g γ : ℝ) : HasDerivAt (qIsoAreaSourceZ g γ) 0 0 := by
  have D := (contDiffAt_fst.comp 0 (qIsoAreaY_C1 g γ)).differentiableAt one_ne_zero
  have V := ((hasDerivAt_id' (0:ℝ)).fun_pow 3).smul D.hasDerivAt
  apply V.congr_deriv
  simp

lemma qIsoArea_ratio_jet {g γ a : ℝ} (D : DifferentiableAt ℝ (qIsoAreaSourceZ g γ) a) :
    HasDerivAt (fun b => qRatioP b (qIsoAreaY g γ b)) (1+qTangentGreen (deriv (qIsoAreaSourceZ g γ) a)) a := by
  have E := qTangentGreen.hasFDerivAt.comp_hasDerivAt a D.hasDerivAt
  have S := ((hasDerivAt_id' a).smul_const (1:QProfile)).fun_add E
  exact (S.congr_of_eventuallyEq (Eventually.of_forall fun b => qRatioP_source_splitting b _)).congr_deriv (by simp)

/-- The actual scalar amplitude variation divided by the (fixed)
reference zero mode has an explicit profile on the entire compact
radial interval. No division by the field itself is necessary. -/
lemma qIsoAreaTangent_eval {g γ a r : ℝ} (P : 1≤r)
    (D : DifferentiableAt ℝ (qIsoAreaSourceZ g γ) a) :
    let u := qUAR 1 r
    qIsoAreaTangentField g γ a r=qStatic u*(1+qEvaluate (qTangentGreen (deriv (qIsoAreaSourceZ g γ) a)) u) := by
  let u := qUAR 1 r
  have I : u∈Icc (0:ℝ) 1 := by
    rcases eq_or_lt_of_le P with E|E
    · subst r; norm_num [u,qUAR]
    · exact Ioo_subset_Icc_self (qUAR_mem zero_lt_one E)
  have J := ((qClEv u).hasFDerivAt.comp_hasDerivAt a (qIsoArea_ratio_jet D)).const_mul (qStatic u)
  have H : (fun b => qIsoAreaField g γ b r) =ᶠ[𝓝 a] (fun b => qStatic u*qClEv u (qRatioP b (qIsoAreaY g γ b))) := by
    apply Eventually.of_forall; intro b
    change qStatic u*qHairH b (qIsoAreaY g γ b).1 u=qStatic u*qEvaluate (qRatioP b (qIsoAreaY g γ b)) u
    rw [qRatioP_eval _ _ I]
  exact (J.congr_of_eventuallyEq H).deriv

/-- At every exterior point, the amplitude perturbation itself is a
source-one reconstructed field with the *differentiated* compact
source profile. This includes its derivatives by local equality. -/
lemma qIsoAreaTangent_equals_reconstruction {g γ a r : ℝ} (P : 1≤r)
    (D : DifferentiableAt ℝ (qIsoAreaSourceZ g γ) a) :
    qIsoAreaTangentField g γ a r=qPull 1 (qHairField 1 (deriv (qIsoAreaSourceZ g γ) a)) r := by
  rw [qIsoAreaTangent_eval P D]
  let u := qUAR 1 r
  let z := deriv (qIsoAreaSourceZ g γ) a
  have I : u∈Icc (0:ℝ) 1 := by
    rcases eq_or_lt_of_le P with E|E
    · subst r; norm_num [u,qUAR]
    · exact Ioo_subset_Icc_self (qUAR_mem zero_lt_one E)
  change qStatic u*(1+qEvaluate (qTangentGreen z) u)=qStatic u*qHairH 1 z u
  rw [←qRatioP_eval 1 (z,0) I,qRatioP_source_splitting]
  simp [qEvaluate]

/-- Uniform sign on the full physical exterior and horizon. The
elementary bound is relative to the positive archived Euler function,
not a false uniform positive lower bound on a decaying physical field. -/
theorem actual_fixed_area_tangent_nodeless (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, ∀ r, 1≤r → 0<qIsoAreaTangentField g γ a r := by
  have C := qIsoAreaSourceZ_C1 g γ
  have U : ContinuousAt (deriv (qIsoAreaSourceZ g γ)) 0 :=
    (C.continuousAt_fderiv one_ne_zero).clm_apply (g:=fun _ => 1) continuousAt_const
  have V := (qTangentGreen.continuous.continuousAt.comp U).norm
  have H : ‖qTangentGreen (deriv (qIsoAreaSourceZ g γ) 0)‖<1 := by
    rw [(qIsoAreaSourceZ_zero_jet g γ).deriv,map_zero,norm_zero]; norm_num
  filter_upwards [V.eventually_lt continuousAt_const H,C.eventually (by decide)] with a N A
  intro r P
  rw [qIsoAreaTangent_eval P (A.differentiableAt one_ne_zero)]
  let u := qUAR 1 r
  have ur : 0<u := sq_pos_of_pos (div_pos zero_lt_one (zero_lt_one.trans_le P))
  apply mul_pos (qStatic_pos ur)
  have B := (qTangentGreen (deriv (qIsoAreaSourceZ g γ) a)).norm_coe_le_norm ⟨qClamp u,qClamp_mem u⟩
  have X : |qEvaluate (qTangentGreen (deriv (qIsoAreaSourceZ g γ) a)) u|<1 := B.trans_lt N
  change 0<1+qEvaluate (qTangentGreen (deriv (qIsoAreaSourceZ g γ) a)) u
  linarith [(abs_lt.mp X).1]

lemma QBFScalarTraceAt.congr_exterior {μ R : ℝ} {f u : ℝ → ℝ} {z : QBFTrace}
    (T : QBFScalarTraceAt μ f z) (H : ∀ r, R<r → u r=f r) : QBFScalarTraceAt μ u z := by
  have E (r : ℝ) (P : R<r) : u =ᶠ[𝓝 r] f := by
    filter_upwards [Ioi_mem_nhds P] with t h using H t h
  constructor
  · apply T.response.congr'
    filter_upwards [eventually_gt_atTop R] with r p
    unfold qBFScaledX; rw [H r p]
  · apply T.slope.congr'
    filter_upwards [eventually_gt_atTop R] with r p
    unfold qBFScaledY qBFScaledX; rw [H r p,(E r p).deriv_eq]

/-- Both logarithmic traces of the *actual* nodeless tangent, including
the log-weighted radial derivative error. Its normalized source is one
throughout the finite-amplitude branch, not just in the bald limit. -/
theorem actual_fixed_area_tangent_trace {μ : ℝ} (M : 0<μ) (g γ : ℝ) :
    ∀ᶠ a : ℝ in 𝓝 0, QBFScalarTraceAt μ (qIsoAreaTangentField g γ a)
      ⟨1,qBFBeta 1 μ 1 (deriv (qIsoAreaSourceZ g γ) a)⟩ := by
  filter_upwards [(qIsoAreaSourceZ_C1 g γ).eventually (by decide)] with a A
  let z := deriv (qIsoAreaSourceZ g γ) a
  have J := qPhysical_BF_data zero_lt_one M 1 z
  have K : QBFScalarTraceAt μ (qPull 1 (qHairField 1 z)) ⟨1,qBFBeta 1 μ 1 z⟩ := by
    refine ⟨?_,?_⟩
    · simpa only [qBFAlpha,Real.one_rpow,mul_one,qBFScaledX,qCutScaleLog,qRadBF,qRadLog,qBFScaledY,qRadBFY] using J.1
    · simpa only [qBFAlpha,Real.one_rpow,mul_one,qBFScaledX,qCutScaleLog,qRadBF,qRadLog,qBFScaledY,qRadBFY] using J.2
  exact K.congr_exterior (R:=1) (fun _ h => qIsoAreaTangent_equals_reconstruction h.le (A.differentiableAt one_ne_zero))

#print axioms qIsoAreaTangent_equals_reconstruction
#print axioms actual_fixed_area_tangent_nodeless
#print axioms actual_fixed_area_tangent_trace
end
end AdS4CFT3.Scalar.Thermal
