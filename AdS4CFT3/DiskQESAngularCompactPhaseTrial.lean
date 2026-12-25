import AdS4CFT3.DiskQESAngularPeriodicWeakHeightCorrection
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# Actual compact smooth periodic single-phase test functions

Every C² radial bump supported strictly inside the physical
chart, multiplied by a genuine integer-frequency circle mode,
is an admissible physical graph. The two true derivatives
are exactly the radial and angular products. No source
equation is imposed on the test, which is important for
extracting weak mode equations and interior regularity.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open Harmonic AnnularRT
local instance compactPhaseDiskFinite : IsFiniteMeasure diskMeasure := by unfold diskMeasure;infer_instance

def compactPhaseTrial (n : ℕ) (α : ℝ) (η : ℝ→ℝ) (t φ : ℝ) :=
  η t*cos ((n:ℝ)*φ+α)

theorem compact_phase_radial {η : ℝ→ℝ} (E : ContDiff ℝ 2 η) (n : ℕ) (α t φ : ℝ):
    graphRadial (compactPhaseTrial n α η) t φ=phaseModeR n α η (t,φ) :=
  (((E.differentiable (by norm_num) t).hasDerivAt).mul_const (cos ((n:ℝ)*φ+α))).deriv

theorem compact_phase_angular (η : ℝ→ℝ) (n : ℕ) (α t φ : ℝ):
    graphAngular (compactPhaseTrial n α η) t φ=phaseModeA n α η (t,φ) := by
  unfold graphAngular compactPhaseTrial phaseModeA
  have D:=((((hasDerivAt_id' φ).const_mul (n:ℝ)).add_const α).cos.const_mul (η t))
  apply D.deriv.trans
  ring

theorem compact_phase_periodic (η : ℝ→ℝ) (n : ℕ) (α : ℝ):
    CirclePeriodicGraph (compactPhaseTrial n α η) := by
  intro t φ
  unfold compactPhaseTrial
  rw [show (n:ℝ)*(φ+2*π)+α=(n:ℝ)*φ+α+(n:ℝ)*(2*π) by ring,cos_add_nat_mul_two_pi]

theorem compact_phase_jets {η : ℝ→ℝ} (E : ContDiff ℝ 2 η) (n : ℕ) (α : ℝ):
    InteriorGraphJets (compactPhaseTrial n α η) := by
  have D:Differentiable ℝ η:=E.differentiable (by norm_num)
  have DD:Differentiable ℝ (deriv η):=(E.deriv' (n:=1)).differentiable (by simp)
  constructor
  · intro t T φ;exact (D t).mul_const _
  · intro t T φ;unfold compactPhaseTrial;fun_prop
  · intro t T φ
    have J:DifferentiableAt ℝ (fun x=>phaseModeR n α η (x,φ)) t:=by
      change DifferentiableAt ℝ (fun x=>deriv η x*cos ((n:ℝ)*φ+α)) t
      exact (DD t).mul_const _
    exact J.congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_phase_radial E n α x φ)
  · intro t T φ
    have J:DifferentiableAt ℝ (fun x=>phaseModeA n α η (x,φ)) t:=by
      unfold phaseModeA;fun_prop
    exact J.congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_phase_angular η n α x φ)
  · intro t T φ
    have J:DifferentiableAt ℝ (fun x=>phaseModeR n α η (t,x)) φ:=by unfold phaseModeR;fun_prop
    exact J.congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_phase_radial E n α t x)
  · intro t T φ
    have J:DifferentiableAt ℝ (fun x=>phaseModeA n α η (t,x)) φ:=by unfold phaseModeA;fun_prop
    exact J.congr_of_eventuallyEq (Eventually.of_forall fun x=>compact_phase_angular η n α t x)

theorem compact_trial_deriv_outside {η : ℝ→ℝ} {a b t : ℝ}
    (K : ∀z∉Icc a b,η z=0) (T : t∉Icc a b):
    deriv η t=0 := by
  have E:η=ᶠ[𝓝 t] fun _=>0:=by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds T] with z Z
    exact K z Z
  rw [E.deriv_eq,deriv_const]

theorem compact_phase_quad_integrable {η : ℝ→ℝ} (E : ContDiff ℝ 2 η)
    {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀t∉Icc a b,η t=0) (n : ℕ) (α : ℝ):
    Integrable (fullQuad (measuredGraphR (compactPhaseTrial n α η)) (measuredGraphA (compactPhaseTrial n α η))) diskMeasure := by
  let Q:=fullQuad (phaseModeR n α η) (phaseModeA n α η)
  have R:Continuous (phaseModeR n α η):=by
    unfold phaseModeR
    have C:Continuous (deriv η):=(E.deriv' (n:=1)).continuous
    fun_prop
  have U:Continuous (phaseModeA n α η):=by
    unfold phaseModeA
    have C:=E.continuous
    fun_prop
  let S:=Icc a b ×ˢ Icc (0:ℝ) (2*π)
  have C:ContinuousOn Q S:=by
    have T : ∀x∈S,x.1∈Ioo (0:ℝ) 1:=fun x X=>⟨A.trans_le X.1.1,X.1.2.trans_lt B⟩
    unfold Q fullQuad quadratic
    have P:ContinuousOn (fun x:ℝ×ℝ=>radialWeight x.1) S:=by
      intro x X;exact ((jacobi_radial_weight_d (T x X)).continuousAt.comp continuous_fst.continuousAt).continuousWithinAt
    have W:ContinuousOn (fun x:ℝ×ℝ=>angularWeight x.1) S:=by
      intro x X
      have D:ContinuousAt angularWeight x.1:=by
        unfold angularWeight ang
        fun_prop (disch:=exact (mul_pos (sq_pos_of_pos (T x X).1) (Renyi.Disk.gap (T x X).1.le (T x X).2)).ne')
      exact (D.comp continuous_fst.continuousAt).continuousWithinAt
    exact ((P.mul (R.continuousOn.pow 2)).add (W.mul (U.continuousOn.pow 2))).div_const 2
  have I:IntegrableOn Q S diskMeasure:=C.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have J:Integrable (S.indicator Q) diskMeasure:=(integrable_indicator_iff (s:=S) (measurableSet_Icc.prod measurableSet_Icc)).2 I
  have M:∀ᵐx ∂diskMeasure,x.2∈Ioc (0:ℝ) (2*π):=by
    unfold diskMeasure
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.preimage measurable_snd)).mpr
    exact Eventually.of_forall fun t=>ae_restrict_mem measurableSet_Ioc
  apply J.congr
  filter_upwards [M] with x X
  unfold fullQuad measuredGraphR measuredGraphA
  rw [compact_phase_radial E,compact_phase_angular]
  by_cases T:x.1∈Icc a b
  · exact Set.indicator_of_mem (s:=S) ⟨T,Ioc_subset_Icc_self X⟩ _
  · rw [Set.indicator_of_notMem (s:=S) (fun (Y:x∈S)=>T Y.1)]
    unfold phaseModeR phaseModeA quadratic
    rw [K x.1 T,compact_trial_deriv_outside K T];ring

theorem compact_phase_trial_uv {η : ℝ→ℝ} (E : ContDiff ℝ 2 η)
    {a b : ℝ} (A : 0<a) (K : ∀t∉Icc a b,η t=0) (n : ℕ) (α : ℝ):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|compactPhaseTrial n α η t φ|≤C*t^3 := by
  obtain ⟨c,C⟩:=isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) 1) (f:=fun t=>|η t|) (E.continuous.abs.continuousOn)
  have L:∀t∈Icc (0:ℝ) 1,|η t|≤max c 0:=fun t T=>(C ⟨t,T,rfl⟩).trans (le_max_left _ _)
  refine ⟨max c 0/a^3,div_nonneg (le_max_right _ _) (pow_nonneg A.le _),?_⟩
  intro t T φ
  by_cases X:t∈Icc a b
  · unfold compactPhaseTrial
    rw [abs_mul]
    calc
      _≤|η t| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
      _≤max c 0:=by simpa using L t T
      _≤max c 0/a^3*t^3:=by
        calc
          max c 0=max c 0/a^3*a^3:=by field_simp [A.ne']
          _≤_:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ A.le X.1 3) (div_nonneg (le_max_right _ _) (pow_nonneg A.le _))
  · unfold compactPhaseTrial;rw [K t X,zero_mul,abs_zero]
    exact mul_nonneg (div_nonneg (le_max_right _ _) (pow_nonneg A.le _)) (pow_nonneg T.1 _)

theorem compact_phase_trial_physical {η : ℝ→ℝ} (E : ContDiff ℝ 2 η)
    {a b : ℝ} (A : 0<a) (B : b<1) (K : ∀t∉Icc a b,η t=0) (n : ℕ) (α : ℝ):
    PhysicalFiniteGraph (compactPhaseTrial n α η) ∧ CirclePeriodicGraph (compactPhaseTrial n α η) := by
  have H:Measurable (measuredGraphHeight (compactPhaseTrial n α η)):=by
    unfold measuredGraphHeight compactPhaseTrial
    exact (E.continuous.measurable.comp measurable_fst).mul (by fun_prop)
  have R:measuredGraphR (compactPhaseTrial n α η)=phaseModeR n α η:=by
    funext x;exact compact_phase_radial E n α x.1 x.2
  have W:measuredGraphA (compactPhaseTrial n α η)=phaseModeA n α η:=by
    funext x;exact compact_phase_angular η n α x.1 x.2
  have R0:AEMeasurable (phaseModeR n α η) diskMeasure:=by
    unfold phaseModeR
    exact (((E.deriv' (n:=1)).continuous.measurable.comp measurable_fst).mul (by fun_prop)).aemeasurable
  have W0:AEMeasurable (phaseModeA n α η) diskMeasure:=by
    unfold phaseModeA
    exact (((E.continuous.measurable.comp measurable_fst).const_mul _).mul (by fun_prop)).aemeasurable
  exact ⟨⟨compact_phase_jets E n α,H,R.symm ▸ R0,W.symm ▸ W0,
    compact_phase_quad_integrable E A B K n α,compact_phase_trial_uv E A K n α⟩,compact_phase_periodic η n α⟩

#print axioms compact_phase_trial_physical
end AdS4CFT3.DiskQES.Angular
