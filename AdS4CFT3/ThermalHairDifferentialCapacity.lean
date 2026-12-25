import AdS4CFT3.ThermalHairHelmholtzDerivative
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Heat-capacity jump as a limit of actual derivatives

The C42 area and replica formulas gave second-difference quotients at
criticality. Such data alone do not establish convergence of the local
heat capacity on the ordered side. Here the signed squared-amplitude
inverse is proved C¹ and the singular square root is removed *before*
differentiating the entropy. For positive cooling, the resulting
derivative is that of the physical hairy-minus-bald horizon entropy.
The unphysical negative squared-amplitude continuation is used only to
construct the germ and is not labelled a bulk solution.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- Regular signed continuation in squared amplitude. -/
def qMatchedEntropySq (g γ s : ℝ) : ℝ :=
  Real.pi*((qFixedR g γ s)^2-(qMatchedVacuumR g γ s)^2)/γ

def qEntropyCoolingExt {g γ : ℝ} (G : 0≤g) (Y : 0<γ) (d : ℝ) : ℝ :=
  qMatchedEntropySq g γ (qThermCondS G Y d)

/-- The actual entropy difference of the two physical saddles. -/
def qPhysicalEntropyCooling {g γ : ℝ} (G : 0≤g) (Y : 0<γ) (d : ℝ) : ℝ :=
  qFixedSaddleEntropyGap g γ (qThermAmplitude G Y d)

/-- d=2−4πT is the normalized physical cooling; −(2−d)∂d S=T∂T S. -/
def qPhysicalCapacityGap {g γ : ℝ} (G : 0≤g) (Y : 0<γ) (d : ℝ) : ℝ :=
  -(2-d)*deriv (qPhysicalEntropyCooling G Y) d

lemma qThermalCondS_C1 {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ContDiffAt ℝ 1 (qThermCondS G Y) 0 := by
  have C : ContDiffAt ℝ 1 (qTauDetune g γ) 0 := contDiffAt_const.sub (qMatchedTau_C1 g γ)
  have B := (qTauDetune_jet g γ).hasStrictFDerivAt_equiv (qThermalSteep_positive G Y).ne'
  have I := C.to_localInverse B.hasFDerivAt one_ne_zero
  rw [qTauDetune_zero] at I
  exact I

lemma qMatchedEntropySq_C1 (g γ : ℝ) : ContDiffAt ℝ 1 (qMatchedEntropySq g γ) 0 :=
  (contDiffAt_const.mul (((qFixedR_C1 g γ).pow 2).sub ((qMatchedVacuumR_C1 g γ).pow 2))).div_const _

lemma qMatchedEntropySq_jet {γ : ℝ} (Y : γ≠0) (g : ℝ) :
    HasDerivAt (qMatchedEntropySq g γ) (-(Real.pi*qShapeFactor)/2) 0 := by
  have R := (qFixedR_strict g γ).hasDerivAt
  have B := qMatchedVacuumR_jet g γ
  apply ((((R.fun_pow 2).fun_sub (B.fun_pow 2)).const_mul Real.pi).div_const γ).congr_deriv
  simp only [qFixedR_zero,qMatchedVacuumR_zero,Nat.cast_ofNat,one_pow,mul_one]
  have K := qThermal_steep_identity g γ
  rw [shape_temperature_reciprocity] at K
  unfold qShapeFactor
  rw [←K]
  field_simp [Y] <;> ring

lemma qEntropyCoolingExt_C1 {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ContDiffAt ℝ 1 (qEntropyCoolingExt G Y) 0 := by
  have C := qMatchedEntropySq_C1 g γ
  rw [←qThermCond_zero G Y] at C
  exact C.comp 0 (qThermalCondS_C1 G Y)

lemma qEntropyCoolingExt_jet {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    HasDerivAt (qEntropyCoolingExt G Y) (-(Real.pi*qShapeFactor)/(2*qThermalSteep g γ)) 0 := by
  apply ((qMatchedEntropySq_jet Y.ne' g).comp_of_eq 0
    (qThermCond_jet G Y).hasDerivAt (qThermCond_zero G Y).symm).congr_deriv
  ring

/-- The squared-amplitude continuation agrees with the real solution
at each sufficiently small positive cooling, including its derivatives
on an entire neighborhood about that positive cooling. -/
lemma qEntropyCooling_actual_germ {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, qPhysicalEntropyCooling G Y =ᶠ[𝓝 d] qEntropyCoolingExt G Y := by
  apply (eventually_nhdsWithin_eventually_nhds_iff_of_isOpen isOpen_Ioi).mpr
  filter_upwards [qThermAmplitude_square G Y] with d E
  unfold qPhysicalEntropyCooling qFixedSaddleEntropyGap qHairEntropy qTR qEntropyCoolingExt qMatchedEntropySq
  rw [E]; ring

private lemma qContinuousAtDeriv_of_C1 {f : ℝ → ℝ} {x : ℝ} (C : ContDiffAt ℝ 1 f x) :
    ContinuousAt (deriv f) x :=
  (C.continuousAt_fderiv one_ne_zero).clm_apply (g:=fun _ => 1) continuousAt_const

/-- The limit of the actual local entropy derivative exists on the
ordered side. No derivative is taken through a little-o remainder. -/
theorem actual_ordered_entropy_derivative_limit {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (deriv (qPhysicalEntropyCooling G Y)) (𝓝[>]0)
      (𝓝 (-(Real.pi*qShapeFactor)/(2*qThermalSteep g γ))) := by
  have D := (qContinuousAtDeriv_of_C1 (qEntropyCoolingExt_C1 G Y)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  rw [(qEntropyCoolingExt_jet G Y).deriv] at D
  exact D.congr' ((qEntropyCooling_actual_germ G Y).mono fun _ E => E.deriv_eq.symm)

/-- The actual nonzero-temperature-derivative heat capacity of the
hairy saddle minus that of the same-temperature bald saddle:
lim_{T↗Tc} ΔC = π(1+4 shapeOverlap)/thermalSteep, strictly positive. -/
theorem actual_heat_capacity_jump {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    Tendsto (qPhysicalCapacityGap G Y) (𝓝[>]0) (𝓝 (Real.pi*qShapeFactor/qThermalSteep g γ)) ∧
      0<Real.pi*qShapeFactor/qThermalSteep g γ := by
  have D : Tendsto id (𝓝[>](0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have K := (D.const_sub 2).neg.mul (actual_ordered_entropy_derivative_limit G Y)
  have E : -(2-(0:ℝ))*(-(Real.pi*qShapeFactor)/(2*qThermalSteep g γ))=Real.pi*qShapeFactor/qThermalSteep g γ := by ring
  rw [E] at K
  exact ⟨K,div_pos (mul_pos Real.pi_pos qShapeFactor_positive) (qThermalSteep_positive G Y)⟩

/-- On the physical side the sign applies to the heat capacity at
actual *nonzero* cooling, not just to a finite-difference estimate at
the transition. -/
theorem actual_heat_capacity_positive_near {g γ : ℝ} (G : 0≤g) (Y : 0<γ) :
    ∀ᶠ d : ℝ in 𝓝[>]0, 0<qPhysicalCapacityGap G Y d :=
  (actual_heat_capacity_jump G Y).1.eventually (Ioi_mem_nhds (actual_heat_capacity_jump G Y).2)

#print axioms actual_ordered_entropy_derivative_limit
#print axioms actual_heat_capacity_jump
#print axioms actual_heat_capacity_positive_near
end
end AdS4CFT3.Scalar.Thermal
