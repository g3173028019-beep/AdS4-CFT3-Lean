import AdS4CFT3.ThermalHairHorizonMaxwell

/-!
# Physical reciprocity from the field equations, without a first-law hypothesis

A two-ended response record stores the actual radial perturbation and
its *independently measured* horizon and UV traces. Neither a conserved
charge, a Hessian symmetry, nor a Maxwell relation is a field of it.
Solving the exterior variational equations and taking their limits
returns (δβ∧δα)=(δT∧δS). This yields a mixed susceptibility relation,
including its precise rank condition and fixed-Robin degeneracy.

Here δβ and δα denote the finite response and logarithmic source of the
actual perturbed scalar. For identification with derivatives of a family
of UV coefficients those derivatives must exist and agree with these
traces; the theorem does not silently exchange those limits.
-/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter
open scoped Topology
noncomputable section

/-- The common background of the two response experiments. Unit lapse
at infinity fixes the normalization of Hawking temperature. -/
structure QBFResponseSystem (R μ γ χ φ0 p : ℝ) (V : ℝ → ℝ)
    (D M φ pot v1 v2 : ℝ → ℝ) : Prop where
  scale : 0<μ
  coupling : γ≠0
  forceAt : HasDerivAt V (deriv V φ0) φ0
  horizon : QBFHorizonExterior R γ (Real.exp (-χ)) p (V φ0) (deriv V φ0) D M φ pot v1
  background : QBFJacobiBackground R γ D (fun r => qBlack r (M r)) φ v1
  timeUnit : Tendsto D atTop (𝓝 1)
  asymptotic : Tendsto (fun r => qBlack r (M r)/r^2) atTop (𝓝 1)
  scalarTrace : ∃ a : QBFTrace, QBFScalarTraceAt μ φ a

/-- One linearized solution spanning the exterior and a moving-horizon
deformation representing its material endpoint derivatives. The latter
are one-sided transport inputs rather than an assumption about varying
the Hamiltonian at a fixed cutoff. -/
structure QBFResponseExperiment (R μ γ χ φ0 p : ℝ) (V : ℝ → ℝ)
    (D M φ v1 v2 : ℝ → ℝ) where
  mass : ℝ → ℝ
  lapse : ℝ → ℝ
  field : ℝ → ℝ
  uv : QBFTrace
  ir : QBFHorizonTangent
  material : QBFHorizonDeformation γ R χ φ0 p V ir
  tangent : QBFJacobiTangent R γ D (fun r => qBlack r (M r)) φ v1 v2 mass lapse field
  fieldUV : QBFScalarTraceAt μ field uv
  lapseUV : Tendsto lapse atTop (𝓝 0)
  horizon : QBFHorizonTangentRead R lapse field ir
  massIR : Tendsto mass (𝓝[>]R) (𝓝 material.dm)

variable {R μ γ χ φ0 p : ℝ} {V D M φ pot v1 v2 : ℝ → ℝ}

def QBFResponseExperiment.temperatureVariation (H : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2) : ℝ :=
  deriv H.material.temp H.material.base

def QBFResponseExperiment.entropyVariation (H : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2) : ℝ :=
  deriv H.material.entropy H.material.base

/-- No integration constant is left unfixed in the physical charge.
Read it at the horizon, after proving constancy throughout the bulk. -/
lemma QBFResponseExperiment.first_charge
    (BG : QBFResponseSystem R μ γ χ φ0 p V D M φ pot v1 v2)
    (H : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2) :
    ∀ r, R<r → qBFJacobiCurrent γ D (fun x => qBlack x (M x)) φ H.mass H.field r =
      Real.exp (-χ)*H.material.dm := by
  obtain ⟨J,P⟩ := qBFJacobiCurrent_constant BG.background H.tangent
  have E := BG.horizon.current_read H.massIR H.horizon.field P
  simpa [E] using P

/-- End-to-end result for two independent physical perturbations. The
hypotheses are the bulk equations, endpoint field data and geometric
horizon jets, **not** a first law or symmetry of an energy Hessian. -/
theorem bf_physical_static_reciprocity
    (BG : QBFResponseSystem R μ γ χ φ0 p V D M φ pot v1 v2)
    (H K : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2) :
    H.uv.pair K.uv = H.temperatureVariation*K.entropyVariation -
      K.temperatureVariation*H.entropyVariation := by
  obtain ⟨a,A⟩ := BG.scalarTrace
  have C := bf_static_hair_two_boundary_ward BG.background H.tangent K.tangent
    (H.first_charge BG) (K.first_charge BG) BG.scale BG.timeUnit BG.asymptotic A
    H.fieldUV K.fieldUV H.lapseUV K.lapseUV BG.horizon.lapse BG.horizon.black_zero
    BG.horizon.scalarSlope H.horizon K.horizon
  exact bf_two_variation_maxwell BG.horizon H.material K.material BG.coupling BG.forceAt C

/-- Jacobian of the coordinate pair (physical source, temperature).
At a zero of this expression it is not permissible to infer a
single-valued response in those coordinates by taking a ratio. -/
def qBFThermalJacobian (H K : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2) : ℝ :=
  H.uv.source*K.temperatureVariation-K.uv.source*H.temperatureVariation

/-- Boundary response varied at fixed source equals entropy varied at
fixed temperature, for arbitrary independent coordinates on the two
dimensional solution space spanned by the experiments. Both derivative
readouts come from Cramer's rule, not coordinate-specific normalizations. -/
theorem bf_mixed_susceptibilities_agree
    (BG : QBFResponseSystem R μ γ χ φ0 p V D M φ pot v1 v2)
    (H K : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2)
    (J : qBFThermalJacobian H K≠0) :
    (H.uv.source*K.uv.response-K.uv.source*H.uv.response)/qBFThermalJacobian H K =
      (H.entropyVariation*K.temperatureVariation-K.entropyVariation*H.temperatureVariation)/
        qBFThermalJacobian H K := by
  have C := bf_physical_static_reciprocity BG H K
  unfold QBFTrace.pair at C
  apply (div_left_inj' J).mpr
  linear_combination -C

/-- In natural unit-normalized coordinates the Jacobian disappears. The
UV response of the isosource temperature variation returns the area
response of the isothermal source variation. -/
theorem bf_fixed_temperature_source_maxwell
    (BG : QBFResponseSystem R μ γ χ φ0 p V D M φ pot v1 v2)
    (H K : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2)
    (HA : H.uv.source=1) (HT : H.temperatureVariation=0)
    (KA : K.uv.source=0) (KT : K.temperatureVariation=1) :
    K.uv.response=H.entropyVariation := by
  have C := bf_physical_static_reciprocity BG H K
  simpa only [QBFTrace.pair,HA,HT,KA,KT,mul_zero,mul_one,zero_mul,one_mul,
    zero_sub,neg_inj] using C

/-- Fixed mixed coupling forces the temperature and horizon area jets
to be collinear even when both independent static variations carry a
nonzero mass charge. -/
theorem bf_fixed_robin_thermal_rank_one
    (BG : QBFResponseSystem R μ γ χ φ0 p V D M φ pot v1 v2) (κ : ℝ)
    (H K : QBFResponseExperiment R μ γ χ φ0 p V D M φ v1 v2)
    (A : H.uv.response=κ*H.uv.source) (B : K.uv.response=κ*K.uv.source) :
    H.temperatureVariation*K.material.dR-K.temperatureVariation*H.material.dR=0 := by
  have C := bf_physical_static_reciprocity BG H K
  have Z : H.uv.pair K.uv=0 := by unfold QBFTrace.pair; rw [A,B]; ring
  rw [Z] at C
  unfold QBFResponseExperiment.entropyVariation at C
  rw [H.material.entropy_jet.deriv,K.material.entropy_jet.deriv] at C
  have P := BG.horizon.radius.ne'
  field_simp [BG.coupling] at C
  have G : (2*Real.pi*R)*(H.temperatureVariation*K.material.dR-K.temperatureVariation*H.material.dR)=0 := by
    linear_combination -C
  exact (mul_eq_zero.mp G).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) P)

#print axioms bf_physical_static_reciprocity
#print axioms bf_mixed_susceptibilities_agree
#print axioms bf_fixed_robin_thermal_rank_one
end
end AdS4CFT3.Scalar.Thermal
