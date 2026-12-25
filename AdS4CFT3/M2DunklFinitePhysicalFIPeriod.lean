import AdS4CFT3.M2DunklFinitePhysicalCubicHierarchy
/-! # Physical FI convention and the finite-rank M2 Cherednik period
External localization input: Gaiotto–Abajian, arXiv:2004.13810,
(2.31), ζ=i(1/2+ε₂/ε₁) in the Higgs presentation. In ℏ=ε₁=1
units, a real FI parameter therefore selects ε₂=−1/2−iζ. The
actual cubic operator determines c up to the reflection −1−c.
At zero physical FI both branches collapse, including at N>2,
without extrapolating a rank-two oscillator eigenvalue. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {N:ℕ}
def fiPeriod (ζ:ℝ):ℂ:= -(1/2:ℂ)-(ζ:ℂ)*Complex.I

theorem localization_FI_period (ζ:ℝ)(e:ℂ):
    (ζ:ℂ)=Complex.I*(1/2+e) ↔ e=fiPeriod ζ:=by
  constructor
  · intro h;unfold fiPeriod;rw [h];ring_nf;simp [Complex.I_sq]
  · rintro rfl;unfold fiPeriod;ring_nf;simp [Complex.I_sq]

theorem FI_reflection (ζ:ℝ): -1-fiPeriod ζ=fiPeriod (-ζ):=by unfold fiPeriod;push_cast;ring

theorem physical_FI_branches (n:2≤N)(c:ℂ)(ζ:ℝ):
    trueCubicAnomaly N c=paperCubic N (fiPeriod ζ) ↔ c=fiPeriod ζ ∨ c=fiPeriod (-ζ):=by
  rw [nonlinear_period_branches n c,←FI_reflection]
  constructor
  · rintro (h|h)
    · exact Or.inl h.symm
    · right;linear_combination h
  · rintro (h|h)
    · exact Or.inl h.symm
    · right;linear_combination h

/-- Rank ≥2 is necessary for identifying a period from a physical
comparison. In rank one c is genuinely invisible. -/
theorem unique_undeformed_period (n:2≤N)(c:ℂ):
    trueCubicAnomaly N c=paperCubic N (fiPeriod 0) ↔ c= -(1/2:ℂ):=by
  rw [physical_FI_branches n];simp [fiPeriod]

theorem measured_FI_sigmas (ζ:ℝ):
    sigmaTwo (fiPeriod ζ)=3/4-(ζ:ℂ)^2 ∧ sigmaThree (fiPeriod ζ)=1/4+(ζ:ℂ)^2:=by
  constructor <;>simp only [sigmaTwo,sigmaThree,fiPeriod] <;>ring_nf <;>simp [Complex.I_sq] <;>ring

theorem physical_FI_scalar (ζ:ℝ)(n:ℕ):
    trueCubicAnomaly n (fiPeriod ζ)=
      (3/2:ℂ)*(n:ℂ)+(3/8:ℂ)*(n:ℂ)*((n:ℂ)-1)*(1+4*(ζ:ℂ)^2):=by
  have h: -fiPeriod ζ*(1+fiPeriod ζ)=1/4+(ζ:ℂ)^2:=(measured_FI_sigmas ζ).2
  unfold trueCubicAnomaly anomalyBase
  linear_combination ((3/2:ℂ)*(n:ℂ)*((n:ℂ)-1))*h

theorem undeformed_cubic_scalar (n:ℕ):
    trueCubicAnomaly n (-(1/2:ℂ))=(3/8:ℂ)*(n:ℂ)*((n:ℂ)+3):=by
  have e:=physical_FI_scalar 0 n
  simp only [fiPeriod,Complex.ofReal_zero,zero_mul,sub_zero,zero_pow (by decide : 2≠0),
    mul_zero,add_zero,mul_one] at e
  rw [e];ring

theorem physical_FI_generating_row (ζ:ℝ)(m:ℕ)(P:Wave N)(s:P.IsSymmetric):
    bracket (traceMomentum N (fiPeriod ζ) 3) (tracePosition N (m+3)) P=
      (3*((m:ℂ)+3)) • trueTwoMomentum (fiPeriod ζ) (m+2) P+
      (((3/4-(ζ:ℂ)^2)*(((m:ℂ)+3)*(m+2)*(m+1))/4) • powerSum N m+
        ((3/2:ℂ)*(1/4+(ζ:ℂ)^2)) • finalDouble N m)*P:=by
  rw [actual_full_nonlinear_cubic_ward _ m P s,physicalNonlinear,(measured_FI_sigmas ζ).1,
    (measured_FI_sigmas ζ).2]

#print axioms unique_undeformed_period
#print axioms physical_FI_generating_row
end AdS4CFT3.M2DunklFinite
