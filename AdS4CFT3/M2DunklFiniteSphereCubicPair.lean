import AdS4CFT3.M2DunklFiniteCurrentRaising
import AdS4CFT3.M2DunklFiniteRectangularProduct
import AdS4CFT3.M2DunklFinitePhysicalFIPeriod
/-! # Absolute ordered sphere pairing of the uncentered spin-3/2 moment
CFT input: the normalized protected sphere functional is a twisted
trace (Gaiotto–Abajian (2.20)) on the protected operator image.
No integral evaluation, positivity or implicit polynomial-vacuum
interpretation is built into this input. The spin-two one-point
vanishes by the actual quadratic raising Ward. The remaining
nonlinear contact fixes both orders of the uncentered cubic pair. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
variable {N:ℕ}{c:ℂ}

structure SphereReadout (N:ℕ)(c:ℂ) where
  value : currentAlgebra N c→ₗ[ℂ]ℂ
  normalized : value 1=1
  cycle (a b:ℕ)(B:currentAlgebra N c) :
    value (currentJ N c a b*B)=(-1:ℂ)^(a+b)*value (B*currentJ N c a b)

theorem even_raising_trace (τ:SphereReadout N c)(A:currentAlgebra N c):
    τ.value (bracket (currentJ N c 2 0) A)=0:=by
  rw [bracket,map_sub,τ.cycle];norm_num

/-- This includes the spin-two middle component t₂₂. -/
theorem mixed_one_point_vanishes (τ:SphereReadout N c)(a b:ℕ):
    τ.value (currentJ N c (a+1) b)=0:=by
  have h:=even_raising_trace τ (currentJ N c a (b+1))
  rw [current_raising,map_smul,smul_eq_mul] at h
  apply (mul_eq_zero.mp h).resolve_left
  exact mul_ne_zero (by norm_num) (by exact_mod_cast Nat.succ_ne_zero b)

theorem zero_rectangle (N:ℕ)(c:ℂ):
    paperRectangle N c 0 0=(N:Endo N)*(N:Endo N):=by
  simp [paperRectangle,rectangleCell,rectangleWeight,rank_is_central]

theorem measured_cubic_action (c:ℂ)(P:Wave N)(s:P.IsSymmetric):
    bracket (mixedTrace N c 3 0) (mixedTrace N c 0 3) P=
      (9:ℂ) • mixedTrace N c 2 2 P+trueCubicAnomaly N c • P:=by
  have h:=physical_cubic_equation_2_12 c 0 0 P s
  rw [zero_rectangle,rank_is_central,Module.End.mul_apply,Module.End.natCast_apply,
    Module.End.natCast_apply] at h
  simp only [←Nat.cast_smul_eq_nsmul ℂ,smul_smul] at h
  norm_num at h
  rw [h]
  unfold trueCubicAnomaly anomalyBase sigmaTwo sigmaThree
  module

set_option maxHeartbeats 550000 in
theorem measured_cubic_current (c:ℂ):
    bracket (currentJ N c 3 0) (currentJ N c 0 3)=
      (9:ℂ) • currentJ N c 2 2+trueCubicAnomaly N c • 1:=by
  apply current_ext;intro P
  change bracket (mixedTrace N c 3 0) (mixedTrace N c 0 3) P=
    (9:ℂ) • mixedTrace N c 2 2 P+trueCubicAnomaly N c • (P:Wave N)
  exact measured_cubic_action (N:=N) c P.val P.property

/-- Opposite orders differ by a sign, not complex conjugation by assumption.
This is the full Tr X³, distinct from the primitive traceless insertion. -/
theorem exact_ordered_cubic_pair (τ:SphereReadout N c):
    τ.value (currentJ N c 3 0*currentJ N c 0 3)=trueCubicAnomaly N c/2 ∧
    τ.value (currentJ N c 0 3*currentJ N c 3 0)= -(trueCubicAnomaly N c/2):=by
  have h:=congrArg τ.value (measured_cubic_current (N:=N) c)
  rw [bracket,map_sub,map_add,map_smul,map_smul,mixed_one_point_vanishes τ 1 2,τ.normalized] at h
  have t:=τ.cycle 3 0 (currentJ N c 0 3)
  norm_num at t
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add] at h
  constructor
  · linear_combination (h+t)/2
  · linear_combination (t-h)/2

theorem measured_cubic_sphere_FI (ζ:ℝ)(τ:SphereReadout N (fiPeriod ζ)):
    τ.value (currentJ N (fiPeriod ζ) 3 0*currentJ N (fiPeriod ζ) 0 3)=
      (3/4:ℂ)*(N:ℂ)+(3/16:ℂ)*(N:ℂ)*((N:ℂ)-1)*(1+4*(ζ:ℂ)^2):=by
  rw [(exact_ordered_cubic_pair τ).1,physical_FI_scalar];ring

theorem measured_cubic_sphere_zero (τ:SphereReadout N (-(1/2:ℂ))):
    τ.value (currentJ N (-(1/2:ℂ)) 3 0*currentJ N (-(1/2:ℂ)) 0 3)=
      (3/16:ℂ)*(N:ℂ)*((N:ℂ)+3):=by
  rw [(exact_ordered_cubic_pair τ).1,undeformed_cubic_scalar];ring

#print axioms exact_ordered_cubic_pair
#print axioms measured_cubic_sphere_FI
end AdS4CFT3.M2DunklFinite
