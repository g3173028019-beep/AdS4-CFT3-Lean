import AdS4CFT3.M2DunklFiniteWardTransport
import AdS4CFT3.M2DunklFinitePhysicalCubicHierarchy
/-! # Formal source-dependent protected currents and their true origin
T_n(t)=Σ(x_i+tD_i)^n is a polynomial in a central source with
noncommuting operator coefficients. Its normalized second derivative is
the sheared two-momentum insertion; at zero this is exactly the actual
Weyl average established on the finite-rank quantum state space. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset
variable {N:ℕ}{A:Type*}[Ring A][Algebra ℂ A]

theorem transported_derivative {g:A}{f:Polynomial A}(h:transported g f):
    transported g (Polynomial.derivative f):=by
  unfold transported at *
  rw [h];simp only [bracket,map_sub,Polynomial.derivative_mul,Polynomial.derivative_C,
    zero_mul,mul_zero,zero_add,add_zero]
  simp only [h,bracket]

theorem true_pencil_transport (c:ℂ)(n:ℕ):
    transported (shearGenerator N c) (formalMeasuredMoment N c n):=by
  apply transport_sum;intro i _
  exact transport_pow (shear_pencil_law (shear_generator_rows c i).1 (shear_generator_rows c i).2) n

theorem unshifted_pencil (c:ℂ)(n:ℕ):
    (formalMeasuredMoment N c n).coeff 0=tracePosition N n:=by
  rw [formalMeasuredMoment,Polynomial.finsetSum_coeff,position_trace_is_operator_sum]
  exact Finset.sum_congr rfl fun i _=>zeroth_pencil (coordinate i) (D c i) n

theorem doubled_derivative_at_zero (f:Polynomial A):
    (Polynomial.derivative (Polynomial.derivative f)).coeff 0=(2:ℂ) • f.coeff 2:=by
  simp only [Polynomial.coeff_derivative,Nat.zero_add,Nat.cast_zero,Nat.cast_one,zero_add,mul_one]
  rw [←two_scales];noncomm_ring

def doubleShear (N:ℕ)(c:ℂ)(m:ℕ):Polynomial (Endo N):=
  ((Fintype.card (Places m):ℂ)⁻¹*(1/2:ℂ)) •
    Polynomial.derivative (Polynomial.derivative (formalMeasuredMoment N c (m+2)))

theorem true_sheared_two (c:ℂ)(m:ℕ)(P:Wave N):
    (doubleShear N c m).coeff 0 P=trueTwoMomentum c m P:=by
  rw [doubleShear,Polynomial.coeff_smul,doubled_derivative_at_zero,
    LinearMap.smul_apply,LinearMap.smul_apply,smul_smul,physical_mixed_coefficient]
  congr 1;ring

theorem double_shear_law (c:ℂ)(m:ℕ):transported (shearGenerator N c) (doubleShear N c m):=
  transport_smul _ (transported_derivative (transported_derivative (true_pencil_transport c (m+2))))

def tracePairShear (N:ℕ)(c:ℂ)(m:ℕ):Polynomial (Endo N):=
  ∑s∈range (m+1),(((s:ℂ)+1)*(((m-s:ℕ):ℂ)+1)) •
    (formalMeasuredMoment N c s*formalMeasuredMoment N c (m-s))

theorem pair_shear_law (c:ℂ)(m:ℕ):transported (shearGenerator N c) (tracePairShear N c m):=by
  apply transport_sum;intro s _
  exact transport_smul _ (transport_mul (true_pencil_transport c s) (true_pencil_transport c (m-s)))

theorem pair_shear_at_origin (c:ℂ)(m:ℕ)(P:Wave N):
    (tracePairShear N c m).coeff 0 P=finalDouble N m*P:=by
  rw [tracePairShear,Polynomial.finsetSum_coeff,LinearMap.sum_apply,finalDouble,Finset.sum_mul]
  apply Finset.sum_congr rfl;intro s _
  rw [Polynomial.coeff_smul,Polynomial.mul_coeff_zero,unshifted_pencil,unshifted_pencil,
    LinearMap.smul_apply,Module.End.mul_apply]
  change _ • (powerSum N s*(powerSum N (m-s)*P))=(_ • pairTrace N m s)*P
  rw [smul_mul_assoc,pairTrace,mul_assoc]

theorem cubic_momentum_transport (c:ℂ):
    transported (shearGenerator N c) (Polynomial.C (traceMomentum N c 3)):=by
  rw [traceMomentum,map_sum];apply transport_sum;intro i _
  rw [map_pow];exact transport_pow (transported_constant (shear_generator_rows c i).2) 3

#print axioms true_sheared_two
#print axioms pair_shear_law
end AdS4CFT3.M2DunklFinite
