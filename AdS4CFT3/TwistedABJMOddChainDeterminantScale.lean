import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/-! # Finite rank singular determinant scaling via the edge Gram matrix
A collision edge contributes one rank-one update to the original
logarithmic Bethe Jacobian. With r exceptional edges, write the
Jacobian as A + U (t⁻¹ D) V, where A contains the unscaled
Chern-Simons and all non-colliding scattering terms. The determinant
lemma removes precisely r powers of t, not the entire matrix rank.
The zero slice depends on the *signed* edge Gram V A⁻¹ U.
No approximation or assumption of positive scattering is used. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.Star.OddChain
open Matrix Finset
variable {I E:Type*}[Fintype I][Fintype E]

theorem finite_edge_pole_exact (A:Matrix I I ℂ)(U:Matrix I E ℂ)(V:Matrix E I ℂ)
    (D:Matrix E E ℂ)(hA:IsUnit A.det)(t:ℂ)(T:t≠0):
    t^Fintype.card E*(A+U*(t⁻¹ • D*V)).det=
      A.det*(t • (1:Matrix E E ℂ)+D*V*A⁻¹*U).det:=by
  have X: (A+U*(t⁻¹ • D*V)).det =
      A.det*(1+(t⁻¹ • D*V)*A⁻¹*U).det:=
    Matrix.det_add_mul _ _ hA
  rw [X]
  have E:(t • (1:Matrix E E ℂ)+D*V*A⁻¹*U)=
      t • (1+(t⁻¹ • D*V)*A⁻¹*U):=by
    simp only [smul_add,Matrix.smul_mul,smul_smul,mul_inv_cancel₀ T,one_smul]
  rw [E,Matrix.det_smul]
  ring

theorem diagonal_zero_slice (k:ℂ)(K:k≠0)(U:Matrix I E ℂ)(V:Matrix E I ℂ)
    (d:E→ℂ):
    (k • (1:Matrix I I ℂ)).det*((0:ℂ) • (1:Matrix E E ℂ)+
        Matrix.diagonal d*V*(k⁻¹ • (1:Matrix I I ℂ))*U).det=
      k^Fintype.card I*(k⁻¹)^Fintype.card E*(∏e:E,d e)*(V*U).det:=by
  simp only [Matrix.det_smul,Matrix.det_one,mul_one,zero_smul,zero_add,
    Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.det_mul,
    Matrix.det_diagonal]
  rw [Matrix.mul_assoc,Matrix.det_mul,Matrix.det_diagonal]
  ring

theorem two_component_left_excess_coefficient (m:ℕ)
    (Icard:Fintype.card I=2*m+2)(Ecard:Fintype.card E=2*m)
    (k:ℂ)(K:k≠0)(U:Matrix I E ℂ)(V:Matrix E I ℂ)(d:E→ℂ):
    (k • (1:Matrix I I ℂ)).det*((0:ℂ) • (1:Matrix E E ℂ)+
        Matrix.diagonal d*V*(k⁻¹ • (1:Matrix I I ℂ))*U).det=
      k^2*(∏e:E,d e)*(V*U).det:=by
  rw [diagonal_zero_slice k K,Icard,Ecard,pow_add]
  have H:k^(2*m)*(k⁻¹)^(2*m)=1:=by
    rw [←mul_pow,mul_inv_cancel₀ K,one_pow]
  calc
    _=k^2*(k^(2*m)*(k⁻¹)^(2*m))*(∏e:E,d e)*(V*U).det:=by ring
    _=_:=by rw [H,mul_one]

#print axioms finite_edge_pole_exact
#print axioms two_component_left_excess_coefficient
end AdS4CFT3.Twisted.CyclicSector.Star.OddChain

