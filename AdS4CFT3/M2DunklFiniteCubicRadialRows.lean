import AdS4CFT3.M2DunklFiniteHeisenberg
/-! # The first nonlinear protected current: exact low-degree radial rows
For the cubic Ward relation one must distinguish the operator state
1 in the polynomial model from the physical sphere trace. Here the
two nonzero Weyl-ordered quartic rows on 1 are independently evaluated
using ordinary polynomials, with N−1 rather than N exchanged colors. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}
def linearSlope (N:ℕ)(c:ℂ):ℂ:=1-c*((N:ℂ)-1)
def quadraticSlope (N:ℕ)(c:ℂ):ℂ:=2-c*((N:ℂ)-2)
def doubleSlope (N:ℕ)(c:ℂ):ℂ:=quadraticSlope N c*linearSlope N c-c

theorem one_color_deleted (i:Fin N)(f:Fin N→Wave N):
    (∑j:Fin N,if i=j then 0 else f j)=(∑j:Fin N,f j)-f i:=by
  have one(j:Fin N):(if i=j then 0 else f j)=f j-(if j=i then f i else 0):=by
    by_cases e:i=j
    · subst j;simp
    · simp [e,Ne.symm e]
  simp only [one,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem true_linear_slope (c:ℂ)(i:Fin N):D c i (X i)=C (linearSlope N c):=by
  have jump(j:Fin N):delta i j (X i)=if i=j then 0 else 1:=by
    simpa [dividedPowers] using remove_power_pole i j 1
  rw [action_at,pderiv_X_self]
  simp only [jump,one_color_deleted,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_one,linearSlope,map_sub,map_one,map_mul,C_eq_natCast]

theorem true_quadratic_slope (c:ℂ)(i:Fin N):
    D c i ((X i)^2)=C (quadraticSlope N c)*X i-C c*powerSum N 1:=by
  have jump(j:Fin N):delta i j ((X i)^2)=if i=j then 0 else X i+X j:=by
    simpa [dividedPowers] using remove_power_pole i j 2
  rw [action_at,pderiv_pow,pderiv_X_self,mul_one]
  simp only [jump,one_color_deleted,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,powerSum,pow_one,Nat.reduceSub,quadraticSlope,
    map_sub,map_mul,map_ofNat,C_eq_natCast]
  ring

theorem single_center_slope (c:ℂ)(i:Fin N):D c i (powerSum N 1)=1:=by
  rw [acts_on_invariants _ _ _ (powers_are_invariant _)]
  simpa using power_gradient 0 i

theorem polynomial_scalar_moves (c z:ℂ)(i:Fin N)(P:Wave N):
    D c i (C z*P)=C z*D c i P:=by
  rw [←scalar_as_constant,map_smul,scalar_as_constant]

theorem twice_quadratic_slope (c:ℂ)(i:Fin N):D c i (D c i ((X i)^2))=C (doubleSlope N c):=by
  rw [true_quadratic_slope,map_sub,polynomial_scalar_moves,polynomial_scalar_moves,
    true_linear_slope,single_center_slope,mul_one,doubleSlope,map_sub,map_mul]

theorem cubic_invariant_differentiated (c:ℂ)(i:Fin N):D c i (powerSum N 3)=C 3*(X i)^2:=by
  rw [acts_on_invariants _ _ _ (powers_are_invariant _)]
  exact power_gradient 2 i

theorem actual_third_radial_row (c:ℂ)(i:Fin N):
    D c i (D c i (D c i (powerSum N 3)))=C (3*doubleSlope N c):=by
  rw [cubic_invariant_differentiated,polynomial_scalar_moves,polynomial_scalar_moves,
    twice_quadratic_slope,map_mul]

theorem quadratic_insertion_chain (c:ℂ)(i:Fin N):
    D c i (X i*(D c i (X i)))=C (linearSlope N c)^2:=by
  rw [true_linear_slope,mul_comm (X i),polynomial_scalar_moves,true_linear_slope,pow_two]

/-- The leftover nonlinear anomaly depends only on the product of
the two shifted Cherednik periods. -/
theorem nonlinear_discriminant (c:ℂ):
    doubleSlope N c-(linearSlope N c)^2=1-c*(1+c)*((N:ℂ)-1):=by
  unfold doubleSlope quadraticSlope linearSlope;ring

#print axioms actual_third_radial_row
#print axioms nonlinear_discriminant
end AdS4CFT3.M2DunklFinite
