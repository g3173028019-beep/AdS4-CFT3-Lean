import AdS4CFT3.TwistedABJMStarImplicitSystem
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! # Open nonresonance domain for the finite-root V collision
For every positive Chern-Simons level the collision seed exists away
from explicit algebraic divisors of the three complex holonomies.
The roots y₀,z₀ are not independent arbitrary data: they are kth
roots of τ(ab)^k and τ⁻¹ respectively. All spectator and blow-up
regularity conditions follow from these equations and the listed
holonomy nonresonance assumptions. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.Star
open Finset Complex
variable {k:ℕ}{a b τ:ℂ}

theorem normal_seed_nonzero {y:ℂ}(na:a≠0)(nb:b≠0)(ny:y≠0)
    (Y:y^k=τ*(a*b)^k)(A:τ*b^k≠1)(B:τ*a^k≠1):
    (a/y)^k-1≠0 ∧ 1-(b/y)^k≠0:=by
  constructor
  · intro E;apply A
    have e: a^k=y^k:=(div_eq_one_iff_eq (pow_ne_zero _ ny)).mp (by rw [←div_pow];exact sub_eq_zero.mp E)
    rw [Y,mul_pow] at e
    apply mul_left_cancel₀ (pow_ne_zero _ na)
    linear_combination -e
  · intro E;apply B
    have e:b^k=y^k:=(div_eq_one_iff_eq (pow_ne_zero _ ny)).mp
      (by rw [←div_pow];exact (sub_eq_zero.mp E).symm)
    rw [Y,mul_pow] at e
    apply mul_left_cancel₀ (pow_ne_zero _ nb)
    linear_combination -e

theorem spectator_separation_from_holonomies {y z:ℂ}(na:a≠0)(nb:b≠0)(nt:τ≠0)(ny:y≠0)
    (Y:y^k=τ*(a*b)^k)(Z:τ*z^k=1)
    (C:τ^2*(a*b)^k≠1)(A:τ^2*a^(2*k)≠1)(B:τ^2*b^(2*k)≠1):
    z*a/y≠a ∧ z*a/y≠b ∧ z*b/y≠a ∧ z*b/y≠b:=by
  have equal_nodes_forbidden:z≠y:=by
    intro E;apply C;rw [E,Y] at Z;linear_combination Z
  have off_ab:z*a/y≠b:=by
    intro E;apply B
    have eq:z*a=b*y:=(div_eq_iff ny).mp E
    have E':z^k*a^k=b^k*y^k:=by simpa only [mul_pow] using congrArg (·^k) eq
    rw [Y,mul_pow] at E'
    have zB:z^k=τ*(b^k)^2:=by
      apply mul_left_cancel₀ (pow_ne_zero _ na)
      linear_combination E'
    rw [zB] at Z;rw [show 2*k=k*2 by omega,pow_mul];linear_combination Z
  have off_ba:z*b/y≠a:=by
    intro E;apply A
    have eq:z*b=a*y:=(div_eq_iff ny).mp E
    have E':z^k*b^k=a^k*y^k:=by simpa only [mul_pow] using congrArg (·^k) eq
    rw [Y,mul_pow] at E'
    have zA:z^k=τ*(a^k)^2:=by
      apply mul_left_cancel₀ (pow_ne_zero _ nb)
      linear_combination E'
    rw [zA] at Z;rw [show 2*k=k*2 by omega,pow_mul];linear_combination Z
  refine ⟨?_,off_ab,off_ba,?_⟩
  · intro E;apply equal_nodes_forbidden
    exact mul_right_cancel₀ na ((div_eq_iff ny).mp E |>.trans (mul_comm _ _))
  · intro E;apply equal_nodes_forbidden
    exact mul_right_cancel₀ nb ((div_eq_iff ny).mp E |>.trans (mul_comm _ _))

theorem choose_collision_data (hk:0<k)(na:a≠0)(nb:b≠0)(nt:τ≠0)(D:a≠b)
    (A:τ*b^k≠1)(B:τ*a^k≠1)
    (C:τ^2*(a*b)^k≠1)(X:τ^2*a^(2*k)≠1)(Y:τ^2*b^(2*k)≠1):
    ∃d:CollisionData k,d.a=a ∧ d.b=b ∧ d.τ=τ:=by
  obtain ⟨y,yP⟩:=IsAlgClosed.exists_pow_nat_eq (τ*(a*b)^k) hk
  obtain ⟨z,zP⟩:=IsAlgClosed.exists_pow_nat_eq τ⁻¹ hk
  have ny:y≠0:=by intro e;rw [e,zero_pow hk.ne'] at yP;exact (mul_ne_zero nt (pow_ne_zero _ (mul_ne_zero na nb))) yP.symm
  have nz:z≠0:=by intro e;rw [e,zero_pow hk.ne'] at zP;exact (inv_ne_zero nt) zP.symm
  have Z:τ*z^k=1:=by rw [zP,mul_inv_cancel₀ nt]
  obtain ⟨NA,NB⟩:=normal_seed_nonzero na nb ny yP A B
  obtain ⟨SAa,SAb,SBa,SBb⟩:=spectator_separation_from_holonomies na nb nt ny yP Z C X Y
  exact ⟨⟨a,b,τ,y,z,hk,na,nb,nt,ny,nz,D,yP,Z,NA,NB,SAa,SAb,SBa,SBb⟩,rfl,rfl,rfl⟩

#print axioms choose_collision_data
end AdS4CFT3.Twisted.CyclicSector.Star

