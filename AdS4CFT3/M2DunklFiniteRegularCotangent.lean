import AdS4CFT3.M2DunklFinitePrincipalSymbol
import AdS4CFT3.M2HiggsMixedTraceGeometricPoints
import Mathlib.LinearAlgebra.Lagrange
/-! # Recovering the actual two-brane-coordinate trace from all-rank symbols
At distinct positions the cotangent fiber is arbitrary: interpolate
the desired momenta at the actual positions, then integrate the
interpolation polynomial as a finite combination of invariant power
sums. Its gradient realizes that fiber by genuine polynomial probes.
No density or faithfulness assertion at the discriminant is needed.
The nested-commutator formula itself remains valid on every collision. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

def primitiveProbe (N:ℕ)(p:Polynomial ℂ):Wave N:=
  ∑k∈p.support,C (p.coeff k/((k:ℂ)+1))*powerSum N (k+1)

theorem probe_symmetric (p:Polynomial ℂ):(primitiveProbe N p).IsSymmetric:=by
  intro g;rw [primitiveProbe,map_sum]
  apply Finset.sum_congr rfl;intro k _
  rw [map_mul,MvPolynomial.rename_C,powers_are_invariant (N:=N) (k+1) g]

theorem gradient_of_probe (p:Polynomial ℂ)(i:Fin N):
    pderiv i (primitiveProbe N p)=∑k∈p.support,C (p.coeff k)*(MvPolynomial.X i)^k:=by
  rw [primitiveProbe,map_sum]
  apply Finset.sum_congr rfl;intro k _
  rw [pderiv_C_mul,power_gradient,←mul_assoc,←map_mul,Nat.cast_succ,
    div_mul_cancel₀ _ (by exact_mod_cast Nat.succ_ne_zero k)]

theorem eval_probe_gradient (p:Polynomial ℂ)(x:Fin N→ℂ)(i:Fin N):
    MvPolynomial.eval x (pderiv i (primitiveProbe N p))=p.eval (x i):=by
  rw [gradient_of_probe,map_sum,Polynomial.eval_eq_sum,Polynomial.sum_def]
  simp [map_pow]

theorem whole_regular_fiber (x y:Fin N→ℂ)(regular:Function.Injective x):
    ∃S:Wave N,S.IsSymmetric ∧ ∀i:Fin N,MvPolynomial.eval x (pderiv i S)=y i:=by
  let p:=Lagrange.interpolate univ x y
  refine ⟨primitiveProbe N p,probe_symmetric _,?_⟩
  intro i;rw [eval_probe_gradient]
  exact Lagrange.eval_interpolate_at_node y (regular.injOn) (mem_univ i)

def cotangentPoint (x y:Fin N→ℂ):M2HiggsMixedTrace.configuration N:=
  fun z=>if z.2 then y z.1 else x z.1

theorem classical_symbol_value (x y:Fin N→ℂ)(a b:ℕ):
    M2HiggsMixedTrace.actualTrace (cotangentPoint x y) (b,a)=∑i:Fin N,(y i)^a*(x i)^b:=by
  rw [M2HiggsMixedTrace.literal_mixed_trace,M2HiggsMixedTrace.mixedTrace,map_sum]
  apply Finset.sum_congr rfl;intro i _
  simp [M2HiggsMixedTrace.particle,cotangentPoint,mul_comm]

/-- One invariant probe realizes *simultaneously* all current symbols on a
given regular cotangent fiber. The outputs are the archived CP47 literal
matrix traces of the paired brane coordinates. -/
theorem regular_fiber_trace_readout (c:ℂ)(x y:Fin N→ℂ)(regular:Function.Injective x):
    ∃S:Wave N,S.IsSymmetric ∧ ∀a b:ℕ,
      MvPolynomial.eval x (rightCuts (positionMultiplier S) (mixedTrace N c a b) a 1)=
        (a.factorial:ℂ)*M2HiggsMixedTrace.actualTrace (cotangentPoint x y) (b,a):=by
  obtain ⟨S,s,h⟩:=whole_regular_fiber x y regular
  refine ⟨S,s,?_⟩;intro a b
  rw [measured_symbol_on_wave c a b S 1 s,mul_one,scalar_as_constant,map_mul,MvPolynomial.eval_C,
    map_sum,classical_symbol_value]
  simp only [map_mul,map_pow,h,MvPolynomial.eval_X]

#print axioms whole_regular_fiber
#print axioms regular_fiber_trace_readout
end AdS4CFT3.M2DunklFinite
