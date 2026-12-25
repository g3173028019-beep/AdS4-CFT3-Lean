import AdS4CFT3.M2DunklFiniteRegularCotangent
/-! # Sharpness of the order measurement for each protected mixed trace
A single physical translation probe resolves the maximal order without
genericity, excluded collision strata or formal momenta. Evaluating
the readout with all branes at x=1 gives exactly N a!, so the
order cannot drop for special exchange period or finite rank N>0.
At N=0 every trace generator is identically zero. -/
noncomputable section
namespace AdS4CFT3.M2DunklFinite
open MvPolynomial Finset
variable {N:ℕ}

theorem center_probe_top (c:ℂ)(a b:ℕ):
    rightCuts (positionMultiplier (powerSum N 1)) (mixedTrace N c a b) a 1=
      (a.factorial:ℂ) • powerSum N b:=by
  rw [measured_symbol_on_wave c a b _ 1 (powers_are_invariant _),mul_one]
  have h(i:Fin N):pderiv i (powerSum N 1)=1:=by simpa using power_gradient 0 i
  simp only [h,one_pow,one_mul];rfl

theorem collision_readout (c:ℂ)(a b:ℕ):
    MvPolynomial.eval (fun _:Fin N=>(1:ℂ))
      (rightCuts (positionMultiplier (powerSum N 1)) (mixedTrace N c a b) a 1)=
      (a.factorial:ℂ)*(N:ℂ):=by
  rw [center_probe_top,scalar_as_constant,map_mul,MvPolynomial.eval_C,powerSum,map_sum]
  simp

theorem sharp_finite_rank_order (c:ℂ)(a b:ℕ)(n:0<N):
    rightCuts (positionMultiplier (powerSum N 1)) (mixedTrace N c a b) a≠0 ∧
    (∀S:Wave N,S.IsSymmetric → rightCuts (positionMultiplier S) (mixedTrace N c a b) (a+1)=0):=by
  constructor
  · intro e
    have h:=collision_readout (N:=N) c a b
    rw [e,LinearMap.zero_apply,map_zero] at h
    exact (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero a) (by exact_mod_cast n.ne')) h.symm
  · exact strictly_higher_vanishes c a b

theorem no_branes_no_current (c:ℂ)(a b:ℕ):mixedTrace 0 c a b=0:=by
  simp [mixedTrace,rawMixed,formalMeasuredMoment]

#print axioms sharp_finite_rank_order
end AdS4CFT3.M2DunklFinite
