import AdS4CFT3.M2DunklFiniteMultitraceSymbol
/-! # Lifting homogeneous protected multi-trace combinations
At fixed momentum degree take the same finite linear combination of
actual ordered quantum words. Its measured symbol is the given
classical combination on every regular fiber, including when the
classical polynomial vanishes by a finite-rank trace identity. The
converse lower-order reduction on a global algebra is deliberately
not assumed. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}{ι:Type*}

def traceLift (N:ℕ)(c:ℂ)(I:Finset ι)(z:ι→ℂ)(words:ι→List (ℕ×ℕ)):Endo N:=
  ∑i∈I,z i • absoluteWord N c (words i)

theorem trace_lift_filtered (c:ℂ)(I:Finset ι)(z:ι→ℂ)(words:ι→List (ℕ×ℕ))
    (d:ℕ)(degree:∀i∈I,momentumOrder (words i)=d)(S:Wave N)(s:S.IsSymmetric):
    cutFiltered (positionMultiplier S) (traceLift N c I z words) d:=by
  unfold cutFiltered traceLift;rw [rcut_finite_sum]
  apply Finset.sum_eq_zero;intro i hi;rw [rcut_scale,←degree i hi]
  rw [show rightCuts (positionMultiplier S) (absoluteWord N c (words i)) (momentumOrder (words i)+1)=0 from
    (measured_word c S s (words i)).1,smul_zero]

theorem linear_word_measure (c:ℂ)(I:Finset ι)(z:ι→ℂ)(words:ι→List (ℕ×ℕ))(S:Wave N)(d:ℕ):
    cutSymbol (positionMultiplier S) (traceLift N c I z words) d=
      ∑i∈I,z i • cutSymbol (positionMultiplier S) (absoluteWord N c (words i)) d:=by
  rw [cutSymbol,traceLift,rcut_finite_sum,Finset.smul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [rcut_scale,cutSymbol,smul_comm]

/-- One common probe for all homogeneous multi-trace combinations
and all degrees on the chosen fiber. -/
theorem homogeneous_geometric_lift (c:ℂ)(x y:Fin N→ℂ)(regular:Function.Injective x):
    ∃S:Wave N,S.IsSymmetric ∧ ∀(I:Finset ι)(z:ι→ℂ)(words:ι→List (ℕ×ℕ))(d:ℕ),
      (∀i∈I,momentumOrder (words i)=d)→
      MvPolynomial.eval x (cutSymbol (positionMultiplier S) (traceLift N c I z words) d 1)=
        ∑i∈I,z i*((words i).map (fun w=>M2HiggsMixedTrace.actualTrace (cotangentPoint x y) (w.2,w.1))).prod:=by
  obtain ⟨S,s,read⟩:=regular_multitrace_measurement c x y regular
  refine ⟨S,s,?_⟩;intro I z words d degree
  rw [linear_word_measure,LinearMap.sum_apply,map_sum]
  apply Finset.sum_congr rfl;intro i hi
  rw [LinearMap.smul_apply,scalar_as_constant,map_mul,MvPolynomial.eval_C,←degree i hi,read]

#print axioms homogeneous_geometric_lift
end AdS4CFT3.M2DunklFinite
