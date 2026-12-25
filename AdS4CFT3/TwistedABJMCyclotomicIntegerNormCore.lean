import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
/-! # Exact integer product over a cyclotomic evaluation orbit

The product of an integer-coefficient polynomial evaluated at
all primitive d-th roots of unity is the integer resultant against
the monic d-th cyclotomic polynomial. It is therefore either zero
or has complex modulus at least one. This arithmetic input will be
used exclusively for the actual integer-population torus trace.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial

theorem cyclotomic_integer_evaluation_product(d:ℕ)(hd:0<d)(p:Polynomial ℤ):
    ∃r:ℤ,(r:ℂ)=∏z∈primitiveRoots d ℂ,Polynomial.aeval z p:=by
  letI:NeZero (d:ℂ):=⟨by exact_mod_cast hd.ne'⟩
  let f:=cyclotomic d ℤ
  let g:=p.map (Int.castRingHom ℂ)
  let c:=cyclotomic d ℂ
  have M:f.map (Int.castRingHom ℂ)=c:=map_cyclotomic_int d ℂ
  have Df:c.natDegree=f.natDegree:=by
    rw [←M,natDegree_map_eq_of_injective (Int.cast_injective:Function.Injective (Int.castRingHom ℂ))]
  have Dg:g.natDegree=p.natDegree:=
    natDegree_map_eq_of_injective (Int.cast_injective:Function.Injective (Int.castRingHom ℂ)) p
  refine ⟨f.resultant p,?_⟩
  have E:Polynomial.resultant c g c.natDegree g.natDegree=
      (f.resultant p:ℂ):=by
    rw [Df,Dg,←M,show g=p.map (Int.castRingHom ℂ) from rfl,resultant_map_map]
    rfl
  have F:=Polynomial.resultant_eq_prod_eval c g g.natDegree le_rfl (IsAlgClosed.splits c)
  have cm:c.Monic:=cyclotomic.monic d ℂ
  rw [cm.leadingCoeff,one_pow,one_mul,
    show c.roots=(primitiveRoots d ℂ).val from cyclotomic.roots_eq_primitiveRoots_val,
    Finset.prod_map_val] at F
  rw [←E,F]
  apply prod_congr rfl
  intro z _
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
  rfl

theorem cyclotomic_integer_evaluation_product_norm_lower(d:ℕ)(hd:0<d)(p:Polynomial ℤ)
    (NZ:∀z∈primitiveRoots d ℂ,Polynomial.aeval z p≠0):
    1≤∏z∈primitiveRoots d ℂ,‖Polynomial.aeval z p‖:=by
  obtain ⟨r,R⟩:=cyclotomic_integer_evaluation_product d hd p
  have nr:r≠0:=by
    intro E
    rw [E,Int.cast_zero] at R
    exact (prod_ne_zero_iff.mpr NZ) R.symm
  have H:1≤‖(r:ℂ)‖:=by
    rw [Complex.norm_intCast,←Int.cast_abs]
    have I:0 < |r|:=abs_pos.mpr nr
    have J:1 ≤ |r|:=by omega
    exact_mod_cast J
  rw [R,norm_prod] at H
  exact H

#print axioms cyclotomic_integer_evaluation_product
#print axioms cyclotomic_integer_evaluation_product_norm_lower
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
