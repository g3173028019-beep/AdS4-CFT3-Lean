import AdS4CFT3.TwistedABJMQuotientLocalContinuation
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Nodup
/-! # Every monic coefficient point realizes the two physical root spectra
The complex fundamental theorem of algebra enumerates every
monic characteristic with exactly N roots counted with
multiplicity. Thus the two-node quotient chart is surjective.
If both polynomials have simple roots, the root realization is
Weyl-distinct, and if their root values avoid the four actual
matter divisors and zero holonomy, zero quotient rows imply
the true original microscopic Bethe equations. No implicit
assumption of a regular root realization is made. -/
noncomputable section
open scoped Classical Polynomial
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Polynomial
variable {N:ℕ}

theorem monic_polynomial_root_realization (p:ℂ[X])(H:p.Monic)(D:p.natDegree=N):
    ∃x:Fin N→ℂ,characteristic x=p∧
      (∀i,p.IsRoot (x i))∧(p.roots.Nodup→Function.Injective x):=by
  let l:=p.roots.toList
  have split:=IsAlgClosed.splits p
  have len:l.length=N:=by simpa [l,←D] using split.natDegree_eq_card_roots.symm
  let e:Fin N≃Fin l.length:=finCongr len.symm
  let x(i:Fin N):ℂ:=l.get (e i)
  have E:(characteristic x)=p:=by
    unfold characteristic x
    rw [Equiv.prod_comp e (fun i:Fin l.length=>X-C (l.get i))]
    rw [←List.prod_ofFn]
    have L:List.ofFn (fun i:Fin l.length=>X-C (l.get i))=l.map (fun a=>X-C a):=by
      rw [show (fun i:Fin l.length=>X-C (l.get i))=(fun a:ℂ=>X-C a)∘l.get by rfl,
        ←List.map_ofFn,List.ofFn_get]
    rw [L,split.eq_prod_roots_of_monic H]
    have A:(l:Multiset ℂ)=p.roots:=by simp [l]
    rw [←A]
    rfl
  refine ⟨x,E,?_,?_⟩
  · intro i
    change p.eval (x i)=0
    rw [←E,characteristic_eval]
    exact prod_eq_zero (f:=fun j=>x i-x j) (mem_univ i) (sub_self _)
  · intro nodup
    have lnd:l.Nodup:=by
      apply Multiset.coe_nodup.mp
      simpa only [l,Multiset.coe_toList] using nodup
    exact (List.nodup_iff_injective_get.mp lnd).comp e.injective

theorem coefficientMap_surjective(N:ℕ):Function.Surjective (coefficientMap (N:=N)):=by
  intro c
  let P:=monicCoefficientPoly (lowerTuple c)
  let Q:=monicCoefficientPoly (upperTuple c)
  obtain ⟨x,L,_,_⟩:=monic_polynomial_root_realization P (monicCoefficientPoly_monic _) (monicCoefficientPoly_natDegree _)
  obtain ⟨y,U,_,_⟩:=monic_polynomial_root_realization Q (monicCoefficientPoly_monic _) (monicCoefficientPoly_natDegree _)
  refine ⟨joinTuples x y,?_⟩
  unfold coefficientMap
  change joinTuples (lowerCoefficients (characteristic x)) (lowerCoefficients (characteristic y))=c
  rw [L,U,exact_lowerCoefficients_chart,exact_lowerCoefficients_chart]
  funext i;cases i<;>rfl

def quotientRootRegular(Y:Flavors)(c:CoeffPoint N):Prop:=
    let P:=monicCoefficientPoly (lowerTuple c)
    let Q:=monicCoefficientPoly (upperTuple c)
    P.roots.Nodup∧Q.roots.Nodup∧
    (∀a:ℂ,P.IsRoot a→a≠0)∧(∀b:ℂ,Q.IsRoot b→b≠0)∧
    (∀a b:ℂ,P.IsRoot a→Q.IsRoot b→ regularEdge Y a b)

theorem homogeneous_edge_implies_ratio_regular {Y:Flavors}{x y:ℂ}(nx:x≠0)
    (R:regularEdge Y x y):regular Y (y/x):=by
  have A(c:ℂ):1-c*(y/x)=(x-c*y)/x:=by field_simp [nx]
  have B(c:ℂ):c-y/x=(c*x-y)/x:=by field_simp [nx]
  unfold regular numerator denominator
  rw [A,A,B,B,div_mul_div_comm,div_mul_div_comm]
  exact ⟨div_ne_zero R.1 (mul_ne_zero nx nx),div_ne_zero R.2 (mul_ne_zero nx nx)⟩

theorem genuine_root_realization_of_quotient_zero {k:ℕ}{τ:ℂ}{Y:Flavors}
    (ny:∀a,Y a≠0)(B:balanced Y)(c:CoeffPoint N)(Q0:quotientRows k τ Y c=0)
    (R:quotientRootRegular Y c):
    ∃z:CoeffPoint N,coefficientMap z=c∧Function.Injective (lowerTuple z)∧Function.Injective (upperTuple z)∧
      configurationRegular Y (lowerTuple z) (upperTuple z)∧solutions k τ Y (lowerTuple z) (upperTuple z):=by
  let P:=monicCoefficientPoly (lowerTuple c)
  let Q:=monicCoefficientPoly (upperTuple c)
  obtain ⟨x,L,xroot,xInj⟩:=monic_polynomial_root_realization P (monicCoefficientPoly_monic _) (monicCoefficientPoly_natDegree _)
  obtain ⟨y,U,yroot,yInj⟩:=monic_polynomial_root_realization Q (monicCoefficientPoly_monic _) (monicCoefficientPoly_natDegree _)
  obtain ⟨ND,MD,NX,NY,Reg⟩:=R
  let z:=joinTuples x y
  have Eq:coefficientMap z=c:=by
    unfold coefficientMap z
    change joinTuples (lowerCoefficients (characteristic x)) (lowerCoefficients (characteristic y))=c
    rw [L,U,exact_lowerCoefficients_chart,exact_lowerCoefficients_chart]
    funext i;cases i<;>rfl
  have RG:configurationRegular Y (lowerTuple z) (upperTuple z):=
    ⟨fun i=>NX (x i) (xroot i),fun j=>NY (y j) (yroot j),
      fun i j=>homogeneous_edge_implies_ratio_regular (NX (x i) (xroot i)) (Reg (x i) (y j) (xroot i) (yroot j))⟩
  exact ⟨z,Eq,xInj ND,yInj MD,RG,zero_quotient_recovers_original ny B z RG (by rw [Eq,Q0])⟩

#print axioms coefficientMap_surjective
#print axioms genuine_root_realization_of_quotient_zero
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
