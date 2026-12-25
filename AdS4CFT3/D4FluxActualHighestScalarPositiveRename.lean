import AdS4CFT3.D4FluxActualHighestVectorSpinParents
import AdS4CFT3.D4FluxActualFourVariableTangencyRankCore
import AdS4CFT3.D4FluxActualHolomorphicNullDerivativeNorm

/-! # Actual positive-null polynomial coordinate equivalence

Use the literal polynomial rename from four independent complex
positive null coordinates into the actual eight-variable Cartesian
coefficient ring. Its left inverse is the plane rename. On the
actual highest scalar charge support the reverse composite is
also identity, since it fixes every occupied coefficient index.
Thus the four-variable checked tangent algebra is identified with
the actual positive-null scalar parents by explicit polynomial
maps, avoiding any assumption or heavy historical basis import.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualHighestScalarPositiveRename
open D4FluxActualFourVariableTangencyRankCore (Axis4 P4 space space_mem)
open D4FluxActualScalarChargeCubicDictionary (WeightSupport)
open D4FluxActualScalarNullBidegreeCount (split weight_split degree_split)
open D4FluxActualPureHopfPolynomialExpansion (pure_bidegree)
open D4FluxActualHolomorphicNullDerivativeNorm (negative_exponent_zero)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane plane_even positive positive_even positive_odd axis_cases)
open D4FluxActualNullFormBasisCharge (polynomialWeight)
open D4FluxRaritaActualPolynomialOps (P)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
open MvPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 110000

def include4:P4→ₐ[ℂ]P:=rename evenAxis
def read4:P→ₐ[ℂ]P4:=rename plane

theorem read_include (f:P4):read4 (include4 f)=f:=by
  rw [read4,include4,rename_rename,show plane ∘ evenAxis=id from funext plane_even,rename_id_apply]

theorem actual_highest_read {n:ℕ} {f:P} (H:f.IsHomogeneous n):
    (read4 f).IsHomogeneous n:=H.rename_isHomogeneous

theorem include_hom {n:ℕ} {f:P4} (H:f.IsHomogeneous n):
    (include4 f).IsHomogeneous n:=H.rename_isHomogeneous

theorem include_highest {n:ℕ} {f:P4} (H:f.IsHomogeneous n):
    WeightSupport n (include4 f):=by
  intro e he
  obtain ⟨d,rfl,hd⟩:=coeff_rename_ne_zero evenAxis f e he
  have E:d.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact H hd
  have Z:(split (d.mapDomain evenAxis)).2=0:=by
    apply Finsupp.ext
    intro a
    change d.mapDomain evenAxis (oddAxis a)=0
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨b,E⟩
    have S:=congrArg positive E
    rw [positive_even,positive_odd] at S
    contradiction
  have D: (d.mapDomain evenAxis).degree=n:=by rw [Finsupp.degree_mapDomain,E]
  have F:=degree_split (d.mapDomain evenAxis)
  rw [Z,D] at F
  rw [weight_split,Z]
  simp at F ⊢
  omega

theorem rename_fixes_highest {n:ℕ} {f:P} (H:f.IsHomogeneous n) (Q:WeightSupport n f):
    include4 (read4 f)=f:=by
  rw [include4,read4,rename_rename]
  calc
    _=rename (evenAxis ∘ plane) (∑e∈f.support,monomial e (f.coeff e)):=
      congrArg (rename (evenAxis ∘ plane)) f.support_sum_monomial_coeff.symm
    _=∑e∈f.support,monomial e (f.coeff e):=by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro e he
      rw [rename_monomial]
      have N:=mem_support_iff.mp he
      have E:e.degree=n:=by rw [Finsupp.degree_eq_weight_one];exact H N
      have Z:=(pure_bidegree e E (Q e N)).2
      have C:e.mapDomain (evenAxis ∘ plane)=e.mapDomain id:=by
        apply Finsupp.mapDomain_congr rfl
        intro i hi
        have J:positive i=true:=by
          by_contra W
          exact (Finsupp.mem_support_iff.mp hi) (negative_exponent_zero e Z i (Bool.eq_false_iff.mpr W))
        simpa [J] using axis_cases i
      rw [C,Finsupp.mapDomain_id]
    _=f:=f.support_sum_monomial_coeff

theorem read4_multiply (a:Fin 4) (f:P):
    read4 (X (evenAxis a)*f)=X a*read4 f:=by
  rw [map_mul]
  change rename plane (X (evenAxis a))*_=_
  rw [rename_X,plane_even]
theorem include4_multiply (a:Fin 4) (f:P4):
    include4 (X a*f)=X (evenAxis a)*include4 f:=by
  rw [map_mul]
  change rename evenAxis (X a)*_=_
  rw [rename_X]

def include4Space (n:ℕ) : space n→ₗ[ℂ]P:=
  include4.toLinearMap.comp (Submodule.subtype (space n))

theorem include4Space_inj (n:ℕ):Function.Injective (include4Space n):=by
  intro f g E
  apply Subtype.ext
  have H:=congrArg read4 E
  change read4 (include4 f.val)=read4 (include4 g.val) at H
  simpa only [read_include] using H

end D4FluxActualHighestScalarPositiveRename
#print axioms AdS4CFT3.D4FluxActualHighestScalarPositiveRename.rename_fixes_highest
#print axioms AdS4CFT3.D4FluxActualHighestScalarPositiveRename.include_highest
