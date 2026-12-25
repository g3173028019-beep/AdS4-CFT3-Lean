import AdS4CFT3.D4FluxActualNullScalarCartanProjection
import AdS4CFT3.D4FluxActualScalarNullBidegreeCount

/-! # Exact null orbital occupation and common pair-number coordinates

For a true four-charge null monomial, the occupation imbalance
in plane a is e_(2a)-e_(2a+1). Its positive and negative
occupations are uniquely the positive/negative parts of that
charge plus a common nonnegative pair number. The full degree
is consequently the sum of absolute charges plus twice the
total pair number. This is an actual bijection on the original
null-coordinate exponents, not a weight generating ansatz.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualCartanOrbitalOccupations
open D4FluxActualNullScalarCartanProjection (orbitWeight)
open D4FluxActualSpinPlanePolynomialCharge (planeMonWeight)
open D4FluxActualFockPlaneWeights (slotPlaneWeight)
open D4FluxActualNullCoframeTransform (evenAxis oddAxis plane positive plane_even plane_odd positive_even positive_odd axis_cases)
open D4FluxActualScalarNullBidegreeCount (eo degree_split split join expEquiv)
open D4FluxRaritaWeylCliffordAlgebra (Axis)
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 130000

abbrev Ex:=Axis→₀ℕ
abbrev PairCounts:=Fin 4→₀ℕ

theorem actual_plane_slots:∀(a:Fin 4)(i:Axis),
    slotPlaneWeight a i=if i=evenAxis a then 1 else if i=oddAxis a then -1 else 0:=by decide
theorem orbital_imbalance (e:Ex) (a:Fin 4):
    planeMonWeight a e=(e (evenAxis a):ℤ)-(e (oddAxis a):ℤ):=by
  unfold planeMonWeight
  simp only [actual_plane_slots,mul_ite,mul_one,mul_neg,mul_zero]
  have E:evenAxis a≠oddAxis a:=by
    intro E
    have W:=congrArg Fin.val E
    simp [evenAxis,oddAxis] at W
  simp_rw [show ∀i:Axis,(if i=evenAxis a then (e i:ℤ) else if i=oddAxis a then -(e i:ℤ) else 0)=
      (if i=evenAxis a then (e i:ℤ) else 0)+(if i=oddAxis a then -(e i:ℤ) else 0) by
    intro i;by_cases h:i=evenAxis a
    · subst i;simp [E]
    · simp [h]]
  rw [Finset.sum_add_distrib]
  simp [sub_eq_add_neg]

def minimumPairs (e:Ex):PairCounts:=
  Finsupp.equivFunOnFinite.symm (fun a=>min (e (evenAxis a)) (e (oddAxis a)))

def writePairs (q:Fin 4→ℤ) (p:PairCounts):Ex:=
  join (Finsupp.equivFunOnFinite.symm (fun a=>(q a).toNat+p a),
        Finsupp.equivFunOnFinite.symm (fun a=>(-q a).toNat+p a))

theorem write_even (q:Fin 4→ℤ) (p:PairCounts) (a:Fin 4):
    writePairs q p (evenAxis a)=(q a).toNat+p a:=by
  simp [writePairs,join,plane_even,positive_even]
theorem write_odd (q:Fin 4→ℤ) (p:PairCounts) (a:Fin 4):
    writePairs q p (oddAxis a)=(-q a).toNat+p a:=by
  simp [writePairs,join,plane_odd,positive_odd]
theorem min_read (e:Ex) (a:Fin 4):minimumPairs e a=min (e (evenAxis a)) (e (oddAxis a)):=rfl

theorem write_charge (q:Fin 4→ℤ) (p:PairCounts):orbitWeight (writePairs q p)=q:=by
  funext a
  unfold orbitWeight
  rw [orbital_imbalance,write_even,write_odd]
  omega

theorem read_write (q:Fin 4→ℤ) (p:PairCounts):minimumPairs (writePairs q p)=p:=by
  ext a
  rw [min_read,write_even,write_odd]
  omega

theorem write_read (e:Ex):writePairs (orbitWeight e) (minimumPairs e)=e:=by
  ext i
  have H:=axis_cases i
  by_cases I:positive i
  · rw [if_pos I] at H
    rw [←H,write_even,min_read]
    change (planeMonWeight (plane i) e).toNat+_=_
    rw [orbital_imbalance]
    omega
  · rw [if_neg I] at H
    rw [←H,write_odd,min_read]
    change (-planeMonWeight (plane i) e).toNat+_=_
    rw [orbital_imbalance]
    omega

def absWeight (q:Fin 4→ℤ):ℕ:=∑a:Fin 4,(q a).natAbs

theorem true_pair_degree (q:Fin 4→ℤ) (p:PairCounts):
    (writePairs q p).degree=absWeight q+2*p.degree:=by
  simp only [Finsupp.degree_eq_sum]
  rw [←Equiv.sum_comp eo (fun i:Axis=>writePairs q p i),Fintype.sum_sum_type]
  change (∑a:Fin 4,writePairs q p (evenAxis a))+(∑a:Fin 4,writePairs q p (oddAxis a))=_
  simp only [write_even,write_odd,absWeight]
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  omega

theorem true_degree_charge (e:Ex):
    e.degree=absWeight (orbitWeight e)+2*(minimumPairs e).degree:=by
  simpa only [write_read] using true_pair_degree (orbitWeight e) (minimumPairs e)

end D4FluxActualCartanOrbitalOccupations
#print axioms AdS4CFT3.D4FluxActualCartanOrbitalOccupations.true_degree_charge
