import AdS4CFT3.M2DunklFiniteExactCubicTrace
import AdS4CFT3.M2DunklFinitePlacementTriangle
import AdS4CFT3.M2DunklFiniteTraceCensus
/-! # The undeformed-period nonlinear cubic Ward identity, all degrees
At c=0 the polynomial model is an honest sum of N independent Weyl
pairs. The cubic commutator already retains the quantum d(d−1)(d−2)/4
contact; it does not reduce to just the classical Poisson bracket.
This result is an exact slice of the all-rank, all-degree hierarchy. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2DunklFinite
open Finset MvPolynomial
variable {N:ℕ}

theorem free_drift (a b:ℕ):driftTrace N 0 a b=(b:Wave N)*powerSum N (a+b-1):=by
  cases b with
  | zero=>simp [driftTrace]
  | succ b=>simp [driftTrace,C_eq_natCast,show a+(b+1)-1=a+b by omega]

theorem free_placement (a b k:ℕ):
    scalarPlacement N 0 a b k=C ((k:ℂ)*((b:ℂ)+k-1))*powerSum N (a+b+k-2):=by
  cases k with
  | zero=>simp [scalarPlacement]
  | succ k=>
    simp only [scalarPlacement,free_drift,add_zero,one_mul,map_zero,zero_mul,sub_zero,C_eq_natCast]
    rw [show a+(b+k)-1=a+b+(k+1)-2 by omega]
    simp only [map_mul,map_add,map_sub,map_one,C_eq_natCast,Nat.cast_add,Nat.cast_one];ring

theorem free_chemical_sum (n:ℕ):
    (∑p:Places n,(back p:ℂ)*((middle p:ℂ)+back p-1))=
      (n:ℂ)*(n-1)*(n+1)*(n+2)/8:=by
  rw [true_gap_census n (fun _ b k=>(k:ℂ)*((b:ℂ)+k-1))]
  change TraceCensus.cuts n (fun q k=>(k:ℂ)*(((q-k:ℕ):ℂ)+k-1))=_
  rw [←TraceCensus.first_single];unfold TraceCensus.cuts
  apply Finset.sum_congr rfl;intro q _
  apply Finset.sum_congr rfl;intro k h
  have le:k≤q:=by have b:=mem_range.mp h;omega
  change (k:ℂ)*(((q-k:ℕ):ℂ)+k-1)=(k:ℂ)*((q:ℂ)-1);rw [Nat.cast_sub le];ring

theorem scalar_card_division (n:ℕ):
    (Fintype.card (Places n):ℂ)⁻¹*(n:ℂ)*(n-1)*(n+1)*(n+2)/8=(n:ℂ)*(n-1)/4:=by
  have h:=congrArg (fun z:ℕ=>(z:ℂ)) (exact_number_of_placements n)
  push_cast at h
  calc
    _=(Fintype.card (Places n):ℂ)⁻¹*((n+1)*(n+2))*((n:ℂ)*(n-1)/8):=by ring
    _=_:=by rw [←h];field_simp [places_card_nonzero n];ring

theorem free_average (n:ℕ):
    normalizedPlacementScalar N 0 n=C ((n:ℂ)*(n-1)/4)*powerSum N (n-2):=by
  have row(p:Places n):scalarPlacement N 0 (front p) (middle p) (back p)=
      C ((back p:ℂ)*((middle p:ℂ)+back p-1))*powerSum N (n-2):=by
    rw [free_placement,fills_all_gaps]
  rw [normalizedPlacementScalar]
  simp only [row,←Finset.sum_mul,←map_sum,free_chemical_sum]
  rw [←mul_assoc,←map_mul,show (Fintype.card (Places n):ℂ)⁻¹*((n:ℂ)*(n-1)*(n+1)*(n+2)/8)=
      (n:ℂ)*(n-1)/4 by simpa only [mul_div_assoc',mul_assoc] using scalar_card_division n]

theorem honest_free_cubic_all_degrees (n:ℕ)(P:Wave N)(s:P.IsSymmetric):
    hierarchyResidual 0 n P=C (((n:ℂ)+1)*n*(n-1)/4)*powerSum N (n-2)*P:=by
  rw [exact_nonlinear_multiplier 0 n P s,free_placement,free_average]
  simp only [zero_add,Nat.cast_zero,zero_add]
  calc
    _=C ((((n+1:ℕ):ℂ))*((n:ℂ)*(n-1))-3*((n+1:ℕ):ℂ)*((n:ℂ)*(n-1)/4))*
        powerSum N (n-2)*P:=by
      simp only [map_sub,map_mul,map_ofNat];ring
    _=_:=by congr 3;push_cast;ring

#print axioms honest_free_cubic_all_degrees
end AdS4CFT3.M2DunklFinite
