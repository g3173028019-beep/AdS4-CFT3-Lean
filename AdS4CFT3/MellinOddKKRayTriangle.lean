import AdS4CFT3.MellinOddKKRayMack
import AdS4CFT3.MellinOddKKTriangularReplay
/-!
# A symbolic degree certificate for a complete candidate primary triangle

All ten primary entries through q+l=3 are encoded by their proposed
rational formulas, independently of the Barnes and Mack source code.
Substitution into each local source equation produces a certified
meromorphic sheet. Thus its computable degree/pole budget suffices to
turn a *finite exact replay* into the original CFT identity for every
rational p>1. A budget alone does not assert the replay succeeded.
-/
namespace AdS4CFT3.MellinOddKKRayTriangle
open Finset
open MellinChargeFactoredPoles (Mono Sheet scalar)
open MellinChargeRayCertificate (const c z twice factor minus times)
open MellinOddKKTriangularReplay (cell proposed addTerms)
open MellinChargeGermCertificate (Entry)
local notation "Σₛ" => MellinChargeRayCertificate.sum

def X (k:ℚ):Mono:=factor (z+c k)
def Y (k:ℚ):Mono:=factor (twice z+c k)
def P (coeff:List ℚ):Sheet:=
  match coeff with
  | []=>scalar 0
  | a::t=>(scalar a).plus ((P t).weight (X 0))

def candidate : ℕ→ℕ→Sheet
  | 0,0=>scalar 1
  | 0,1=>MellinChargeFactoredPoles.pure (const (8/3)*X 0*X 2/(X 1*X 3))
  | 0,2=>MellinChargeFactoredPoles.pure (const (128/35)*X 0*X 2*X 4*X 6/(X 1*X 3*X 5*X 7))
  | 1,0=>(P [10,3]).weight (const (2/3)*X (-1)*X 2/(X 1*Y 7))
  | 1,1=>(P [38,7]).weight (const (16/21)*X (-1)*X 2^2*X 4/(X 1*X 3*X 5*Y 11))
  | 2,0=>(P [72,40,5]).weight (const (2/15)*X (-1)*X 2*factor (twice z+z+c 14)/(X 3*Y 9*Y 11))
  | 0,3=>MellinChargeFactoredPoles.pure
      (const (1024/231)*X 0*X 2*X 4*X 6*X 8*X 10/(X 1*X 3*X 5*X 7*X 9*X 11))
  | 1,2=>(P [82,11]).weight (const (256/385)*X (-1)*X 2^2*X 4*X 6*X 8/(X 1*X 3*X 5*X 7*X 9*Y 15))
  | 2,1=>(P [992,624,118,7]).weight (const (16/21)*X (-1)*X 2*X 4*X 6/(X 3*X 5*X 7*Y 13*Y 15))
  | 3,0=>(P [24352,20680,6132,770,35]).weight (const (4/105)*X (-1)*X 2*X 4/(X 5*Y 11*Y 13*Y 15))
  | _,_=>scalar 0

theorem candidate_value (q l:ℕ) (p:ℚ) :(candidate q l).value p=proposed p q l := by
  rcases q with _|_|_|_|q <;> rcases l with _|_|_|_|l <;>
    simp [candidate,proposed,MellinOddKKThirdEdgeShape.thirdPrimary,P,X,Y,scalar,div_eq_mul_inv,
      mul_inv_rev] <;> ring

def residual (q l:ℕ):Sheet:=
  let low:=Σₛ (fun i=>Σₛ (fun j=>times (candidate i j) (MellinOddKKRayMack.block i (2*j) (q-i) (2*l)))
    (l+(q-i)+1)) q
  let ang:=Σₛ (fun j=>times (candidate q j) (MellinOddKKRayMack.block q (2*j) 0 (2*l))) l
  minus (((minus (minus (MellinOddKKRayBarnes.source q (2*l)) low) ang)).weight
      (MellinOddKKRayBarnes.head q (2*l)).inv) (candidate q l)

theorem addTerms_range (v:ℕ→ℚ) (n:ℕ):addTerms v n=∑j∈range n,v j := by
  induction n with
  | zero=>simp [addTerms]
  | succ n ih=>rw [addTerms,ih,sum_range_succ]

theorem residual_value (q l:ℕ) (p:ℚ):
    (residual q l).value p=cell p (proposed p) q l-proposed p q l := by
  simp only [residual,cell,MellinChargeRayCertificate.minus_val,MellinChargeFactoredPoles.weight_val,
    MellinChargeRayCertificate.times_val,MellinChargeRayCertificate.sum_value,
    candidate_value,MellinOddKKRayBarnes.source_val,MellinOddKKRayBarnes.head_val,Mono.inv_at,
    MellinOddKKRayMack.block_val,addTerms_range,MellinOddKKChargeReadout.source_read,
    MellinOddKKChargeReadout.head_read,MellinOddKKChargeReadout.block_read,Entry.lit_val,div_eq_mul_inv]

/-- The only data-dependent hypotheses for the chosen cell: physical
regularity, root count, and the actual rational values at the nodes. -/
theorem all_charges (q l n:ℕ) (reg:MellinChargeRayCertificate.boundary (residual q l)≤1)
    (enough:(residual q l).cap<n)
    (replay:∀i:Fin n,cell ((i.val:ℚ)+2) (proposed ((i.val:ℚ)+2)) q l=proposed ((i.val:ℚ)+2) q l)
    {p:ℚ} (hp:1<p) : cell p (proposed p) q l=proposed p q l := by
  have H:=MellinChargeRayCertificate.certify (residual q l) reg n enough
    (fun i=>by rw [residual_value,replay i,sub_self]) p hp
  exact sub_eq_zero.mp ((residual_value q l p).symm.trans H)

#print axioms all_charges
end AdS4CFT3.MellinOddKKRayTriangle
