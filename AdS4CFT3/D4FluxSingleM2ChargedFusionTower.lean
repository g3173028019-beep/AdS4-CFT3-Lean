import AdS4CFT3.D4FluxRankOneThreeCharged444
import AdS4CFT3.D4FluxChargedFusionTriangle

/-! # All-rank-one nonextremal charged fusion from flavor-resolved Wick diagrams

Keep both incoming Hopf charges variable. For Xₐ=z₁ᵃz₂ bar(z₃),
Y_b=z₁ᵇz₃ bar(z₂) and V=z₁^(a+b), each legal oriented Wick diagram
has (a+b)! ways to match its first flavor, and one way for each of
the two crossed flavors. Spatial dependence is not extremal:
there are two propagators between X and Y as well as a and b to V†.
These are local normal ordered operators in the STANDARD free orbifold
ABJM dictionary, not a free parton model at general N. -/
noncomputable section
namespace AdS4CFT3.D4FluxSingleM2ChargedFusionTower
open D4FluxRankOneThreeCharged444 (Flavor Node Matching count count_formula)
def vertices (t:ℕ):Flavor→ℕ:=![t,1,1]
def pureVertices (t:ℕ):Flavor→ℕ:=![t,0,0]
theorem combinatorics (a b:ℕ):count (vertices (a+b))=(a+b).factorial ∧
    count (vertices a)=a.factorial ∧count (vertices b)=b.factorial ∧
    count (pureVertices (a+b))=(a+b).factorial :=by
  simp [count_formula,vertices,pureVertices,Fin.prod_univ_three]
def source (a b:ℕ) (i:Flavor) (j:Fin (vertices (a+b) i)):Node:=
  if i=0 then (if j.val<a then 0 else 1) else if i=1 then 0 else 1
def sink (t:ℕ) (i:Flavor) (_:Fin (vertices t i)):Node:=if i=0 then 2 else if i=1 then 1 else 0
theorem no_loops (a b:ℕ) (p:Matching (vertices (a+b))) (i:Flavor) (j:Fin (vertices (a+b) i)):
    source a b i j≠sink (a+b) i (p i j) :=by
  fin_cases i <;>simp [source,sink] <;>split_ifs <;>decide
/-- Decompose all first-flavor propagator endpoints using the canonical
Fin(a+b) equivalence. The inverse partitions the legs by source position;
this counts them for a=0 or b=0 as well. -/
def splitSource (a b:ℕ):(Fin a ⊕Fin b)≃Fin (vertices (a+b) 0):=
  finSumFinEquiv
theorem source_first (a b:ℕ) (i:Fin a):
    source a b 0 (splitSource a b (.inl i))=0 :=by
  change (if (i:ℕ)<a then (0:Node) else 1)=0
  rw [if_pos i.isLt]
theorem source_second (a b:ℕ) (j:Fin b):
    source a b 0 (splitSource a b (.inr j))=1 :=by
  change (if a+(j:ℕ)<a then (0:Node) else 1)=1
  rw [if_neg (by omega)]
theorem destinations (a b:ℕ) (p:Matching (vertices (a+b))):
    (∀i:Fin a,sink (a+b) 0 (p 0 (splitSource a b (.inl i)))=2) ∧
    (∀j:Fin b,sink (a+b) 0 (p 0 (splitSource a b (.inr j)))=2) ∧
    (∀i:Fin (vertices (a+b) 1),source a b 1 i=0 ∧sink (a+b) 1 (p 1 i)=1) ∧
    (∀i:Fin (vertices (a+b) 2),source a b 2 i=1 ∧sink (a+b) 2 (p 2 i)=0) := by
  simp [source,sink]
def coefficient (a b:ℕ):ℝ:=(count (vertices (a+b)):ℝ)/
    (Real.sqrt (count (vertices a))*Real.sqrt (count (vertices b))*Real.sqrt (count (pureVertices (a+b))))
theorem binomial (a b:ℕ):coefficient a b^2=(a+b).choose a :=by
  obtain ⟨p,q,r,s⟩:=combinatorics a b
  have eq:((a+b).choose a:ℝ)*(a.factorial:ℝ)*(b.factorial:ℝ)=((a+b).factorial:ℝ):=by
    have q:=Nat.add_choose_mul_factorial_mul_factorial b a
    rw [Nat.add_comm b a] at q
    simpa [mul_comm,mul_left_comm,mul_assoc] using (show ((a+b).choose a:ℝ)*(b.factorial:ℝ)*(a.factorial:ℝ)=((a+b).factorial:ℝ) by exact_mod_cast q)
  have x:(a.factorial:ℝ)≠0:=by positivity
  have y:(b.factorial:ℝ)≠0:=by positivity
  have z:((a+b).factorial:ℝ)≠0:=by positivity
  rw [coefficient,p,q,r,s,div_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp [x,y,z];rw [←eq];ring
theorem exchange (a b:ℕ):coefficient a b=coefficient b a :=by
  unfold coefficient;rw [Nat.add_comm b a,mul_comm (Real.sqrt (count (vertices b)))]
theorem four_four_four:coefficient 2 2^2=6 :=by rw [binomial];norm_num [Nat.choose]
/-- The projected-charge probabilities do not depend on k for an allowed
free-orbifold local correlator. V carries the sum GNO flux, not a+b
in units of the physical flux for k>1. -/
theorem flux {a b k:ℕ} [NeZero k] (A:k∣a) (B:k∣b):
    (a+b)/k=a/k+b/k ∧k*(a/k)=a ∧k*(b/k)=b :=by
  obtain ⟨u,rfl⟩:=A;obtain ⟨v,rfl⟩:=B
  have K:=NeZero.pos k
  rw [←Nat.mul_add];simp [K,Nat.mul_div_cancel_left]
end AdS4CFT3.D4FluxSingleM2ChargedFusionTower
#print axioms AdS4CFT3.D4FluxSingleM2ChargedFusionTower.binomial
