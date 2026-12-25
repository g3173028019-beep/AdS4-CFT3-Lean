import AdS4CFT3.M2CherednikActualOrderedMoment
import AdS4CFT3.M2CherednikHomogeneousTraceWords
/-! # All microscopic orderings of the finite-rank protected mixed traces
For each actual sequence of coordinate and Dunkl insertions the
difference from literal normal order loses one momentum. The statement
is uniform over nonplanar reflection contacts and over c; it covers a
whole Weyl-symmetrized coefficient as well as an individual ordering. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (averaged D)
variable {N:ℕ}

def positionNumber (l:List Bool):ℕ:=l.count false
def momentumNumber (l:List Bool):ℕ:=l.count true
def microscopicWord (c:ℂ)(i:Fin N):List Bool→Op N
  | []=>1
  | false::l=>posOp (X i)*microscopicWord c i l
  | true::l=>D c i*microscopicWord c i l

def leadingWord (c:ℂ)(i:Fin N)(l:List Bool):Op N:=
  posOp ((X i:State N)^positionNumber l)*(D c i)^momentumNumber l

theorem position_preserves_strict (c:ℂ)(f:State N){d:ℕ}{T:Op N}(t:T∈strictlyBelow N c d):
    posOp f*T∈strictlyBelow N c d:=by
  cases d with
  | zero=>rw [show T=0 from t,mul_zero];exact (strictlyBelow N c _).zero_mem
  | succ k=>exact mul_position_bound c f k t

theorem momentum_raises_strict (c:ℂ)(i:Fin N){d:ℕ}{T:Op N}(t:T∈strictlyBelow N c d):
    D c i*T∈strictlyBelow N c (d+1):=by
  cases d with
  | zero=>rw [show T=0 from t,mul_zero];exact (strictlyBelow N c _).zero_mem
  | succ k=>exact mul_momentum_bound c i k t

theorem undressed_ordering_defect (c:ℂ)(i:Fin N)(l:List Bool):
    microscopicWord c i l-leadingWord c i l∈strictlyBelow N c (momentumNumber l):=by
  induction l with
  | nil=>simp only [microscopicWord,leadingWord,positionNumber,momentumNumber,List.count_nil,pow_zero,
      pos_one,one_mul,sub_self];exact (strictlyBelow N c _).zero_mem
  | cons key l ih=>
    cases key
    · have pos:positionNumber (false::l)=positionNumber l+1:=by simp [positionNumber]
      have mom:momentumNumber (false::l)=momentumNumber l:=by simp [momentumNumber]
      have lead:leadingWord c i (false::l)=posOp (X i)*leadingWord c i l:=by
        unfold leadingWord;rw [pos,mom,pow_succ',pos_product,mul_assoc]
      rw [microscopicWord,lead,mom,←mul_sub]
      exact position_preserves_strict c _ ih
    · have pos:positionNumber (true::l)=positionNumber l:=by simp [positionNumber]
      have mom:momentumNumber (true::l)=momentumNumber l+1:=by simp [momentumNumber]
      let f:State N:=(X i)^positionNumber l
      let R:Op N:=(D c i)^momentumNumber l
      have diff:=momentum_raises_strict c i ih
      have orderR:R∈ofOrder N c (momentumNumber l):=by
        rw [show R=momenta c (colorList (Finsupp.single i (momentumNumber l))) from (one_color_momentum _ _ _).symm]
        have size:height (Finsupp.single i (momentumNumber l))=momentumNumber l:=by
          rw [color_height_degree,Finsupp.degree_single]
        have w:=word_filtered c (colorList (Finsupp.single i (momentumNumber l)))
        change _∈ofOrder N c (height (Finsupp.single i (momentumNumber l))) at w
        rwa [size] at w
      have correction: (D c i*posOp f-posOp f*D c i)*R∈ofOrder N c (momentumNumber l):=by
        simpa only [zero_add] using actual_filtered_product c 0 _ (one_contact_degree c i f) orderR
      change D c i*(microscopicWord c i l-posOp f*R)∈_ at diff
      have e:microscopicWord c i (true::l)-leadingWord c i (true::l)=
          D c i*(microscopicWord c i l-posOp f*R)+(D c i*posOp f-posOp f*D c i)*R:=by
        rw [microscopicWord,leadingWord,pos,mom,pow_succ']
        change _-posOp f*(D c i*R)=_
        simp only [mul_sub,sub_mul,mul_assoc];abel
      rw [e,mom];exact (ofOrder N c _).add_mem diff correction

theorem projector_order_zero (c:ℂ):averaged N∈ofOrder N c 0:=by
  change _ • (∑g:Group N,permOp g)∈_
  apply (ofOrder N c 0).smul_mem;apply (ofOrder N c 0).sum_mem;intro g _
  simpa only [mul_one] using mul_permutation_bound c g 0 (identity_order_zero c)

def traceOrdering (c:ℂ)(l:List Bool):Op N:=(∑i:Fin N,microscopicWord c i l)*averaged N

theorem any_trace_ordering_lifts (c:ℂ)(l:List Bool):
    traceOrdering (N:=N) c l-normalizedMap N c (GeometricTrace.moment N (positionNumber l,momentumNumber l))
      ∈strictlyBelow N c (momentumNumber l):=by
  rw [quantized_literal_mixed_trace,braneMoment,traceOrdering,←Finset.sum_mul,←sub_mul,←Finset.sum_sub_distrib]
  have h:(∑i:Fin N,(microscopicWord c i l-posOp (X i)^positionNumber l*(D c i)^momentumNumber l))
      ∈strictlyBelow N c (momentumNumber l):=by
    apply (strictlyBelow N c _).sum_mem;intro i _
    simpa only [leadingWord,position_power] using undressed_ordering_defect c i l
  simpa only [add_zero] using below_times_within c h (projector_order_zero c)

#print axioms undressed_ordering_defect
#print axioms any_trace_ordering_lifts
end AdS4CFT3.M2CherednikPBW
