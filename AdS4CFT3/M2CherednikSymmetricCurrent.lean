import AdS4CFT3.M2CherednikAllOrderings
import AdS4CFT3.M2CherednikPhysicalCarrier
import Mathlib.Data.List.Permutation
/-! # The literal symmetrized brane trace in the spherical operator algebra
The trace is taken before Weyl projection. Its word order is not
discarded: the symmetrization is the average over all distinct shuffles
of a position and b momentum insertions. Every such shuffle has the same
principal symbol; its reflection contacts are strictly lower order. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.M2CherednikPBW
open Finset MvPolynomial
open M2DunklFinite (D averaged relabel)
variable {N:ℕ}

theorem word_relabels (c:ℂ)(g:Group N)(i:Fin N)(l:List Bool):
    permOp g*microscopicWord c i l=microscopicWord c (g i) l*permOp g:=by
  induction l with
  | nil=>simp [microscopicWord]
  | cons head l ih=>
    cases head
    · have pos:relabel g (X i:State N)=X (g i):=MvPolynomial.rename_X _ _
      rw [microscopicWord,microscopicWord,←mul_assoc,move_past_position,pos,mul_assoc,ih,mul_assoc]
    · have cov:permOp g*D c i=D c (g i)*permOp g:=by
        apply LinearMap.ext;intro P;exact M2DunklFinite.dunkl_covariant c g i P
      rw [microscopicWord,microscopicWord,←mul_assoc,cov,mul_assoc,ih,mul_assoc]

theorem word_generated (c:ℂ)(i:Fin N)(l:List Bool):
    microscopicWord c i l∈cherednikImage N c:=by
  induction l with
  | nil=>exact (cherednikImage N c).one_mem
  | cons head l ih=>
    cases head
    · exact (cherednikImage N c).mul_mem (elementary_position c i) ih
    · exact (cherednikImage N c).mul_mem (elementary_momentum c i) ih

theorem word_trace_commutes (c:ℂ)(g:Group N)(l:List Bool):
    permOp g*(∑i:Fin N,microscopicWord c i l)=(∑i:Fin N,microscopicWord c i l)*permOp g:=by
  rw [Finset.mul_sum];simp_rw [word_relabels];rw [←Finset.sum_mul,Equiv.sum_comp g (fun i=>microscopicWord c i l)]

theorem projector_generated (c:ℂ):averaged N∈cherednikImage N c:=
  (cherednikImage N c).toSubmodule.smul_mem _ ((cherednikImage N c).sum_mem
    (fun g _=>elementary_weyl c g))

theorem trace_ordering_physical (c:ℂ)(l:List Bool):
    traceOrdering (N:=N) c l∈physicalCarrier N c:=by
  apply (carrier_iff c _).mpr;constructor
  · exact (cherednikImage N c).mul_mem ((cherednikImage N c).sum_mem (fun i _=>word_generated c i l))
      (projector_generated c)
  · apply (compressed_iff_bifixed _).mpr;constructor
    · intro g;unfold traceOrdering;rw [mul_assoc,actual_right_projector]
    · intro g;unfold traceOrdering;rw [←mul_assoc,word_trace_commutes,mul_assoc,actual_left_projector]

def normalSequence (a b:ℕ):List Bool:=List.replicate a false++List.replicate b true
def orderings (a b:ℕ):Finset (List Bool):=(normalSequence a b).permutations.toFinset

theorem shuffle_nonempty (a b:ℕ):(orderings a b).Nonempty:=
  ⟨normalSequence a b,List.mem_toFinset.mpr (List.mem_permutations.mpr (List.Perm.refl _))⟩

theorem shuffle_content {a b:ℕ}{l:List Bool}(h:l∈orderings a b):
    positionNumber l=a∧momentumNumber l=b:=by
  have perm:l.Perm (normalSequence a b):=List.mem_permutations.mp (List.mem_toFinset.mp h)
  constructor
  · simpa [positionNumber,normalSequence,List.count_replicate] using perm.count_eq false
  · simpa [momentumNumber,normalSequence,List.count_replicate] using perm.count_eq true

/-- Average over distinct arrangements (equivalently the usual full
symmetrization, since every arrangement occurs a! b! times there). -/
def symmetricCurrent (N:ℕ)(c:ℂ)(a b:ℕ):Op N:=
  ((orderings a b).card:ℂ)⁻¹ • ∑l∈orderings a b,traceOrdering c l

theorem symmetrized_is_physical (c:ℂ)(a b:ℕ):
    symmetricCurrent N c a b∈physicalCarrier N c:=
  (physicalCarrier N c).smul_mem _ ((physicalCarrier N c).sum_mem (fun l _=>trace_ordering_physical c l))

theorem symmetrized_leading_symbol (c:ℂ)(a b:ℕ):
    symmetricCurrent N c a b-normalizedMap N c (GeometricTrace.moment N (a,b))
      ∈strictlyBelow N c b:=by
  let T:=normalizedMap N c (GeometricTrace.moment N (a,b))
  let s:=orderings a b
  have each (l:List Bool)(hl:l∈s):traceOrdering (N:=N) c l-T∈strictlyBelow N c b:=by
    obtain ⟨ha,hb⟩:=shuffle_content hl
    simpa only [ha,hb] using any_trace_ordering_lifts (N:=N) c l
  have sum: (∑l∈s,(traceOrdering c l-T))∈strictlyBelow N c b:=(strictlyBelow N c b).sum_mem each
  have nz:(s.card:ℂ)≠0:=by exact_mod_cast (Finset.card_pos.mpr (shuffle_nonempty a b)).ne'
  have same:symmetricCurrent N c a b-T=(s.card:ℂ)⁻¹ • ∑l∈s,(traceOrdering c l-T):=by
    change (s.card:ℂ)⁻¹ • (∑l∈s,traceOrdering c l)-T=(s.card:ℂ)⁻¹ • _
    rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ,smul_sub,smul_smul,
      inv_mul_cancel₀ nz,one_smul]
  change symmetricCurrent N c a b-T∈_
  rw [same];exact (strictlyBelow N c b).smul_mem _ sum

#print axioms symmetrized_is_physical
#print axioms symmetrized_leading_symbol
end AdS4CFT3.M2CherednikPBW
