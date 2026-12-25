import AdS4CFT3.D4FluxActualTensorPhysicalLensRank

/-! # Explicit five shifted scalar residue coefficients of the true TT rank

The eight actual null covectors have four weights +1 and
four −1. Their unordered symmetric pairs have 10,16,10
weights +2,0,−2. These finite counts use the same actual
upper-pair coordinates as the verified rank-nullity sequence.
Thus the TT quotient multiplicity is expressed with three
shifted degree-ℓ scalar ranks and two shifted vector-degree
scalar ranks on either side, rather than a table of SO(8)
branchings or formal character labels.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorChargedRankFormula
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualNullCoframeTransform (weight)
open D4FluxActualOrderedPairLinearAlgebra (Upper)
open D4FluxActualTensorHaarLensSpectrum (lens)
open D4FluxActualTensorChargedRankSequence (hs)
open D4FluxActualTensorPhysicalLensRank (exact_lens_rank)
local instance :Fintype (Upper Axis):=inferInstanceAs (Fintype {p:Axis×Axis//p.1≤p.2})
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false

theorem weight_values (i:Axis):weight i=1∨weight i= -1:=by unfold weight;split_ifs <;>simp
theorem pair_weights (p:Upper Axis):weight p.1.1+weight p.1.2=2∨
    weight p.1.1+weight p.1.2=0∨weight p.1.1+weight p.1.2= -2:=by
  rcases weight_values p.1.1 with h|h <;>rcases weight_values p.1.2 with g|g <;>simp [h,g]

def vCount (q:ℤ):ℕ:=(Finset.univ.filter (fun i:Axis=>weight i=q)).card
def tCount (q:ℤ):ℕ:=(Finset.univ.filter (fun p:Upper Axis=>weight p.1.1+weight p.1.2=q)).card
theorem vCounts:vCount 1=4∧vCount (-1)=4:=by decide
theorem tCounts:tCount 2=10∧tCount 0=16∧tCount (-2)=10:=by decide
theorem vSum (f:ℤ→ℕ):(∑i:Axis,f (weight i))=4*f 1+4*f (-1):=by
  have E (i:Axis):f (weight i)=
      (if weight i=1 then f 1 else 0)+(if weight i= -1 then f (-1) else 0):=by
    rcases weight_values i with h|h <;>simp [h]
  simp_rw [E]
  -- The rewrite target is pointwise, so split the finite sum
  -- into the two genuine disjoint axis subsets.
  rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change vCount 1*f 1+vCount (-1)*f (-1)=_
  rw [vCounts.1,vCounts.2]
theorem tSum (f:ℤ→ℕ):(∑p:Upper Axis,f (weight p.1.1+weight p.1.2))=
    10*f 2+16*f 0+10*f (-2):=by
  have E (p:Upper Axis):f (weight p.1.1+weight p.1.2)=
      (if weight p.1.1+weight p.1.2=2 then f 2 else 0)+
      (if weight p.1.1+weight p.1.2=0 then f 0 else 0)+
      (if weight p.1.1+weight p.1.2= -2 then f (-2) else 0):=by
    rcases pair_weights p with h|h|h <;>simp [h]
  simp_rw [E]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  change tCount 2*f 2+tCount 0*f 0+tCount (-2)*f (-2)=_
  rw [tCounts.1,tCounts.2.1,tCounts.2.2]

theorem explicit_TT_lens_rank (n:ℕ) {k:ℕ} (hk:0<k) (m:ℤ):
    Module.finrank ℂ (lens (n+2) k m)+
      4*hs (n+1) k (m-1)+4*hs (n+1) k (m+1)+
      4*hs (n+3) k (m-1)+4*hs (n+3) k (m+1)=
      10*hs (n+2) k (m-2)+16*hs (n+2) k m+10*hs (n+2) k (m+2):=by
  have E:=exact_lens_rank n hk m
  rw [vSum (fun q=>hs (n+1) k (m-q)),vSum (fun q=>hs (n+3) k (m-q))] at E
  erw [tSum (fun q=>hs (n+2) k (m-q))] at E
  simp only [sub_neg_eq_add,sub_zero] at E
  omega
end AdS4CFT3.D4FluxActualTensorChargedRankFormula
#print axioms AdS4CFT3.D4FluxActualTensorChargedRankFormula.explicit_TT_lens_rank
