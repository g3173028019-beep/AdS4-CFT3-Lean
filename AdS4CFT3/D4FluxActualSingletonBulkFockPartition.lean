import AdS4CFT3.D4FluxActualProtectedFockDictionary
import AdS4CFT3.D4FluxKKTraceFluxScalarMixing

/-! # Singleton versus propagating light KK letters in the stable dictionary

The checked physical local light scalar branch has positive
kinetic norm only at degree n≥2. The actual positive holomorphic
Fock labels include degree-one letters exactly at level k=1,
with four flavor choices. Partition every stable Cartan label
into a multiset of degree-one letters and a multiset of degree≥2
letters. The partition and union are inverse, preserving total
weight exactly. At k≥2 the singleton multiset is necessarily
empty, so every positive particle label is compatible with the
light scalar branch kinetic range. At k=1 the degree-one letters
are not counted as propagating light bulk scalars. This is a
classical protected counting comparison with the standard local
KK mass equations, not a claim of dynamical quantum factorization.
-/
noncomputable section
namespace AdS4CFT3.D4FluxActualSingletonBulkFockPartition
open D4FluxActualProtectedFockDictionary (StableFock)
open D4FluxActualResidualHomogeneousOrbitLabels (RowAlphabet)
open D4FluxActualResidualOccupancyLabels (weightHom)
open D4FluxActualHolomorphicFiniteRankStability (emptyRow empty_weight row_nonempty_positive nonempty_weight_ge)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxKKTraceFluxScalarMixing (kinetic active ms dimensions)
variable (k J:ℕ)
abbrev R:=RowAlphabet k (k*J)
def singletonPart (s:Multiset (R k J)):Multiset (R k J):=
  s.filter (fun r=>weight r.val=1)
def bulkPart (s:Multiset (R k J)):Multiset (R k J):=
  s.filter (fun r=>2≤weight r.val)
theorem positive_partition (s:Multiset (R k J)) (H:emptyRow k (k*J)∉s):
    singletonPart k J s+bulkPart k J s=s:=by
  rw [singletonPart,bulkPart]
  have E:s.filter (fun r:R k J=>2≤weight r.val)=s.filter (fun r=>¬weight r.val=1):=by
    apply Multiset.filter_congr
    intro r hr
    have P:0<weight r.val:=row_nonempty_positive k (k*J) r (fun h=>H (h ▸ hr))
    omega
  rw [E,Multiset.filter_add_not]
theorem singleton_letters (s:Multiset (R k J)) (r:R k J) (H:r∈singletonPart k J s):
    weight r.val=1:=(Multiset.mem_filter.mp H).2
theorem bulk_letters (s:Multiset (R k J)) (r:R k J) (H:r∈bulkPart k J s):
    2≤weight r.val:=(Multiset.mem_filter.mp H).2
theorem singleton_weight (s:Multiset (R k J)) (H:∀r∈s,weight r.val=1):
    weightHom k (k*J) s=s.card:=by
  induction s using Multiset.induction_on with
  | empty=>simp
  | cons a s IH=>
    have K:∀r∈s,weight r.val=1:=fun r hr=>H r (by simp [hr])
    have W:weight a.val=1:=H a (by simp)
    change (Multiset.map (fun r=>weight r.val) (a::ₘs)).sum=(a::ₘs).card
    rw [Multiset.map_cons,Multiset.sum_cons,W,Multiset.card_cons]
    change 1+weightHom k (k*J) s=s.card+1
    rw [IH K]
    omega
abbrev SplitFock:={x:Multiset (R k J)×Multiset (R k J)//
  (∀r∈x.1,weight r.val=1) ∧ (∀r∈x.2,2≤weight r.val) ∧
    x.1.card+weightHom k (k*J) x.2=k*J}
def split (s:StableFock k J):SplitFock k J:=by
  let a:=singletonPart k J s.val
  let b:=bulkPart k J s.val
  have A:∀r∈a,weight r.val=1:=singleton_letters k J _
  have B:∀r∈b,2≤weight r.val:=bulk_letters k J _
  have W:=congrArg (weightHom k (k*J)) (positive_partition k J s.val s.property.1)
  change weightHom k (k*J) (a+b)=weightHom k (k*J) s.val at W
  rw [map_add,singleton_weight k J a A,s.property.2] at W
  exact ⟨(a,b),A,B,W⟩
def join (x:SplitFock k J):StableFock k J:=by
  refine ⟨x.val.1+x.val.2,?_,?_⟩
  · intro H
    rcases Multiset.mem_add.mp H with P|P
    · have E:=x.property.1 _ P
      rw [empty_weight] at E
      omega
    · have E:=x.property.2.1 _ P
      rw [empty_weight] at E
      omega
  · rw [map_add,singleton_weight k J _ x.property.1]
    exact x.property.2.2
theorem join_split (s:StableFock k J):join k J (split k J s)=s:=
  Subtype.ext (positive_partition k J s.val s.property.1)
theorem split_join (x:SplitFock k J):split k J (join k J x)=x:=by
  apply Subtype.ext
  apply Prod.ext
  · change singletonPart k J (x.val.1+x.val.2)=x.val.1
    rw [singletonPart,Multiset.filter_add]
    have A:x.val.1.filter (fun r=>weight r.val=1)=x.val.1:=
      Multiset.filter_eq_self.mpr x.property.1
    have B:x.val.2.filter (fun r=>weight r.val=1)=0:=by
      apply Multiset.filter_eq_nil.mpr
      intro r hr
      have E:=x.property.2.1 r hr
      omega
    rw [A,B,add_zero]
  · change bulkPart k J (x.val.1+x.val.2)=x.val.2
    rw [bulkPart,Multiset.filter_add]
    have A:x.val.1.filter (fun r=>2≤weight r.val)=0:=by
      apply Multiset.filter_eq_nil.mpr
      intro r hr
      have E:=x.property.1 r hr
      omega
    have B:x.val.2.filter (fun r=>2≤weight r.val)=x.val.2:=
      Multiset.filter_eq_self.mpr x.property.2.1
    rw [A,B,zero_add]
def singleton_bulk_equiv:StableFock k J≃SplitFock k J where
  toFun:=split k J
  invFun:=join k J
  left_inv:=join_split k J
  right_inv:=split_join k J
theorem singleton_absent (hk:2≤k) (x:SplitFock k J):x.val.1=0:=by
  apply Multiset.eq_zero_iff_forall_notMem.mpr
  intro r hr
  have E:=x.property.1 r hr
  obtain ⟨m,H⟩:=r.property.1
  have M:1≤m:=by
    by_contra! Z
    have T:m=0:=by omega
    rw [E,T,mul_zero] at H
    omega
  have I:=Nat.mul_le_mul_left k M
  rw [←H,E] at I
  simp at I
  omega
theorem bulk_physical_active (x:SplitFock k J) (r:R k J) (hr:r∈x.val.2):
    0<kinetic (weight r.val):=
  (active _).mpr (x.property.2.1 r hr)
theorem singleton_physical_inactive (x:SplitFock k J) (r:R k J) (hr:r∈x.val.1):
    ¬0<kinetic (weight r.val):=by
  rw [active,x.property.1 r hr]
  decide
theorem bulk_light_BPS_mass (x:SplitFock k J) (r:R k J) (_hr:r∈x.val.2):
    let Δ:ℝ:=(weight r.val:ℝ)/2
    Δ*(Δ-3)=ms (weight r.val)/4:=by
  dsimp
  exact ((dimensions (weight r.val) ((weight r.val:ℝ)/2)).1).mpr (Or.inl rfl)
end AdS4CFT3.D4FluxActualSingletonBulkFockPartition
#print axioms AdS4CFT3.D4FluxActualSingletonBulkFockPartition.singleton_bulk_equiv
#print axioms AdS4CFT3.D4FluxActualSingletonBulkFockPartition.bulk_physical_active
