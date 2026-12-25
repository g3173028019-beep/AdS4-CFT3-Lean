import AdS4CFT3.D4FluxActualProtectedAngularLetterBridge

/-! # Actual finite-N protected operator basis labels as true angular collections

The checked exact finite-N classical row Fock labels,
now transported through the direct genuine full-Hopf angular
basis letter equivalence, give collections of actual lens
harmonic basis labels of total matter degree kJ and at most
N positive letters. The correspondence is bijective, hence
the finite-N protected invariant ring dimension equals
the cardinality of these angular collections. The sum of
the individual BPS light conformal dimensions is kJ/2;
at k≥2 every individual letter is kinetically active.
This is a protected classical label/counting and angular
mass dictionary, not a construction of interacting bulk
multiparticle quantum states. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualProtectedAngularCollectionBridge
open D4FluxActualProtectedKKParticleLabels (Collection Particle particleWeight actual_basis_labels exact_particle_count)
open D4FluxActualProtectedAngularLetterBridge (AngularLetter exact_label_equiv angularLabel boundaryLabel physical_light_letter no_singleton_for_k_ge_two)
open D4FluxActualMultiflavorResidualRing (weight)
open D4FluxActualResidualHomogeneousOrbitLabels (Label)
open D4FluxActualResidualHilbertSpace (sector)
open D4FluxKKTraceFluxScalarMixing (kinetic ms)
variable (k J:ℕ)
def degreeWeight (s:Multiset (AngularLetter k J)):ℕ:=(s.map (fun q=>q.1.val)).sum
abbrev AngularCollection (N:ℕ):={s:Multiset (AngularLetter k J)//degreeWeight k J s=k*J∧s.card≤N}
theorem label_degree (r:Particle k J):(angularLabel k J r).1.val=weight r.val:=rfl
theorem boundary_degree (q:AngularLetter k J):weight (boundaryLabel k J q).val=q.1.val:=by
  change weight (q.2.val:Fin 4→ℕ)=q.1.val
  rw [weight,←Finsupp.degree_eq_sum]
  exact q.2.property
def collectAngular {N:ℕ} (s:Collection k J N):AngularCollection k J N:=
  ⟨s.val.map (angularLabel k J),by
    rw [degreeWeight,Multiset.map_map]
    exact s.property.1,by rw [Multiset.card_map];exact s.property.2⟩
def unpackAngular {N:ℕ} (s:AngularCollection k J N):Collection k J N:=
  ⟨s.val.map (boundaryLabel k J),by
    rw [particleWeight,Multiset.map_map]
    have E:(fun x:AngularLetter k J=>weight (boundaryLabel k J x).val)=(fun x=>x.1.val):=by
      funext x;exact boundary_degree k J x
    rw [Function.comp_def,E]
    exact s.property.1,by rw [Multiset.card_map];exact s.property.2⟩
def collection_equiv (N:ℕ):Collection k J N≃AngularCollection k J N where
  toFun:=collectAngular k J
  invFun:=unpackAngular k J
  left_inv s:=by
    apply Subtype.ext
    change (s.val.map (angularLabel k J)).map (boundaryLabel k J)=s.val
    rw [Multiset.map_map]
    have E:boundaryLabel k J∘angularLabel k J=id:=by
      funext r
      exact (exact_label_equiv k J).left_inv r
    rw [E,Multiset.map_id]
  right_inv s:=by
    apply Subtype.ext
    change (s.val.map (boundaryLabel k J)).map (angularLabel k J)=s.val
    rw [Multiset.map_map]
    have E:angularLabel k J∘boundaryLabel k J=id:=by
      funext r
      exact (exact_label_equiv k J).right_inv r
    rw [E,Multiset.map_id]
def actual_angular_collection_labels (N:ℕ):Label N k (k*J)≃AngularCollection k J N:=
  (actual_basis_labels k J N).trans (collection_equiv k J N)
instance angularFintype (N:ℕ):Fintype (AngularCollection k J N):=
  Fintype.ofEquiv _ (actual_angular_collection_labels k J N)
theorem exact_finite_rank_angular_count (N:ℕ) [NeZero k]:
    Module.finrank ℂ (sector N k (k*J))=Fintype.card (AngularCollection k J N):=by
  rw [exact_particle_count]
  exact Fintype.card_congr (collection_equiv k J N)
def totalDimension {N:ℕ} (s:AngularCollection k J N):ℝ:=
  (s.val.map (fun q=>(q.1.val:ℝ)/2)).sum
theorem total_BPS_dimension {N:ℕ} (s:AngularCollection k J N):
    totalDimension k J s=((k*J:ℕ):ℝ)/2:=by
  have E:(s.val.map (fun q=>(q.1.val:ℝ)/2)).sum=(degreeWeight k J s.val:ℝ)/2:=by
    unfold degreeWeight
    induction s.val using Multiset.induction_on with
    | empty=>simp
    | cons q t IH=>simp only [Multiset.map_cons,Multiset.sum_cons,Nat.cast_add,IH];ring
  rw [totalDimension,E,s.property.1]
theorem all_active {N:ℕ} (hk:2≤k) (s:AngularCollection k J N) (q:AngularLetter k J) (_h:q∈s.val):
    0 < kinetic q.1.val:=no_singleton_for_k_ge_two k J hk q
end AdS4CFT3.D4FluxActualProtectedAngularCollectionBridge
#print axioms AdS4CFT3.D4FluxActualProtectedAngularCollectionBridge.exact_finite_rank_angular_count
#print axioms AdS4CFT3.D4FluxActualProtectedAngularCollectionBridge.total_BPS_dimension
