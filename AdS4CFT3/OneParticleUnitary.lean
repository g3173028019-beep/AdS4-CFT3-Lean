import AdS4CFT3.HilbertPackets

/-! # Unitary equivalence of the completed free scalar one-particle sectors
The target is independently specified as the closed span of ordinary
square-summable global-radial labels with physical round-sphere harmonic
profiles. It is not defined as the image of the CFT map. -/
namespace AdS4CFT3.OneParticleUnitary
open MvPolynomial CartesianHarmonics BoundaryFischer BallEquation FullGram GramPositivity
open HilbertPackets RadialNormDictionary SphereHilbertCasimir MeasureTheory Set
open scoped BigOperators
noncomputable section

def elementary : Set Ambient := {w | ∃ k : Key,∃ p : CPoly,
    p.IsHomogeneous k.1 ∧ lap p=0 ∧ w=lp.single 2 k (vector p)}
def finiteBulk : Submodule ℂ Ambient := Submodule.span ℂ elementary
abbrev bulkSpace := finiteBulk.topologicalClosure

theorem pack_mem (d : Dimension) (f : sectors) : pack d.val f.val∈finiteBulk := by
  rw [pack_formula];apply Submodule.sum_mem
  intro k hk
  rw [lp.single_smul]
  exact finiteBulk.smul_mem _ (Submodule.subset_span ⟨k,f.val k,(f.property k).1,(f.property k).2,rfl⟩)

theorem atom_in_range (d : Dimension) (k : Key) (p : CPoly) (hp : p.IsHomogeneous k.1) (hz : lap p=0) :
    lp.single 2 k (vector p)∈LinearMap.range (bulkMap d) := by
  let A : ℂ := scale d.val k
  have hA : A≠0 := by dsimp only [A];exact_mod_cast (scale_pos d.property k).ne'
  let Q : CPoly := C A⁻¹*p
  have hQ : Q.IsHomogeneous k.1 := hp.C_mul _
  have hZ : lap Q=0 := by dsimp only [Q];rw [lap_C,hz,mul_zero]
  let f : Coef := Finsupp.single k Q
  have hmem : f∈sectors := by
    intro j
    by_cases h : j=k
    · subst j;simpa [f] using And.intro hQ hZ
    · simp only [f,Finsupp.single_eq_of_ne h]
      exact ⟨isHomogeneous_zero _ _ _,by simp [lap,AngularCasimir.flatLaplacian]⟩
  let v : sectors := ⟨f,hmem⟩
  let b : Boundary d := synthL v
  have he : unpack d b=v := (synthEquiv d.property).symm_apply_apply v
  refine ⟨b,?_⟩
  change pack d.val (unpack d b).val=_
  rw [he]
  change pack d.val (Finsupp.single k Q)=_
  have hh : (scale d.val k:ℂ) • vector Q = vector p := by
    change A • vector (C A⁻¹*p)=_
    rw [C_mul',map_smul,smul_smul,mul_inv_cancel₀ hA,one_smul]
  rw [pack_single,hh]

/-- Surjectivity already holds on all finite physical packets. -/
theorem exact_range (d : Dimension) : LinearMap.range (bulkMap d)=finiteBulk := by
  apply le_antisymm
  · rintro _ ⟨p,rfl⟩;exact pack_mem d (unpack d p)
  · apply Submodule.span_le.mpr
    rintro _ ⟨k,p,hp,hz,rfl⟩
    exact atom_in_range d k p hp hz

def into (d : Dimension) : Boundary d →ₗᵢ[ℂ] bulkSpace where
  toLinearMap := (bulkMap d).codRestrict bulkSpace (fun p=>finiteBulk.le_topologicalClosure (by
    rw [←exact_range d];exact LinearMap.mem_range_self _ p))
  norm_map' := norm_preserved d

theorem dense (d : Dimension) : DenseRange (into d) := by
  have h : DenseRange (Set.inclusion (s:=(finiteBulk:Set Ambient)) (t:=(bulkSpace:Set Ambient))
      finiteBulk.le_topologicalClosure) :=
    (denseRange_inclusion_iff _).mpr (by rw [Submodule.topologicalClosure_coe])
  apply h.mono
  rintro _ ⟨v,rfl⟩
  have hr : v.val∈LinearMap.range (bulkMap d) := by rw [exact_range d];exact v.property
  obtain ⟨p,hp⟩ := hr
  exact ⟨p,Subtype.ext hp⟩

def extension (d : Dimension) : UniformSpace.Completion (Boundary d) →ₗᵢ[ℂ] bulkSpace :=
  (into d).fromCompletion

theorem surjective (d : Dimension) : Function.Surjective (extension d) := by
  have hd : DenseRange (extension d) := by
    apply (dense d).mono
    rintro _ ⟨p,rfl⟩
    exact ⟨(p:UniformSpace.Completion (Boundary d)),(into d).fromCompletion_apply_coe p⟩
  have hc : IsClosed (Set.range (extension d)) := (extension d).isometry.isClosedEmbedding.isClosed_range
  intro y
  have hy : y∈closure (Set.range (extension d)) := hd y
  rw [hc.closure_eq] at hy
  exact hy

/-- An actual complex unitary (surjective linear isometry), not an
axiom, count of basis vectors, or formal pairing only. The statement
is for the chosen normalizable global free-scalar tower Δ>1/2. -/
def unitary (d : Dimension) : UniformSpace.Completion (Boundary d) ≃ₗᵢ[ℂ] bulkSpace :=
  LinearIsometryEquiv.ofSurjective (extension d) (surjective d)

theorem unitary_on_polynomial (d : Dimension) (p : Boundary d) :
    ((unitary d (p:UniformSpace.Completion (Boundary d)) : bulkSpace):Ambient)=bulkMap d p := by
  change ((extension d (p:UniformSpace.Completion (Boundary d)) : bulkSpace):Ambient)=_
  rw [extension,LinearIsometry.fromCompletion_apply_coe];rfl

#print axioms unitary
#print axioms unitary_on_polynomial
end
end AdS4CFT3.OneParticleUnitary

