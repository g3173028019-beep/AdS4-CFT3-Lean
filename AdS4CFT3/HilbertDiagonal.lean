import AdS4CFT3.DiagonalHamiltonian

/-! Transport the maximal real diagonal operator through an arbitrary
Hilbert basis to an actual physical Hilbert space. The domain is exactly
the eigenvalue-weighted square-summability condition. -/
namespace AdS4CFT3.HilbertDiagonal
open scoped ENNReal Topology LinearPMap
open Filter Set
noncomputable section

variable {ι 𝕜 E : Type*} [DecidableEq ι] [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

open DiagonalHamiltonian.Generic

def operator (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) : E →ₗ.[𝕜] E where
  domain := (diag (𝕜 := 𝕜) lam).domain.comap b.repr.toLinearEquiv.toLinearMap
  toFun :=
    { toFun := fun x => b.repr.symm (diag (𝕜 := 𝕜) lam ⟨b.repr x.val,x.property⟩)
      map_add' := by
        intro x y
        apply b.repr.injective
        simp only [LinearIsometryEquiv.apply_symm_apply, map_add]
        ext i
        simp only [lp.coeFn_add, Pi.add_apply, diag_apply, Submodule.coe_add, map_add]
        ring
      map_smul' := by
        intro c x
        apply b.repr.injective
        simp only [LinearIsometryEquiv.apply_symm_apply, map_smul]
        ext i
        simp only [lp.coeFn_smul, Pi.smul_apply, diag_apply, Submodule.coe_smul, map_smul, RingHom.id_apply,smul_eq_mul]
        ring }

theorem mem_operator_domain (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) (x : E) :
    x ∈ (operator b lam).domain ↔
      Memℓp (fun i => (lam i : 𝕜)*b.repr x i) 2 := Iff.rfl

theorem repr_operator (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ)
    (x : (operator b lam).domain) (i : ι) :
    b.repr (operator b lam x) i = (lam i : 𝕜)*b.repr x.val i := by
  change b.repr (b.repr.symm (diag (𝕜 := 𝕜) lam ⟨b.repr x.val,x.property⟩)) i = _
  rw [LinearIsometryEquiv.apply_symm_apply,diag_apply]

theorem dense_operator_domain (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) :
    Dense ((operator b lam).domain : Set E) := by
  change Dense (b.repr ⁻¹' ((diag (𝕜 := 𝕜) lam).domain : Set _))
  exact (dense_domain (𝕜 := 𝕜) lam).preimage b.repr.toHomeomorph.isOpenMap

theorem vector_mem (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) (i : ι) :
    b i ∈ (operator b lam).domain := by
  change b.repr (b i) ∈ (diag (𝕜 := 𝕜) lam).domain
  rw [b.repr_self]
  exact single_mem (𝕜 := 𝕜) lam i 1

theorem vector_eigen (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) (i : ι) :
    operator b lam ⟨b i,vector_mem b lam i⟩ = (lam i : 𝕜) • b i := by
  apply b.repr.injective
  ext j
  rw [repr_operator,map_smul,b.repr_self]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  by_cases h : j=i
  · subst j; simp
  · simp [lp.single_apply,h,Ne.symm h]

theorem formal_self_adjoint (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) :
    (operator b lam).IsFormalAdjoint (operator b lam) := by
  intro x y
  rw [← b.repr.inner_map_map, ← b.repr.inner_map_map]
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  congr 1
  funext i
  rw [repr_operator,repr_operator]
  simp [RCLike.inner_apply,map_mul,RCLike.conj_ofReal,mul_comm,mul_left_comm,mul_assoc]

theorem adjoint_repr (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ)
    (y : (operator b lam)†.domain) (i : ι) :
    b.repr ((operator b lam)† y) i = (lam i : 𝕜)*b.repr y.val i := by
  let x : (operator b lam).domain := ⟨b i,vector_mem b lam i⟩
  have h := (LinearPMap.adjoint_isFormalAdjoint (dense_operator_domain b lam)) y x
  change inner 𝕜 ((operator b lam)† y) (b i) =
    inner 𝕜 y.val (operator b lam ⟨b i,vector_mem b lam i⟩) at h
  rw [vector_eigen,← b.repr.inner_map_map,← b.repr.inner_map_map,map_smul,b.repr_self,
    lp.inner_single_right,inner_smul_right,lp.inner_single_right] at h
  have hc := congrArg (star : 𝕜 → 𝕜) h
  simpa [RCLike.inner_apply,map_mul,RCLike.conj_ofReal,mul_comm] using hc

theorem operator_selfAdjoint (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) :
    IsSelfAdjoint (operator b lam) := by
  have h₁ : operator b lam ≤ (operator b lam)† :=
    (formal_self_adjoint b lam).le_adjoint (dense_operator_domain b lam)
  have h₂ : (operator b lam)† ≤ operator b lam := by
    refine ⟨?_,?_⟩
    · intro y hy
      rw [mem_operator_domain]
      convert (b.repr ((operator b lam)† ⟨y,hy⟩)).memℓp using 1
      funext i
      exact (adjoint_repr b lam ⟨y,hy⟩ i).symm
    · intro y z hyz
      apply b.repr.injective
      ext i
      rw [adjoint_repr,repr_operator]
      rw [hyz]
  change (operator b lam)† = operator b lam
  exact le_antisymm h₂ h₁


/-- Graph norm core: finite sums of eigenbasis vectors approximate
both a domain vector and its operator image. -/
theorem eigen_graph_core (b : HilbertBasis ι 𝕜 E) (lam : ι → ℝ) :
    (operator b lam).graph = (Submodule.span 𝕜 (Set.range (fun i =>
      (b i, (lam i : 𝕜) • b i)))).topologicalClosure := by
  let S := Submodule.span 𝕜 (Set.range (fun i => (b i,(lam i : 𝕜) • b i)))
  have hS : S ≤ (operator b lam).graph := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (b i,(lam i : 𝕜) • b i) ∈ (operator b lam).graph
    rw [← vector_eigen b lam i]
    exact (operator b lam).mem_graph ⟨b i,vector_mem b lam i⟩
  change (operator b lam).graph = S.topologicalClosure
  apply le_antisymm
  · intro z hz
    obtain ⟨x,rfl⟩ := (LinearPMap.mem_graph_iff' _).1 hz
    have h1 := b.hasSum_repr x.val
    have h2 := b.hasSum_repr (operator b lam x)
    have hsum : HasSum (fun i => b.repr x.val i • (b i,(lam i : 𝕜) • b i))
        (x.val,operator b lam x) := by
      have h := h1.prodMk h2
      convert h using 1
      funext i
      rw [repr_operator]
      simp [smul_smul,mul_comm]
    change (x.val, operator b lam x) ∈ closure (S : Set (E×E))
    apply isClosed_closure.mem_of_tendsto hsum
    filter_upwards [] with s
    apply subset_closure
    apply Submodule.sum_mem
    intro i _
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))
  · exact Submodule.topologicalClosure_minimal _ hS
      (operator_selfAdjoint b lam).isClosed

end
end AdS4CFT3.HilbertDiagonal
#print axioms AdS4CFT3.HilbertDiagonal.operator_selfAdjoint

#print axioms AdS4CFT3.HilbertDiagonal.eigen_graph_core
