import AdS4CFT3.ScalarUnitarity

/-! # CFT₃ spin-one and spin-two unitarity and primary conservation

On the same common positive radial-quantization domain as the scalar result,
the conformal commutators give the norm of the divergence. Only the primary
weights and the ordinary vector or symmetric-traceless rotation law are
inputs. No prior conservation equation, relative polarization normalization,
uniqueness of a current, or stress-tensor existence is assumed.
-/
noncomputable section
namespace AdS4CFT3.CFT.Radial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def divergence (A : Action H) (v : Fin 3 → H) : H := ∑ i, A.P i (v i)

/-- Abstract common calculation: only the contracted rotation action is
    needed to commute K through a divergence of primaries. -/
lemma k_divergence {A : Action H} {v : Fin 3 → H} {dim rot : ℝ}
    (hK : ∀ i j, A.K i (v j) = 0) (hD : ∀ i, A.D (v i)=(dim:ℂ) • v i)
    (hM : ∀ i, (∑ j, A.M i j (v j)) = (rot:ℂ) • v i) (i : Fin 3) :
    A.K i (divergence A v) = ((2*(dim-rot):ℝ):ℂ) • v i := by
  simp only [divergence,map_sum,A.KP,hK,map_zero,zero_add,Finset.sum_sub_distrib]
  rw [← Finset.smul_sum,hM]
  simp [hD]
  module

/-- No orthogonality between components is needed: K=P† identifies the one
    remaining contraction with a sum of actual diagonal norms. -/
lemma divergence_norm {A : Action H} {v : Fin 3 → H} {b : ℝ}
    (hk : ∀ i, A.K i (divergence A v) = (b:ℂ) • v i) :
    ‖divergence A v‖^2 = b * ∑ i, ‖v i‖^2 := by
  have he : inner ℂ (divergence A v) (divergence A v) = (b:ℂ)*∑ i, ((‖v i‖:ℝ):ℂ)^2 := by
    conv_lhs => lhs; unfold divergence
    rw [sum_inner,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [A.adj,hk,inner_smul_right,inner_self_eq_norm_sq_to_K]
    rfl
  have hr := congrArg Complex.re he
  simpa [inner_self_eq_norm_sq_to_K,Fin.sum_univ_three,pow_two,Complex.mul_re] using hr

omit [InnerProductSpace ℂ H] in
lemma norm_sum_pos {v : Fin 3→H} (hn : ∃ i, v i≠0) : 0 < ∑ i, ‖v i‖^2 := by
  obtain ⟨i,hi⟩ := hn
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

lemma divergence_bound_and_null {A : Action H} {v : Fin 3→H} {dim bound : ℝ}
    (hn : ∃ i, v i≠0) (he : ‖divergence A v‖^2 = 2*(dim-bound)*∑ i, ‖v i‖^2) :
    bound≤dim ∧ (divergence A v=0 ↔ dim=bound) := by
  have hn' := norm_sum_pos hn
  have hp : 0≤2*(dim-bound) :=
    nonneg_of_mul_nonneg_left (he ▸ sq_nonneg _) hn'
  constructor
  · linarith
  · constructor
    · intro h
      rw [h,norm_zero,zero_pow (by norm_num)] at he
      have hh := (mul_eq_zero.mp he.symm).resolve_right hn'.ne'
      linarith
    · intro h
      rw [h,sub_self,mul_zero,zero_mul] at he
      simpa using he

structure VectorPrimary (A : Action H) (v : Fin 3 → H) (dim : ℝ) : Prop where
  K_zero : ∀ i j, A.K i (v j)=0
  D_weight : ∀ i, A.D (v i)=(dim:ℂ) • v i
  rotation : ∀ i j k, A.M i j (v k) =
    (if j=k then v i else 0) - (if i=k then v j else 0)

variable {A : Action H} {v : Fin 3→H} {dim : ℝ}

lemma VectorPrimary.rotation_trace (h : VectorPrimary A v dim) (i : Fin 3) :
    (∑ j, A.M i j (v j)) = (2:ℂ) • v i := by
  simp [h.rotation,Finset.sum_sub_distrib]
  module

theorem VectorPrimary.divergence_norm (h : VectorPrimary A v dim) :
    ‖divergence A v‖^2 = 2*(dim-2)*∑ i, ‖v i‖^2 :=
  Radial.divergence_norm (k_divergence h.K_zero h.D_weight h.rotation_trace)

theorem vector_unitarity_conservation (h : VectorPrimary A v dim) (hn : ∃ i, v i≠0) :
    2≤dim ∧ (divergence A v=0 ↔ dim=2) :=
  divergence_bound_and_null hn h.divergence_norm

/-- A covariant symmetric traceless, spin-two primary in Euclidean three
    dimensions. It is not *assumed* to be a conserved stress tensor. -/
structure SpinTwoPrimary (A : Action H) (T : Fin 3 → Fin 3 → H) (dim : ℝ) : Prop where
  symm : ∀ i j, T i j=T j i
  trace : (∑ i, T i i)=0
  K_zero : ∀ k i j, A.K k (T i j)=0
  D_weight : ∀ i j, A.D (T i j)=(dim:ℂ) • T i j
  rotation : ∀ a b i j, A.M a b (T i j) =
    (if b=i then T a j else 0) - (if a=i then T b j else 0)
    + (if b=j then T i a else 0) - (if a=j then T i b else 0)

variable {T : Fin 3→Fin 3→H}

lemma SpinTwoPrimary.rotation_trace (h : SpinTwoPrimary A T dim) (i j : Fin 3) :
    (∑ k, A.M i k (T k j)) = (3:ℂ) • T i j := by
  by_cases he : i=j
  · subst j
    simp [h.rotation,Finset.sum_sub_distrib,Finset.sum_add_distrib,h.trace]
    module
  · simp [h.rotation,he,Finset.sum_sub_distrib,Finset.sum_add_distrib,h.symm j i]
    module

theorem SpinTwoPrimary.divergence_norm (h : SpinTwoPrimary A T dim) (j : Fin 3) :
    ‖divergence A (fun i => T i j)‖^2 = 2*(dim-3)*∑ i, ‖T i j‖^2 :=
  Radial.divergence_norm (k_divergence (fun i k => h.K_zero i k j)
    (fun i => h.D_weight i j) (fun i => h.rotation_trace i j))

/-- A nonzero spin-two primary has Δ≥3. Its full divergence vanishes iff its
    dimension is exactly three, the kinematic stress-tensor value. -/
theorem spinTwo_unitarity_conservation (h : SpinTwoPrimary A T dim) (hn : ∃ i j, T i j≠0) :
    3≤dim ∧ ((∀ j, divergence A (fun i => T i j)=0) ↔ dim=3) := by
  obtain ⟨i,j,hij⟩ := hn
  obtain ⟨hb,hz⟩ := divergence_bound_and_null (A:=A) (v:=fun k => T k j)
    (⟨i,hij⟩ : ∃ k, T k j≠0) (h.divergence_norm j)
  refine ⟨hb,fun hh => hz.mp (hh j),?_⟩
  intro hd k
  have h' := h.divergence_norm k
  rw [hd,sub_self,mul_zero,zero_mul] at h'
  simpa using h'

end AdS4CFT3.CFT.Radial
