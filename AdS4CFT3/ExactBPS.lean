import AdS4CFT3.RayCartanCovariance
/-! Exact one-third and one-half shortening for the Cartan-covariant
unitary scalar highest-weight ray at generic lens level k>2. The proof
also rules out all cancellations involving nonsaturating odd directions. -/
noncomputable section
namespace AdS4CFT3.ExactBPS
open FlavorCartans SuperchargeBasis BPSSquares UnitaryBPS Orthosymplectic
open InternalKillingBracket ProtectedFractions RayCartanCovariance Module
variable {V:Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def chargeBasis (k:ℕ) (hk:2<k) : Basis Idx ℝ (Odd (Label k 0)) :=
  Basis.mk (independent k) (complete k hk).ge

@[simp] theorem b_apply (k:ℕ) (hk:2<k) (i:Idx) : chargeBasis k hk i=member k i := Basis.mk_apply _ _ _

theorem kernel_eq_of_orthogonal (k p q:ℕ) (hk:2<k) (hd:0<p+q) (π:Core (Label k 0) V) (v:V) (hv:v≠0)
    (hw:Weights k p q π v (((p:ℝ)+q)/2)) (ortho:∀ i j:Idx,i≠j → inner ℝ (π.odd (member k i) v) (π.odd (member k j) v)=0) :
    LinearMap.ker (evaluation k π v)=killSpan k p q := by
  apply le_antisymm _ (killSpan_le k p q hd π v hv hw)
  intro Q hQ
  let coeff:=((chargeBasis k hk).repr Q)
  have ex : ∑ i,coeff i • member k i=Q := by simpa using (chargeBasis k hk).sum_repr Q
  have hs: (∑ i,coeff i • π.odd (member k i) v)=0 := by
    have he := congrArg (evaluation k π v) ex
    rw [show evaluation k π v Q=0 from hQ] at he
    simpa only [map_sum,map_smul,evaluation,LinearMap.coe_mk,AddHom.coe_mk] using he
  have zero_coeff (i:Idx) (hi:i∉selected p q) : coeff i=0 := by
    have y:π.odd (member k i) v≠0:=fun h=>hi ((kills_iff k p q hd π v hv hw i).mp h)
    have eq:=congrArg (fun z=>inner ℝ (π.odd (member k i) v) z) hs
    simp only [inner_sum,real_inner_smul_right,inner_zero_right] at eq
    rw [Finset.sum_eq_single i] at eq
    · rw [real_inner_self_eq_norm_sq] at eq
      exact (mul_eq_zero.mp eq).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr y))
    · intro j _ hji;have h:=ortho i j (Ne.symm hji)
      change inner ℝ (π.odd (member k i) v) (π.odd (member k j) v)=0 at h
      rw [h,mul_zero]
    · simp
  rw [←ex];apply Submodule.sum_mem;intro i _
  by_cases hi:i∈selected p q
  · apply Submodule.smul_mem;exact Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
  · rw [zero_coeff i hi,zero_smul];exact Submodule.zero_mem _

theorem kernel_eq (k p q:ℕ) (hk:2<k) (hd:0<p+q) (π:Core (Label k 0) V) (v:V) (hv:v≠0)
    (hw:Weights k p q π v (((p:ℝ)+q)/2)) (C:Compact k π v) :
    LinearMap.ker (evaluation k π v)=killSpan k p q :=
  kernel_eq_of_orthogonal k p q hk hd π v hv hw (orthogonal_images C)

/-- The full annihilator in the verified 24-real-dimensional bulk odd
space has dimension exactly eight for genuinely mixed weights and
twelve for the two pure edges, not merely at least this large. -/
theorem exact_shortening (k p q:ℕ) (hk:2<k) (hd:0<p+q) (π:Core (Label k 0) V) (v:V) (hv:v≠0)
    (hw:Weights k p q π v (((p:ℝ)+q)/2)) (C:Compact k π v) :
    Module.finrank ℝ (LinearMap.ker (evaluation k π v))=(if p=0∨q=0 then 12 else 8) ∧
    Module.finrank ℝ (LinearMap.range (evaluation k π v))=(if p=0∨q=0 then 12 else 16) := by
  have hn:Module.finrank ℝ (Odd (Label k 0))=24:=by
    rw [Module.finrank_eq_card_basis (chargeBasis k hk)];decide
  have he:Module.finrank ℝ (LinearMap.ker (evaluation k π v))=(if p=0∨q=0 then 12 else 8) := by
    rw [kernel_eq k p q hk hd π v hv hw C,killSpan_rank k p q hd]
  refine ⟨he,?_⟩;have h:=(evaluation k π v).finrank_range_add_finrank_ker
  rw [he,hn] at h;split_ifs at h ⊢ <;> omega

end AdS4CFT3.ExactBPS
#print axioms AdS4CFT3.ExactBPS.exact_shortening
