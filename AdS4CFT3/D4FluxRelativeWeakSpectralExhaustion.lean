import AdS4CFT3.D4FluxWeakSpectralExhaustion

/-! # Relative closed-span weak spectral exhaustion

The already proved dense-eigenspace argument extends to the
physical closed subspace of a larger ambient Hilbert space:
the finite eigenlayers span exactly that subspace, not the
entire unconstrained componentwise space. Orthogonal projection
onto the relevant finite layer stays physical. No limit of
unbounded differential operators is required. This reusable
result will apply to all of the actual weak tangential
coexact exterior-grade spaces and their finite cyclic sectors. -/
noncomputable section
namespace AdS4CFT3.D4FluxRelativeWeakSpectralExhaustion
open scoped InnerProductSpace
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I:Type*} (B:I→Submodule ℂ H) (e:I→ℝ)
open D4FluxWeakSpectralExhaustion (weak orthogonal_of_wrong)

theorem relative_annihilator (S:Submodule ℂ H) (hd:(⨆i,B i).topologicalClosure=S)
    {u:H} (hu:u∈S) (h:∀i,∀v∈B i,inner ℂ v u=0):u=0:=by
  let T:Submodule ℂ H:=(ℂ∙u)ᗮ
  have Bsub:(⨆i,B i) ≤ T:=by
    apply iSup_le
    intro i v hv
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mpr (h i v hv)
  have E:(⨆i,B i).topologicalClosure ≤ T:=Submodule.topologicalClosure_minimal _ Bsub (Submodule.isClosed_orthogonal _)
  rw [hd] at E
  exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal_singleton_iff_inner_left).mp (E hu))
theorem into_physical (S:Submodule ℂ H) (hd:(⨆i,B i).topologicalClosure=S) (i:I):B i ≤ S:=by
  rw [←hd]
  exact (le_iSup B i).trans (Submodule.le_topologicalClosure _)
theorem wrong_frequency (S:Submodule ℂ H) (hd:(⨆i,B i).topologicalClosure=S)
    (lam:ℝ) (u:H) (hu:u∈S) (h:weak B e lam u) (H:∀i,lam≠e i):u=0:=
  relative_annihilator B S hd hu (fun i v hv=>orthogonal_of_wrong B e lam u h i (H i) v hv)
theorem exact_layer [∀i,FiniteDimensional ℂ (B i)]
    (S:Submodule ℂ H) (hd:(⨆i,B i).topologicalClosure=S) (he:Function.Injective e)
    (symm:∀i,∀v∈B i,weak B e (e i) v) (i:I) (u:H) (hu:u∈S)
    (h:weak B e (e i) u):u∈B i:=by
  let q:B i:=(B i).orthogonalProjectionOnto u
  have Q:(q:H)∈B i:=q.2
  have Hq:(q:H)∈S:=into_physical B S hd i Q
  have E:(u-(q:H))∈(B i)ᗮ:=Submodule.sub_starProjection_mem_orthogonal (K:=B i) u
  have Z:u-(q:H)=0:=by
    apply relative_annihilator B S hd (S.sub_mem hu Hq)
    intro j v hv
    by_cases hj:j=i
    · subst j;exact Submodule.inner_right_of_mem_orthogonal hv E
    · have neq:e i≠e j:=fun h=>hj (he h).symm
      have z1:=orthogonal_of_wrong B e (e i) u h j neq v hv
      have z2:=orthogonal_of_wrong B e (e i) (q:H) (symm i _ Q) j neq v hv
      rw [inner_sub_right,z1,z2,sub_zero]
  rw [sub_eq_zero] at Z
  rw [Z]
  exact Q
theorem exhausted [∀i,FiniteDimensional ℂ (B i)]
    (S:Submodule ℂ H) (hd:(⨆i,B i).topologicalClosure=S) (he:Function.Injective e)
    (symm:∀i,∀v∈B i,weak B e (e i) v)
    (lam:ℝ) (u:H) (hu:u∈S) (h:weak B e lam u) (hne:u≠0):
    ∃i,lam=e i∧u∈B i:=by
  by_cases E:∃i,lam=e i
  · obtain ⟨i,hi⟩:=E
    exact ⟨i,hi,exact_layer B e S hd he symm i u hu (hi ▸ h)⟩
  · exact False.elim (hne (wrong_frequency B e S hd lam u hu h (fun i hi=>E ⟨i,hi⟩)))
end D4FluxRelativeWeakSpectralExhaustion
#print axioms AdS4CFT3.D4FluxRelativeWeakSpectralExhaustion.exhausted
