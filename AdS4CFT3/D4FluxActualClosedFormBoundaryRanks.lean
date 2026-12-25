import AdS4CFT3.D4FluxActualFormHarmonicRank
import AdS4CFT3.D4FluxAmbientFormExactFirstOrderSplit

/-! # True joint-form rank boundary data for the all-level recurrence

In polynomial degree zero, true exterior derivative and
codifferential vanish. At strictly positive coefficient degree,
the joint kernel in exterior grade zero or eight vanishes by the
ordinary or dual Cartan formula: radial lowering into impossible
grade −1 or radial raising into impossible grade 9 is zero.
At degree one, the mixed double derivative is zero. This provides
the exact low-degree initial conditions and boundary grades of the
coupled true harmonic-polynomial form dimension recursion. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualClosedFormBoundaryRanks
open D4FluxAmbientFormOscillator D4FluxAmbientFormGradeShift
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualFormHomogeneousShellRank (tensorBasis degree_coeff shell_rank)
open D4FluxActualFormLaplacianSurjectivity (negative_euler_zero)
open D4FluxAmbientDualRadialOscillator (dual_cartan degree_codiff euler_codiff degree_wedge_radial)
open D4FluxAmbientTangentialHarmonicFormLift
open D4FluxAmbientHarmonicFormSpaces
open D4FluxAmbientFormExactDCSplit (dcKernel dcKernel_mem)
open D4FluxAmbientFormExactFirstOrderSplit (splitFirst)
open D4FluxActualFormHarmonicRank (small_harmonic_eq)

theorem impossible_grade_zero {z:ℂ} {T:Form} (h:degree actual T=z • T)
    (hn:z.re < 0∨8 < z.re):T=0:=by
  apply tensorBasis.repr.injective
  ext i
  rw [map_zero,Finsupp.zero_apply]
  by_contra H
  have E:=congrArg (fun x:Form=>tensorBasis.repr x i) h
  change tensorBasis.repr (degree actual T) i=tensorBasis.repr (z • T) i at E
  rw [degree_coeff,map_smul,Finsupp.smul_apply,smul_eq_mul] at E
  have K:=congrArg Complex.re (mul_right_cancel₀ H E)
  simp at K
  have hp:i.2.card≤8:=by
    have C:=Finset.card_le_univ i.2
    simpa using C
  have hpos:0≤(i.2.card:ℝ):=Nat.cast_nonneg _
  have hmax:(i.2.card:ℝ)≤8:=by exact_mod_cast hp
  rcases hn with hn|hn <;>linarith

theorem closed_degree_zero (p:ℕ):
    closedCoclosed actual 0 (p:ℂ)=homogeneous actual 0 (p:ℂ):=by
  apply le_antisymm
  · intro T h
    exact (homogeneous_mem actual _ _ _).mpr ((closed_mem actual _ _ _).mp h).1.1
  · intro T h
    have H:=(homogeneous_mem actual _ _ _).mp h
    apply (closed_mem actual _ _ _).mpr
    refine ⟨⟨H,?_⟩,?_⟩
    · apply negative_euler_zero (z:=(-1:ℂ)) _ (by norm_num)
      rw [euler_exterior,H.1,map_smul,zero_smul,zero_sub]
      module
    · apply negative_euler_zero (z:=(-1:ℂ)) _ (by norm_num)
      rw [euler_codiff,H.1,map_smul,zero_smul,zero_sub]
      module
theorem closed_degree_zero_rank (p:ℕ):
    Module.finrank ℂ (closedCoclosed actual 0 (p:ℂ))=(8:ℕ).choose p:=by
  rw [closed_degree_zero]
  change Module.finrank ℂ (homogeneous actual ((0:ℕ):ℂ) (p:ℂ))=(8:ℕ).choose p
  rw [shell_rank]
  norm_num

theorem grade_zero_closed {n:ℕ} (hn:0 < n) {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 0):T=0:=by
  have H:=(closed_mem actual _ _ _).mp h
  have R:radial actual T=0:=by
    apply impossible_grade_zero (z:=(-1:ℂ)) _ (Or.inl (by norm_num))
    rw [degree_radial,H.1.1.2,map_smul,zero_smul,zero_sub]
    module
  have E:=cartan actual T
  rw [R,map_zero,H.1.2,map_zero,add_zero,H.1.1.1,H.1.1.2,zero_smul,add_zero] at E
  exact (smul_eq_zero.mp E.symm).resolve_left (by exact_mod_cast (ne_of_gt hn))
theorem grade_top_closed {n:ℕ} (hn:0 < n) {T:Form} (h:T∈closedCoclosed actual (n:ℂ) 8):T=0:=by
  have H:=(closed_mem actual _ _ _).mp h
  have X:wedgeRadial actual T=0:=by
    apply impossible_grade_zero (z:=(9:ℂ)) _ (Or.inr (by norm_num))
    rw [degree_wedge_radial,H.1.1.2,map_smul]
    module
  have E:=dual_cartan actual T
  rw [X,H.2,map_zero,map_zero,zero_add,H.1.1.1,H.1.1.2,add_sub_cancel_right] at E
  exact (smul_eq_zero.mp E.symm).resolve_left (by exact_mod_cast (ne_of_gt hn))
theorem grade_zero_rank (n:ℕ) (hn:0 < n):
    Module.finrank ℂ (closedCoclosed actual (n:ℂ) 0)=0:=by
  have H:closedCoclosed actual (n:ℂ) 0=⊥:=by
    apply le_antisymm
    · intro T h
      rw [grade_zero_closed hn h]
      exact Submodule.zero_mem _
    · exact bot_le
  rw [H,finrank_bot]
theorem grade_top_rank (n:ℕ) (hn:0 < n):
    Module.finrank ℂ (closedCoclosed actual (n:ℂ) 8)=0:=by
  have H:closedCoclosed actual (n:ℂ) 8=⊥:=by
    apply le_antisymm
    · intro T h
      rw [grade_top_closed hn h]
      exact Submodule.zero_mem _
    · exact bot_le
  rw [H,finrank_bot]

theorem degree_one_dc (p:ℕ):dcKernel actual 1 (p:ℂ)=harmonic actual 1 (p:ℂ):=by
  apply le_antisymm
  · intro T h
    exact ((dcKernel_mem actual _ _ _).mp h).1
  · intro T h
    apply (dcKernel_mem actual _ _ _).mpr
    refine ⟨h,?_⟩
    have H:=dc_closed actual h
    have E:=((closed_mem actual _ _ _).mp H).1.1.1
    apply negative_euler_zero (z:=(1:ℂ)-2) E
    norm_num
end D4FluxActualClosedFormBoundaryRanks
#print axioms AdS4CFT3.D4FluxActualClosedFormBoundaryRanks.closed_degree_zero_rank
#print axioms AdS4CFT3.D4FluxActualClosedFormBoundaryRanks.grade_zero_rank
#print axioms AdS4CFT3.D4FluxActualClosedFormBoundaryRanks.grade_top_rank
