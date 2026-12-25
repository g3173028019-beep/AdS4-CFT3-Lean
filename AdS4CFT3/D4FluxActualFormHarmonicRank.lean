import AdS4CFT3.D4FluxActualFormLaplacianSurjectivity

/-! # Exact rank of the true ambient harmonic polynomial-form shell

Surjectivity of the actual Laplacian and the actual homogeneous
tensor-shell basis imply the dimension by rank-nullity. This
proves the ordinary harmonic coefficient count for all exterior
grades; no spectrum or representation dimension is assumed. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualFormHarmonicRank
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
open D4FluxAmbientFormOscillator (lap)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxAmbientTangentialHarmonicFormLift (homogeneous homogeneous_mem)
open D4FluxAmbientHarmonicFormSpaces (harmonic harmonic_mem)
open D4FluxActualFormHomogeneousShellRank (shell_rank homogeneous_finite)
open D4FluxActualFormLaplacianSurjectivity (lapMap lap_surjective harmonicKerEquiv lap_zero_small)

instance harmonic_finite (n p:ℕ):Module.Finite ℂ (harmonic actual (n:ℂ) (p:ℂ)):=by
  letI:Module.Finite ℂ (homogeneous actual (n:ℂ) (p:ℂ)):=homogeneous_finite n p
  have H:harmonic actual (n:ℂ) (p:ℂ)≤homogeneous actual (n:ℂ) (p:ℂ):=by
    intro T h
    exact (homogeneous_mem actual _ _ _).mpr ((harmonic_mem actual _ _ _).mp h).1
  exact Submodule.finiteDimensional_of_le H

theorem small_harmonic_eq (n p:ℕ) (hn:n < 2):
    harmonic actual (n:ℂ) (p:ℂ)=homogeneous actual (n:ℂ) (p:ℂ):=by
  apply le_antisymm
  · intro T h
    exact (homogeneous_mem actual _ _ _).mpr ((harmonic_mem actual _ _ _).mp h).1
  · intro T h
    exact (harmonic_mem actual _ _ _).mpr ⟨(homogeneous_mem actual _ _ _).mp h,lap_zero_small hn h⟩
private theorem rankNullityComplex {U W:Type*} [AddCommGroup U] [Module ℂ U]
    [Module.Finite ℂ U] [AddCommGroup W] [Module ℂ W] (L:U→ₗ[ℂ] W):
    Module.finrank ℂ (LinearMap.range L)+Module.finrank ℂ (LinearMap.ker L)=Module.finrank ℂ U:=
  LinearMap.finrank_range_add_finrank_ker L
set_option backward.isDefEq.respectTransparency false in
theorem rank_add (n p:ℕ):
    Module.finrank ℂ (harmonic actual ((n+2:ℕ):ℂ) (p:ℂ))+
      Module.finrank ℂ (homogeneous actual (n:ℂ) (p:ℂ))=
        Module.finrank ℂ (homogeneous actual ((n+2:ℕ):ℂ) (p:ℂ)):=by
  letI:Module.Finite ℂ (homogeneous actual ((n:ℂ)+2) (p:ℂ)):=by
    rw [show (n:ℂ)+2=((n+2:ℕ):ℂ) by push_cast;norm_num]
    infer_instance
  have H:=rankNullityComplex (U:=↥(homogeneous actual ((n:ℂ)+2) (p:ℂ)))
    (W:=↥(homogeneous actual (n:ℂ) (p:ℂ))) (lapMap n p)
  rw [LinearMap.range_eq_top.mpr (lap_surjective n p),finrank_top,(harmonicKerEquiv n p).finrank_eq] at H
  rw [show (n:ℂ)+2=((n+2:ℕ):ℂ) by push_cast;norm_num] at H
  omega

theorem scalar_harmonic_formula (n p:ℕ):
    Module.finrank ℂ (harmonic actual (n:ℂ) (p:ℂ))=
      ((n+7).choose 7-(n+5).choose 7)*(8:ℕ).choose p:=by
  by_cases H:n < 2
  · rw [small_harmonic_eq n p H,shell_rank,show (n+5).choose 7=0 from Nat.choose_eq_zero_of_lt (by omega),Nat.sub_zero]
  · obtain ⟨m,rfl⟩:∃m:ℕ,n=m+2:=⟨n-2,by omega⟩
    have E:=rank_add m p
    rw [shell_rank,shell_rank] at E
    have C:m+2+5=m+7:=by omega
    rw [C,Nat.sub_mul]
    omega
end D4FluxActualFormHarmonicRank
#print axioms AdS4CFT3.D4FluxActualFormHarmonicRank.scalar_harmonic_formula
