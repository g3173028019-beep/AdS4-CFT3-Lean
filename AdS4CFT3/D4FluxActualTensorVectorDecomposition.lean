import AdS4CFT3.D4FluxActualTensorVectorHarmonic

/-! # Actual harmonic vector decomposition into three sectors

The normal-divergence triangular decomposition is polynomial,
including the harmonic trace subtraction in the radial sector.
It gives a tangent/divergence-free vector and two gradient/radial
pieces in consecutive actual scalar harmonic degrees. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorVectorDecomposition
set_option maxHeartbeats 120000
set_option maxRecDepth 3000
set_option backward.isDefEq.respectTransparency false
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualScalarHarmonicTop
open D4FluxActualTensorVectorHarmonic
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open MvPolynomial

theorem scalar_succ_ne (n:ℕ):((n+1:ℕ):ℂ)≠0:=by exact_mod_cast (by omega:n+1≠0)
theorem grad_top_h {n:ℕ} {f:P} (hf:scalarHarmonic (n+1) f):vH n (grad f):=by
  simpa using grad_h hf
theorem div_free_split {n:ℕ} {v:VecField} (hv:vH n v) (hd:vD v=0):
    ∃t:VecField,∃f:P,vH n t∧vD t=0∧vN t=0∧scalarHarmonic (n+1) f∧v=t+grad f:=by
  let f:P:=((n+1:ℕ):ℂ)⁻¹ • vN v
  have hf:scalarHarmonic (n+1) f:=h_smul _ (normal_h hv hd)
  refine ⟨v-grad f,f,fun i=>h_sub (hv i) (grad_top_h hf i),?_,?_,hf,?_⟩
  · rw [vD_sub,hd,div_grad,hf.2,sub_zero]
  · rw [vN_sub,normal_grad,hf.1]
    unfold f
    rw [smul_smul,mul_inv_cancel₀ (scalar_succ_ne n),one_smul,sub_self]
  · abel
theorem full_split {n:ℕ} {v:VecField} (hv:vH (n+1) v):
    ∃t:VecField,∃f g:P,vH (n+1) t∧vD t=0∧vN t=0∧
      scalarHarmonic (n+2) f∧scalarHarmonic n g∧v=t+grad f+radial n g:=by
  let g:P:=(radialCoeff n)⁻¹ • vD v
  have hg:scalarHarmonic n g:=h_smul (radialCoeff n)⁻¹ (by simpa using vD_h hv)
  have H:vH (n+1) (v-radial n g):=fun i=>h_sub (hv i) (radial_h hg i)
  have D:vD (v-radial n g)=0:=by
    rw [vD_sub,radial_div_exact hg]
    unfold g
    rw [smul_smul,mul_inv_cancel₀ (radialCoeff_nonzero n),one_smul,sub_self]
  obtain ⟨t,f,ht,td,tn,hf,E⟩:=div_free_split H D
  refine ⟨t,f,g,ht,td,tn,hf,hg,?_⟩
  rw [←E]
  abel
theorem radial_normal_exact {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    vN (radial n f)=(((n:ℂ)+6)/(2*((n:ℂ)+3))) • (r2*f):=by
  rw [radial_normal hf]
  congr 1
  unfold coeffTop
  have E:(n:ℂ)+3≠0:=by exact_mod_cast (by omega:n+3≠0)
  field_simp [E]
  ring
theorem radial_div_coefficient (n:ℕ):
    radialCoeff n=((n:ℂ)+4)*((n:ℂ)+6)/((n:ℂ)+3):=by
  unfold radialCoeff coeffTop
  have E:(n:ℂ)+3≠0:=by exact_mod_cast (by omega:n+3≠0)
  field_simp [E]
  ring
end AdS4CFT3.D4FluxActualTensorVectorDecomposition
#print axioms AdS4CFT3.D4FluxActualTensorVectorDecomposition.full_split
