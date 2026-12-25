import AdS4CFT3.D4FluxActualTensorDivergenceEigen

/-! # Surjectivity of true harmonic tracefree symmetric divergence

With the exact three-vector decomposition and its nonzero
eigenvalues, the lift of rescaled actual pieces has prescribed
divergence. The degree applies to every n+2≥2, without
requiring the dimension of the tensor harmonic space. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorDivergenceSection
open D4FluxAmbientFormOscillator (Axis)
open D4FluxActualAmbientExteriorForms (P)
open D4FluxActualTensorPolynomialTT
open D4FluxActualScalarHarmonicTop
open D4FluxActualTensorVectorHarmonic
open D4FluxActualTensorVectorDecomposition
open D4FluxActualTensorHarmonicLift
open D4FluxActualTensorDivergenceEigen
open MvPolynomial

theorem lift_comp_add {n:ℕ} {u v:VecField} (hu:vH n u) (hv:vH n v):
    (fun j=>divergence (liftTF n (u+v)) j)=
      (fun j=>divergence (liftTF n u) j)+(fun j=>divergence (liftTF n v) j):=by
  funext j
  change divergence (liftTF n (u+v)) j=divergence (liftTF n u) j+divergence (liftTF n v) j
  have H:vH n (u+v):=fun i=>h_add (hu i) (hv i)
  rw [lift_div H,lift_div hu,lift_div hv,
    vD_add,vN_add,map_add,map_add,mul_add,mul_add]
  simp only [Pi.add_apply,smul_add]
  abel
theorem lift_comp_smul {n:ℕ} {u:VecField} (hu:vH n u) (a:ℂ):
    (fun j=>divergence (liftTF n (a • u)) j)=a • (fun j=>divergence (liftTF n u) j):=by
  funext j
  change divergence (liftTF n (a • u)) j=a • divergence (liftTF n u) j
  have H:vH n (a • u):=fun i=>h_smul a (hu i)
  rw [lift_div H,lift_div hu,vD_smul,vN_smul,partial_smul,partial_smul]
  simp only [Pi.smul_apply,mul_smul_comm,smul_add,smul_smul]
  module
theorem divergence_surjective {n:ℕ} {v:VecField} (hv:vH (n+1) v):
    ∃T:Field,ST (n+2) T∧(fun j=>divergence T j)=v:=by
  obtain ⟨t,f,g,ht,hd,hx,hf,hg,E⟩:=full_split hv
  let a:ℂ:=(tangentRate n)⁻¹
  let b:ℂ:=(gradientRate n)⁻¹
  let c:ℂ:=(radialRate n)⁻¹
  let w:VecField:=a • t+b • grad f+c • radial n g
  have h1:vH (n+1) (a • t):=fun i=>h_smul a (ht i)
  have h2:vH (n+1) (b • grad f):=fun i=>h_smul b (grad_top_h hf i)
  have h3:vH (n+1) (c • radial n g):=fun i=>h_smul c (radial_h hg i)
  have h12:vH (n+1) (a • t+b • grad f):=fun i=>h_add (h1 i) (h2 i)
  have hw:vH (n+1) w:=fun i=>h_add (h12 i) (h3 i)
  refine ⟨liftTF (n+1) w,liftTF_ST hw,?_⟩
  unfold w
  rw [lift_comp_add h12 h3,lift_comp_add h1 h2,
    lift_comp_smul ht a,lift_comp_smul (grad_top_h hf) b,lift_comp_smul (radial_h hg) c,
    tangent_eigen ht hd hx,gradient_eigen hf,radial_eigen hg,
    smul_smul,smul_smul,smul_smul]
  rw [show a*tangentRate n=1 from inv_mul_cancel₀ (tangentRate_ne n),
    show b*gradientRate n=1 from inv_mul_cancel₀ (gradientRate_ne n),
    show c*radialRate n=1 from inv_mul_cancel₀ (radialRate_ne n)]
  simpa only [one_smul] using E.symm
end AdS4CFT3.D4FluxActualTensorDivergenceSection
#print axioms AdS4CFT3.D4FluxActualTensorDivergenceSection.divergence_surjective
