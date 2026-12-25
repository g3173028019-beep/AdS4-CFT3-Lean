import AdS4CFT3.D4FluxActualScalarHarmonicTop

/-! # True homogeneous harmonic vector calculus for tensor rank

The normal scalar, gradient and divergence below are the actual
ambient polynomial operations. The scalar degree submodule is
the grade-zero actual exterior harmonic space, transported by
the constant exterior embedding. All vector decompositions use
this same polynomial coefficient space. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualTensorVectorHarmonic
open D4FluxAmbientFormOscillator (Axis lap degree euler)
open D4FluxActualAmbientExteriorForms (P Form actual)
open D4FluxActualTensorPolynomialTT
open D4FluxActualScalarHarmonicTop
open D4FluxActualTensorHaarHarmonicLayers (scalar_harmonic_embed)
open D4FluxAmbientHarmonicFormSpaces (harmonic)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler)
open D4FluxActualAmbientFormEvaluation (scalarEuler_smul)
open MvPolynomial

def H (n:ℕ):Submodule ℂ P:=(harmonic actual (n:ℂ) 0).comap scalarEmbed
theorem H_mem (n:ℕ) (f:P):f∈H n↔scalarHarmonic n f:= (scalar_harmonic_embed n f).symm
def V (n:ℕ):Submodule ℂ VecField:=Submodule.pi Set.univ (fun _ :Axis=>H n)
def vH (n:ℕ) (v:VecField):Prop:=∀i:Axis,scalarHarmonic n (v i)
theorem V_mem (n:ℕ) (v:VecField):v∈V n↔vH n v:=by
  simp [V,vH,Submodule.mem_pi,H_mem]
theorem h_add {n:ℕ} {f g:P} (hf:scalarHarmonic n f) (hg:scalarHarmonic n g):
    scalarHarmonic n (f+g):=(H_mem _ _).mp ((H n).add_mem ((H_mem _ _).mpr hf) ((H_mem _ _).mpr hg))
theorem h_sub {n:ℕ} {f g:P} (hf:scalarHarmonic n f) (hg:scalarHarmonic n g):
    scalarHarmonic n (f-g):=(H_mem _ _).mp ((H n).sub_mem ((H_mem _ _).mpr hf) ((H_mem _ _).mpr hg))
theorem h_smul {n:ℕ} (a:ℂ) {f:P} (hf:scalarHarmonic n f):
    scalarHarmonic n (a • f):=(H_mem _ _).mp ((H n).smul_mem a ((H_mem _ _).mpr hf))
theorem h_zero (n:ℕ):scalarHarmonic n 0:=(H_mem _ _).mp (H n).zero_mem
theorem h_sum {ι:Type*} {n:ℕ} (s:Finset ι) (f:ι→P) (h:∀i∈s,scalarHarmonic n (f i)):
    scalarHarmonic n (∑i∈s,f i):=(H_mem _ _).mp ((H n).sum_mem (fun i hi=>(H_mem _ _).mpr (h i hi)))

def vN (v:VecField):P:=∑i:Axis,X i*v i
def vD (v:VecField):P:=∑i:Axis,pderiv i (v i)
def grad (f:P):VecField:=fun i=>pderiv i f
theorem grad_h {n:ℕ} {f:P} (hf:scalarHarmonic n f):vH (n-1) (grad f):=fun i=>scalar_derivative_or_zero hf i
theorem vD_h {n:ℕ} {v:VecField} (hv:vH n v):scalarHarmonic (n-1) (vD v):=
  h_sum _ _ (fun i _=>scalar_derivative_or_zero (hv i) i)
theorem div_grad (f:P):vD (grad f)=scalarLap f:=(scalarLap_apply f).symm
theorem normal_grad (f:P):vN (grad f)=scalarEuler f:=rfl
theorem vD_add (v w:VecField):vD (v+w)=vD v+vD w:=by
  simp [vD,map_add,Finset.sum_add_distrib]
theorem vD_sub (v w:VecField):vD (v-w)=vD v-vD w:=by
  simp [vD,map_sub,Finset.sum_sub_distrib]
theorem vD_smul (a:ℂ) (v:VecField):vD (a • v)=a • vD v:=by
  simp [vD,←Finset.smul_sum]
theorem vN_add (v w:VecField):vN (v+w)=vN v+vN w:=by
  simp [vN,mul_add,Finset.sum_add_distrib]
theorem vN_sub (v w:VecField):vN (v-w)=vN v-vN w:=by
  simp [vN,mul_sub,Finset.sum_sub_distrib]
theorem vN_smul (a:ℂ) (v:VecField):vN (a • v)=a • vN v:=by
  simp [vN,mul_smul_comm,←Finset.smul_sum]
theorem vN_derivative (v:VecField) (j:Axis):
    pderiv j (vN v)=v j+∑i:Axis,X i*pderiv j (v i):=by
  let T:Field:=fun ij=>v ij.1
  exact normal_derivative T j j
theorem vN_lap {n:ℕ} {v:VecField} (hv:vH n v):
    scalarLap (vN v)=(2:ℂ) • vD v:=by
  simp only [vN,map_sum,scalarLap_X,fun i=>(hv i).2,mul_zero,zero_add,←Finset.smul_sum,vD]
theorem vN_euler {n:ℕ} {v:VecField} (hv:vH n v):
    scalarEuler (vN v)=((n+1:ℕ):ℂ) • vN v:=by
  apply scalarEmbed_inj
  rw [←scalarEmbed_euler,map_smul]
  simp only [vN,map_sum,←scalarEmbed_X,D4FluxAmbientFormGradeShift.euler_x,
    scalarEmbed_euler,fun i=>(hv i).1,map_smul,←Finset.smul_sum,Nat.cast_add]
  simp only [map_smul,←map_smul,←Finset.smul_sum]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [map_smul]
  module
theorem normal_h {n:ℕ} {v:VecField} (hv:vH n v) (hd:vD v=0):
    scalarHarmonic (n+1) (vN v):=⟨vN_euler hv,by rw [vN_lap hv,hd,smul_zero]⟩
theorem r2_partial (i:Axis):pderiv i r2=(2:ℂ) • X i:=by
  classical
  simp only [r2,map_sum,pderiv_mul]
  rw [Finset.sum_eq_single i]
  · rw [pderiv_X_self,one_mul,mul_one,two_smul]
  · intro a _ h
    rw [pderiv_X_of_ne h,zero_mul,mul_zero,add_zero]
  · simp
theorem r2_div_grad {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    (∑i:Axis,pderiv i (r2*pderiv i f))=(2*(n:ℂ)) • f:=by
  simp only [pderiv_mul,r2_partial,smul_mul_assoc,Finset.sum_add_distrib,←Finset.smul_sum,←Finset.mul_sum,
    ←scalarLap_apply,hf.2,mul_zero,add_zero]
  change (2:ℂ) • scalarEuler f=_
  rw [hf.1,smul_smul]
theorem div_radial {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    (∑i:Axis,pderiv i (X i*f))=((n:ℂ)+8) • f:=by
  simp only [pderiv_mul,pderiv_X_self,one_mul,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin]
  change (8:ℕ) • f+scalarEuler f=_
  rw [hf.1,show (8:ℕ) • f=(8:ℂ) • f by rw [←Nat.cast_smul_eq_nsmul ℂ];norm_num]
  module

def radial (n:ℕ) (f:P):VecField:=fun i=>top n i f
theorem radial_h {n:ℕ} {f:P} (hf:scalarHarmonic n f):vH (n+1) (radial n f):=fun i=>top_harmonic hf i
theorem radial_div {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    vD (radial n f)=((n:ℂ)+8-coeffTop n*(2*(n:ℂ))) • f:=by
  simp only [vD,radial,top,map_sub,show ∀i:Axis,∀a:ℂ,∀g:P,pderiv i (a • g)=a • pderiv i g from
      fun i a g=>by rw [smul_eq_C_mul,pderiv_C_mul,←smul_eq_C_mul],
    Finset.sum_sub_distrib,←Finset.smul_sum,
    div_radial hf,r2_div_grad hf,smul_smul,←sub_smul]
theorem radial_normal {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    vN (radial n f)=(1-coeffTop n*(n:ℂ)) • (r2*f):=by
  simp only [vN,radial,top,mul_sub,mul_smul_comm,Finset.sum_sub_distrib,←Finset.smul_sum,
    ←mul_assoc,←Finset.sum_mul]
  have E:(∑i:Axis,X i*(r2*pderiv i f))=r2*scalarEuler f:=by
    simp only [scalarEuler,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have F:(∑i:Axis,X i*r2*pderiv i f)=r2*scalarEuler f:=by
    simpa only [mul_assoc] using E
  rw [F,hf.1,mul_smul_comm,smul_smul,sub_smul,one_smul]
  rfl
def radialCoeff (n:ℕ):ℂ:=(n:ℂ)+8-coeffTop n*(2*(n:ℂ))
theorem radialCoeff_nonzero (n:ℕ):radialCoeff n≠0:=by
  unfold radialCoeff coeffTop
  have N:(n:ℂ)+3≠0:=by exact_mod_cast (by omega: n+3≠0)
  have E:(n:ℂ)+4≠0:=by exact_mod_cast (by omega: n+4≠0)
  have F:(n:ℂ)+6≠0:=by exact_mod_cast (by omega: n+6≠0)
  rw [show (n:ℂ)+8-1/(2*((n:ℂ)+3))*(2*(n:ℂ))=((n:ℂ)+4)*((n:ℂ)+6)/((n:ℂ)+3) by field_simp [N];ring]
  exact div_ne_zero (mul_ne_zero E F) N
theorem radial_div_exact {n:ℕ} {f:P} (hf:scalarHarmonic n f):
    vD (radial n f)=radialCoeff n • f:=radial_div hf
theorem vector_div_surj (n:ℕ) {f:P} (hf:scalarHarmonic n f):
    ∃v:VecField,vH (n+1) v∧vD v=f:=by
  refine ⟨(radialCoeff n)⁻¹ • radial n f,fun i=>h_smul _ (radial_h hf i),?_⟩
  rw [vD_smul,radial_div_exact hf,smul_smul,inv_mul_cancel₀ (radialCoeff_nonzero n),one_smul]
end AdS4CFT3.D4FluxActualTensorVectorHarmonic
#print axioms AdS4CFT3.D4FluxActualTensorVectorHarmonic.vector_div_surj
