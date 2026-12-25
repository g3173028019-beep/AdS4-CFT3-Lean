import AdS4CFT3.D4FluxAmbientConstantFormModes

/-! # Higher-degree ambient holomorphic null-wave curl seeds

An ambient middle-form coefficient T of exterior grade four can
be multiplied by the genuine polynomial z₁^n without losing
closedness or coclosedness if it is annihilated by both exterior
multiplication and interior contraction along dz₁=e₀+i e₁.
The polynomial derivative has exactly those two coordinate
components. Hodge acts only on T, so its helicity is preserved.
This supplies explicit higher-degree genuine curl seeds from each
null-polarized constant four-form rather than fitting the
frequency formula at a few low levels. -/
noncomputable section
namespace AdS4CFT3.D4FluxAmbientNullFourFormWave
open D4FluxAmbientFormOscillator (Axis End compose_apply exterior codiff euler degree)
open D4FluxActualAmbientExteriorForms (A P Form actual xP_apply pP_apply left right left_comm_right left_tmul right_tmul wA cA)
open D4FluxActualAmbientHodgeStar (S exbasis fourForms hodge hodgeA hodge_tmul)
open D4FluxAmbientFormGradeShift (degree_w)
open D4FluxAmbientTangentialHarmonicFormLift (closedCoclosed closed_mem)
open D4FluxAmbientConstantFormModes (constant degree_four)
open D4FluxActualAmbientFormEvaluation (coeff coeff_tmul)
open D4FluxRaritaActualEulerHomogeneity (scalarEuler homogeneous_iff)
open D4FluxActualSphericalThreeFormCurl (helicity actual_curl field_nonzero)
open MvPolynomial TensorProduct
open scoped TensorProduct

def nullZ:P:=X 0+Complex.I • X 1
def nullW (T:A):A:=wA 0 T+Complex.I • wA 1 T
def nullC (T:A):A:=cA 0 T+Complex.I • cA 1 T
def wave (n:ℕ) (T:A):Form:=(nullZ^n)⊗ₜ[ℂ]T

theorem z_nonzero:nullZ≠0:=by
  intro H
  have E:=congrArg (eval (fun a:Axis=>if a=0 then 1 else 0)) H
  simp [nullZ,MvPolynomial.smul_eq_C_mul] at E

theorem z_hom:nullZ.IsHomogeneous 1:=by
  unfold nullZ
  rw [MvPolynomial.smul_eq_C_mul]
  exact (isHomogeneous_X _ _).add ((isHomogeneous_X _ _).C_mul _)

theorem euler_tmul (p:P) (T:A):euler actual (p⊗ₜ[ℂ]T)=scalarEuler p⊗ₜ[ℂ]T:=by
  simp only [euler,compose_apply,actual,left_tmul,xP_apply,pP_apply,scalarEuler,TensorProduct.sum_tmul]

theorem commute_degree_left (f:End P) (T:Form):
    degree actual (left f T)=left f (degree actual T):=by
  simp only [degree,compose_apply,actual,map_sum,left_comm_right]

def multiplyP (q:P):End P where
  toFun p:=q*p
  map_add' p r:=mul_add _ _ _
  map_smul' c p:=by simp [MvPolynomial.smul_eq_C_mul];ring

theorem degree_of_form {T:A} (h:T∈fourForms) (p:P):
    degree actual (p⊗ₜ[ℂ]T)=(4:ℂ) • (p⊗ₜ[ℂ]T):=by
  have E:left (multiplyP p) (constant T)=p⊗ₜ[ℂ]T:=by simp [constant,left_tmul,multiplyP]
  rw [←E,commute_degree_left,degree_four T h,map_smul]

theorem derivative_z (i:Axis):
    pderiv i nullZ=if i=0 then 1 else if i=1 then C Complex.I else 0:=by
  unfold nullZ
  rw [map_add,MvPolynomial.smul_eq_C_mul,pderiv_C_mul]
  by_cases H:i=0
  · subst i;simp
  · by_cases J:i=1
    · subst i;simp
    · simp [pderiv_X_of_ne (Ne.symm H),pderiv_X_of_ne (Ne.symm J),H,J]

theorem null_sum (q:P) (f:Axis→A):
    (∑i:Axis,(q*(if i=0 then 1 else if i=1 then C Complex.I else 0))⊗ₜ[ℂ]f i)=
      q⊗ₜ[ℂ](f 0+Complex.I • f 1):=by
  have H (i:Axis):(q*(if i=0 then 1 else if i=1 then C Complex.I else 0))⊗ₜ[ℂ]f i=
      (if i=0 then q⊗ₜ[ℂ]f 0 else 0)+(if i=1 then q⊗ₜ[ℂ](Complex.I • f 1) else 0):=by
    by_cases h:i=0
    · subst i;simp
    · by_cases j:i=1
      · subst i
        simp only [show (1:Axis)≠0 by decide,if_false,if_true,zero_add]
        rw [←TensorProduct.smul_tmul,MvPolynomial.smul_eq_C_mul,mul_comm]
      · simp [h,j]
  simp_rw [H,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [TensorProduct.tmul_add]
theorem d_wave (n:ℕ) (T:A):
    exterior actual (wave n T)=((n:P)*nullZ^(n-1))⊗ₜ[ℂ]nullW T:=by
  simp only [exterior,wave,compose_apply,actual,left_tmul,right_tmul,pP_apply,pderiv_pow,derivative_z]
  exact null_sum _ _
theorem c_wave (n:ℕ) (T:A):
    codiff actual (wave n T)=((n:P)*nullZ^(n-1))⊗ₜ[ℂ]nullC T:=by
  simp only [codiff,wave,compose_apply,actual,left_tmul,right_tmul,pP_apply,pderiv_pow,derivative_z]
  exact null_sum _ _

theorem wave_closed (n:ℕ) (T:A) (hgrade:T∈fourForms) (hw:nullW T=0) (hc:nullC T=0):
    wave n T∈closedCoclosed actual (n:ℂ) 4:=by
  apply (closed_mem actual _ _ _).mpr
  refine ⟨⟨⟨?_,by simpa only [wave] using degree_of_form hgrade (nullZ^n)⟩,by rw [d_wave,hw,TensorProduct.tmul_zero]⟩,
    by rw [c_wave,hc,TensorProduct.tmul_zero]⟩
  rw [wave,euler_tmul,show scalarEuler (nullZ^n)=(n:ℂ) • nullZ^n from
    (homogeneous_iff _ n).mpr (by simpa using z_hom.pow n),TensorProduct.smul_tmul']

theorem wave_nonzero (n:ℕ) {T:A} (h:T≠0):wave n T≠0:=by
  intro H
  have E:∀s:S,exbasis.repr T s=0:=by
    intro s
    have Q:=congrArg (coeff s) H
    rw [wave,coeff_tmul,map_zero] at Q
    exact (smul_eq_zero.mp Q).resolve_right (pow_ne_zero _ z_nonzero)
  apply h
  apply exbasis.repr.injective
  apply Finsupp.ext
  intro s
  simpa using E s

theorem wave_helicity (n:ℕ) (T:A) (heavy:Bool) (h:hodgeA T=helicity heavy • T):
    hodge (wave n T)=helicity heavy • wave n T:=by
  rw [wave,hodge_tmul,h,TensorProduct.tmul_smul]
end D4FluxAmbientNullFourFormWave
#print axioms AdS4CFT3.D4FluxAmbientNullFourFormWave.wave_closed
#print axioms AdS4CFT3.D4FluxAmbientNullFourFormWave.wave_nonzero
#print axioms AdS4CFT3.D4FluxAmbientNullFourFormWave.wave_helicity
