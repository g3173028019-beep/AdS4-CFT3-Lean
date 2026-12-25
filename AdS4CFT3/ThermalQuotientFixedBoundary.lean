import AdS4CFT3.ThermalQuotientFreeLeading
/-! Keep the physical mixed BF coupling equal to κc while the temperature
varies. A second strict implicit-function argument fixes the radius by
the UV response; κ is no longer just measured after solving the bulk. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Filter Set
open scoped Topology
noncomputable section
def qFixBase (g γ:ℝ):ℝ:= -2*qBareFourth g γ/qShapeFactor
def qUVResidual (g γ:ℝ)(x:QControl):ℝ:=let p:=qFreeP g γ (qFixBase g γ) x;x.2-2*p*qExpR (-2*x.1*p)
lemma qUV_slice (g γ:ℝ):∀ᶠ c:ℝ in 𝓝 (qFixBase g γ),qUVResidual g γ (0,c)=qShapeFactor*c+2*qBareFourth g γ:=by
  filter_upwards[qFreeP_slice g γ (qFixBase g γ)] with c C
  simp only[qUVResidual,zero_mul,mul_zero,qExpR_zero,mul_one,C];unfold qShapeFactor;ring
lemma qUV_zero (g γ:ℝ):qUVResidual g γ (0,qFixBase g γ)=0:=by
  rw[(qUV_slice g γ).self_of_nhds,qFixBase];field_simp[qShapeFactor_positive.ne'];ring
lemma qUVStrict_exists (g γ:ℝ):∃d:QControl→L[ℝ]ℝ,HasStrictFDerivAt (qUVResidual g γ) d (0,qFixBase g γ):=by
  let b:=qFixBase g γ;let p:=qFreeP g γ b;let v:QControl:=(0,b)
  obtain ⟨d,D⟩:=qFreeP_strict g γ b
  have S:HasStrictFDerivAt (fun x:QControl=>x.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) v:=hasStrictFDerivAt_fst
  have C:HasStrictFDerivAt (fun x:QControl=>x.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) v:=hasStrictFDerivAt_snd
  have X:=((S.const_mul (-2)).fun_mul D)
  have E:=(qExpR_smooth.contDiffAt (x:= -2*v.1*p v)).hasStrictFDerivAt_fderiv one_ne_zero
  exact ⟨_,C.sub ((D.const_mul 2).fun_mul (E.comp v X))⟩
def qUVD (g γ:ℝ):QControl→L[ℝ]ℝ:=(qUVStrict_exists g γ).choose
lemma qUVStrict (g γ:ℝ):HasStrictFDerivAt (qUVResidual g γ) (qUVD g γ) (0,qFixBase g γ):=(qUVStrict_exists g γ).choose_spec
def qFacAut:ℝ≃L[ℝ]ℝ:=ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 qShapeFactor qShapeFactor_positive.ne')
lemma qUV_invertible (g γ:ℝ):(qUVD g γ ∘L ContinuousLinearMap.inr ℝ ℝ ℝ).IsInvertible:=by
  let b:=qFixBase g γ;let i:=ContinuousLinearMap.inr ℝ ℝ ℝ
  have A:HasFDerivAt (fun c:ℝ=>qUVResidual g γ (0,c)) (qUVD g γ ∘L i) b:=(qUVStrict g γ).hasFDerivAt.comp b i.hasFDerivAt
  have R:HasDerivAt (fun c:ℝ=>qShapeFactor*c+2*qBareFourth g γ) qShapeFactor b:=by simpa using (((hasDerivAt_id' b).const_mul qShapeFactor).add_const (2*qBareFourth g γ))
  have J:=R.congr_of_eventuallyEq (qUV_slice g γ)
  refine ⟨qFacAut,?_⟩
  have K:=A.unique J.hasFDerivAt
  apply ContinuousLinearMap.ext;intro c
  have E:=DFunLike.congr_fun K c
  simpa[qFacAut,ContinuousLinearEquiv.unitsEquivAut_apply,smul_eq_mul,mul_comm,i] using E.symm
def qFixedC (g γ:ℝ):ℝ→ℝ:=(qUVStrict g γ).implicitFunctionOfProdDomain (qUV_invertible g γ)
lemma qFixedC_zero (g γ:ℝ):qFixedC g γ 0=qFixBase g γ:=by
  exact ((qUVStrict g γ).eventually_apply_eq_iff_implicitFunctionOfProdDomain (qUV_invertible g γ)).self_of_nhds.mp rfl
lemma qFixedC_strict (g γ:ℝ):∃d:ℝ,HasStrictDerivAt (qFixedC g γ) d 0:=⟨_,((qUVStrict g γ).hasStrictFDerivAt_implicitFunctionOfProdDomain (qUV_invertible g γ)).hasStrictDerivAt⟩
def qFixedX (g γ s:ℝ):QControl:=(s,qFixedC g γ s)
def qFixedY (g γ s:ℝ):QSY:=qFreeState g γ (qFixBase g γ) (qFixedX g γ s)
def qFixedP (g γ s:ℝ):ℝ:=qReadHair (qFixedY g γ s)
def qFixedR (g γ s:ℝ):ℝ:=Real.exp (s*qFixedP g γ s)
lemma qFixedX_zero (g γ:ℝ):qFixedX g γ 0=(0,qFixBase g γ):=by simp[qFixedX,qFixedC_zero]
lemma qFixedX_strict (g γ:ℝ):∃d:ℝ→L[ℝ]QControl,HasStrictFDerivAt (qFixedX g γ) d 0:=by
  obtain ⟨d,D⟩:=qFixedC_strict g γ;exact ⟨_,(hasStrictFDerivAt_id (𝕜:=ℝ) 0).prodMk D.hasStrictFDerivAt⟩
lemma qFixedY_strict (g γ:ℝ):∃d:ℝ→L[ℝ]QSY,HasStrictFDerivAt (qFixedY g γ) d 0:=by
  obtain ⟨d,D⟩:=qFixedX_strict g γ;obtain ⟨e,E⟩:=qFreeState_jet g γ (qFixBase g γ)
  rw[←qFixedX_zero] at E;exact ⟨_,E.comp 0 D⟩
lemma qFixedY_zero (g γ:ℝ):qFixedY g γ 0=qFreeBase g γ (qFixBase g γ):=by rw[qFixedY,qFixedX_zero,(qFreeState_slice g γ _).self_of_nhds]
lemma qFixedP_zero (g γ:ℝ):qFixedP g γ 0=qFixBase g γ/2:=by
  rw[qFixedP,qFixedY_zero,qFree_read_source,qFixBase];field_simp[qShapeFactor_positive.ne'];unfold qShapeFactor;ring
lemma qFixedP_strict (g γ:ℝ):∃d:ℝ,HasStrictDerivAt (qFixedP g γ) d 0:=by
  obtain ⟨d,D⟩:=qFixedY_strict g γ;exact ⟨_,(qReadHair.hasStrictFDerivAt.comp 0 D).hasStrictDerivAt⟩
theorem fixed_boundary_shape (g γ:ℝ):∀ᶠ s:ℝ in 𝓝 0,qShapeShift (qFixedR g γ s)=s*qFixedC g γ s:=by
  have H:=(qUVStrict g γ).eventually_apply_implicitFunctionOfProdDomain (qUV_invertible g γ);rw[qUV_zero] at H
  filter_upwards[H] with s K
  change qFixedC g γ s-2*qFixedP g γ s*qExpR (-2*s*qFixedP g γ s)=0 at K
  let p:=qFixedP g γ s
  have E:=qExpR_exact (-2*s*p)
  have T:1/(qFixedR g γ s)^2=Real.exp (-2*s*p):=by
    rw[qFixedR,←Real.exp_natCast_mul,one_div,←Real.exp_neg];congr 1;dsimp [p];ring
  rw[qShapeShift,T];change _=s*qFixedC g γ s;change qFixedC g γ s-2*p*qExpR (-2*s*p)=0 at K;linear_combination E-s*K
theorem fixed_boundary_integral (g γ:ℝ):∀ᶠ s:ℝ in 𝓝 0,qFixedY g γ s=qFreeStep g γ (qFixedC g γ s) (s,qFixedY g γ s):=by
  obtain ⟨d,D⟩:=qFixedX_strict g γ
  have T:=D.continuousAt.tendsto;rw[qFixedX_zero] at T
  exact T.eventually (two_parameter_hair_integral g γ _)
#print axioms fixed_boundary_shape
#print axioms fixed_boundary_integral
end
end AdS4CFT3.Scalar.Thermal
