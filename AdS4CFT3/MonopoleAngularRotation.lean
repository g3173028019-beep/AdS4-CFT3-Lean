import AdS4CFT3.MonopoleEdgeSpan
/-! Geometric Cartan weights for rotating the actual monopole sphere.
Left and right Hopf circles commute. Left multiplication rotates the
base by conjugation (twice the cover angle) and acts on the left
spectator index j by the character 2j−l. -/
noncomputable section
namespace AdS4CFT3.MonopoleAngularRotation
open OneLoop.Frame OneLoop.MatrixModes MonopoleFibration MonopoleHopf MonopoleWeakCharge SphereInvariance MeasureTheory Polynomial
open scoped Quaternion ComplexConjugate
local instance : MeasurableSpace H:=borel H
local instance : BorelSpace H:=⟨rfl⟩
def iso (g:Circle):H≃ₗᵢ[ℝ]H where
  toLinearEquiv:={toFun:=fun q=>fiber g*q,invFun:=fun q=>fiber g⁻¹*q
                  map_add':=fun _ _=>mul_add ..,map_smul':=fun _ _=>mul_smul_comm ..
                  left_inv:=fun q=>by change fiber g⁻¹*(fiber g*q)=q;rw [←mul_assoc,←fiber_mul,inv_mul_cancel,fiber_one,one_mul]
                  right_inv:=fun q=>by change fiber g*(fiber g⁻¹*q)=q;rw [←mul_assoc,←fiber_mul,mul_inv_cancel,fiber_one,one_mul]}
  norm_map' q:=by change ‖fiber g*q‖=‖q‖;rw [norm_mul,norm_fiber,one_mul]
def act (g:Circle):S3≃ₜS3:=onSphere (iso g)
theorem descends (g:Circle) (q:S3):projection (act g q)=
    ⟨fiber g*(projection q).val*star (fiber g),by
      constructor
      · apply Quaternion.star_eq_neg.mp;simp [Quaternion.star_eq_neg.mpr (projection q).property.1,mul_assoc]
      · simp [norm_mul,norm_fiber,(projection q).property.2]⟩:=by
  apply Subtype.ext;change hopf (fiber g*q.val)=fiber g*(hopf q.val)*star (fiber g)
  simp [hopf,mul_assoc]
theorem commute (g h:Circle) (q:S3):act g (orbit h q)=orbit h (act g q):=by
  apply Subtype.ext;exact (mul_assoc (fiber g) q.val (fiber h)).symm
theorem double_angle (a:ℝ):fiber (Circle.exp a)*axis 0*star (fiber (Circle.exp a))=
    Real.cos (2*a) • axis 0+Real.sin (2*a) • axis 1:=by
  ext <;>simp [fiber,axis,Circle.coe_exp,Complex.exp_mul_I,←Complex.ofReal_cos,←Complex.ofReal_sin,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,Real.cos_two_mul,Real.sin_two_mul] <;>nlinarith [Real.sin_sq_add_cos_sq a]
private theorem af (x y:ℂ) (q:H):aCL x y q=x*((q.re:ℂ)-Complex.I*q.imK)+y*(-Complex.I*q.imI+q.imJ):=rfl
private theorem bf (x y:ℂ) (q:H):bCL x y q=x*(-Complex.I*q.imI-q.imJ)+y*((q.re:ℂ)+Complex.I*q.imK):=rfl
private theorem row_data (A B:ℝ) (q:H):
    aCL 1 0 ((⟨A,0,0,B⟩:H)*q)=((A:ℂ)-B*Complex.I)*aCL 1 0 q ∧
    bCL 1 0 ((⟨A,0,0,B⟩:H)*q)=((A:ℂ)-B*Complex.I)*bCL 1 0 q ∧
    aCL 0 1 ((⟨A,0,0,B⟩:H)*q)=((A:ℂ)+B*Complex.I)*aCL 0 1 q ∧
    bCL 0 1 ((⟨A,0,0,B⟩:H)*q)=((A:ℂ)+B*Complex.I)*bCL 0 1 q:=by
  simp only [af,bf,one_mul,zero_mul,add_zero,zero_add,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul,
    sub_zero,zero_sub,mul_zero,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_neg]
  constructor
  · ring_nf;simp [Complex.I_sq];ring
  constructor
  · ring_nf;simp [Complex.I_sq];ring
  constructor <;> ring_nf <;>simp [Complex.I_sq] <;>ring
theorem entries (g:Circle) (q:S3):
    qa (act g q)=(g:ℂ)⁻¹*qa q ∧ qb (act g q)=(g:ℂ)⁻¹*qb q ∧
    qc (act g q)=(g:ℂ)*qc q ∧ qd (act g q)=(g:ℂ)*qd q:=by
  change aCL 1 0 (fiber g*q.val)=_ ∧ bCL 1 0 (fiber g*q.val)=_ ∧ aCL 0 1 (fiber g*q.val)=_ ∧ bCL 0 1 (fiber g*q.val)=_
  simpa only [qa,qb,qc,qd,OneLoop.MatrixModes.entry,fiber,ContinuousMap.coe_mk,inv_re_im,Complex.re_add_im] using row_data (g:ℂ).re (g:ℂ).im q.val

theorem polynomial {g:ℂ} (h:g≠0) (a b c d:ℂ) (r s:ℕ):
    p (g⁻¹*a) (g⁻¹*b) (g*c) (g*d) r s=
      C (g⁻¹^(r+s))*(p a b c d r s).comp (C (g^2)*X):=by
  apply Polynomial.funext;intro t
  have h1 (u v:ℂ):g⁻¹*u+t*(g*v)=g⁻¹*(u+(g^2*t)*v):=by field_simp [h] <;>ring
  simp only [p,eval_mul,eval_C,eval_comp,eval_pow,eval_add,eval_X]
  rw [h1,h1,mul_pow,mul_pow,pow_add];ring

def angular (l j:ℕ):ℤ:=2*(j:ℤ)-l
theorem spectator (g:Circle) (q:S3) (l:ℕ) (r j:Fin (l+1)):
    Y l (r,j) (act g q)=(g:ℂ)^(angular l j.val)*Y l (r,j) q:=by
  obtain ⟨ha,hb,hc,hd⟩:=entries g q
  change (p qa qb qc qd r.val (l-r.val)).coeff j.val (act g q)=
    (g:ℂ)^(angular l j.val)*(p qa qb qc qd r.val (l-r.val)).coeff j.val q
  rw [coeff_at,coeff_at,ha,hb,hc,hd,polynomial (Circle.coe_ne_zero _),coeff_C_mul,comp_C_mul_X_coeff]
  have er:r.val+(l-r.val)=l:=by have:=r.isLt;omega
  simp only [er,angular,zpow_sub₀ (Circle.coe_ne_zero _),zpow_mul,zpow_natCast,zpow_ofNat,inv_pow,div_eq_mul_inv];ring
def U (g:Circle):Hilb→ₗᵢ[ℂ]Hilb:=Lp.compMeasurePreservingₗᵢ ℂ (act g) (angular_preserving (iso g))
def turn (g:Circle) (f:CC):CC:=f.comp (act g).toContinuousMap
theorem U_embed (g:Circle) (f:CC):U g (embed f)=embed (turn g f):=by
  apply Lp.ext;have a:=Lp.coeFn_compMeasurePreserving (embed f) (angular_preserving (iso g))
  have b:=(angular_preserving (iso g)).quasiMeasurePreserving.ae_eq_comp (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) area f)
  exact a.trans (b.trans (ContinuousMap.coeFn_toLp (p:=2) (𝕜:=ℂ) area (turn g f)).symm)
theorem U_mode (g:Circle) (l:ℕ) (r j:Fin (l+1)):
    U g (embed (Y l (r,j)))=(g:ℂ)^(angular l j.val) • embed (Y l (r,j)):=by
  rw [U_embed,←map_smul];congr 1;ext q;exact spectator g q l r j
end AdS4CFT3.MonopoleAngularRotation
#print axioms AdS4CFT3.MonopoleAngularRotation.U_mode
#print axioms AdS4CFT3.MonopoleAngularRotation.double_angle
