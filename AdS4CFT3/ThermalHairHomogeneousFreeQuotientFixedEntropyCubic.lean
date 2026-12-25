import AdS4CFT3.ThermalHairHomogeneousFreeQuotientHorizonChart

/-! # Fixed-radius scalar curvature of the true free-radius cubic source expansion

The actual old free-radius quotient response has physical BF
ratio χ=χ_ref−log R + a² P(a²,c), with
1−R⁻²=a²c. At fixed physical R and nonzero a the shape parameter
must vary as c(t)=a²c/t². Thus the physical mixed-source slope on
a source-free branch is proportional to

   −2 a² [P+a² P_s−c P_c].

The known actual leading free-radius response is affine in c at
s=0, P(0,c)=−B₄−2c S_overlap. The c-sensitive contributions cancel
in this fixed-radius curvature, leaving B₄. This is the literal
cubic response formula, with the true C¹ response function as
input, not a postulated fourth-order energy Hessian.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

def freeQuotientFixedRadiusShape (a c t:ℝ):ℝ:=a^2*c/t^2

def freeQuotientFixedRadiusControl (a c t:ℝ):ℝ×ℝ:=(t^2,freeQuotientFixedRadiusShape a c t)

def freeQuotientFixedEntropyCurvatureCoeff (P:(ℝ×ℝ)→ℝ) (a c:ℝ):ℝ:=
  P (a^2,c)+a^2*fderiv ℝ P (a^2,c) (1,0)-c*fderiv ℝ P (a^2,c) (0,1)

theorem free_quotient_fixed_radius_shape_base {a c:ℝ} (an:a≠0):
    freeQuotientFixedRadiusShape a c a=c:=by unfold freeQuotientFixedRadiusShape;field_simp [an]

theorem free_quotient_fixed_radius_shape_constant {a c t:ℝ} (tn:t≠0):
    t^2*freeQuotientFixedRadiusShape a c t=a^2*c:=by unfold freeQuotientFixedRadiusShape;field_simp [tn]

theorem free_quotient_fixed_radius_exact {a c t:ℝ} (tn:t≠0):
    freeQuotientHorizonRadius t (freeQuotientFixedRadiusShape a c t)=freeQuotientHorizonRadius a c:=by
  simp [freeQuotientHorizonRadius,free_quotient_fixed_radius_shape_constant tn]

theorem free_quotient_fixed_radius_shape_derivative {a c:ℝ} (an:a≠0):
    HasDerivAt (freeQuotientFixedRadiusShape a c) (-2*c/a) a:=by
  have A:HasDerivAt (fun t:ℝ=>t^2) (2*a) a:=by simpa using (hasDerivAt_id' a).fun_pow 2
  apply ((hasDerivAt_const a (a^2*c)).fun_div A (pow_ne_zero 2 an)).congr_deriv
  field_simp [an] <;> ring

theorem free_quotient_fixed_radius_source_ratio_derivative
    {P:(ℝ×ℝ)→ℝ} {a c χref:ℝ} (an:a≠0)
    (D:DifferentiableAt ℝ P (a^2,c)):
    HasDerivAt (fun t=>χref+t^2*P (freeQuotientFixedRadiusControl a c t))
      (2*a*freeQuotientFixedEntropyCurvatureCoeff P a c) a:=by
  let L:=fderiv ℝ P (a^2,c)
  have base:freeQuotientFixedRadiusControl a c a=(a^2,c):=Prod.ext rfl (free_quotient_fixed_radius_shape_base an)
  have K:HasDerivAt (freeQuotientFixedRadiusControl a c) (2*a,-2*c/a) a:=by
    have A:HasDerivAt (fun t:ℝ=>t^2) (2*a) a:=by simpa [pow_one] using (hasDerivAt_id' a).fun_pow 2
    exact A.prodMk (free_quotient_fixed_radius_shape_derivative an)
  have D0:HasFDerivAt P L (freeQuotientFixedRadiusControl a c a):=by rw [base];exact D.hasFDerivAt
  have Q:=D0.comp_hasDerivAt a K
  have H:=(((hasDerivAt_id' a).fun_pow 2).fun_mul Q).const_add χref
  apply H.congr_deriv
  simp [Function.comp_apply,base]
  have E:((2*a,-(2*c)/a):ℝ×ℝ)=(2*a) • ((1:ℝ),0)+(-(2*c)/a) • ((0:ℝ),1):=by apply Prod.ext <;> simp
  rw [E,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  unfold freeQuotientFixedEntropyCurvatureCoeff
  change _=2*a*(P (a^2,c)+a^2*L (1,0)-c*L (0,1))
  field_simp [an] <;> ring

theorem free_quotient_fixed_entropy_coeff_negative_near_bald
    {P:(ℝ×ℝ)→ℝ} {c₀ B₄ L:ℝ} (Bp:0<B₄)
    (D:ContDiffAt ℝ 1 P (0,c₀))
    (base:∀ᶠ c in 𝓝 c₀,P (0,c)= -B₄-2*c*L):
    ∀ᶠ z in 𝓝 ((0:ℝ),c₀),freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2<0:=by
  have cJet:HasDerivAt (fun c:ℝ=>((0:ℝ),c)) ((0:ℝ),1) c₀:=(hasDerivAt_const c₀ 0).prodMk (hasDerivAt_id' c₀)
  have C:=((D.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt c₀ cJet)
  have Q:HasDerivAt (fun c:ℝ=> -B₄-2*c*L) (-2*L) c₀:=by
    apply ((hasDerivAt_const c₀ (-B₄)).fun_sub (((hasDerivAt_id' c₀).const_mul 2).mul_const L)).congr_deriv
    ring
  have Q0:HasDerivAt (fun c:ℝ=>P (0,c)) (-2*L) c₀:=Q.congr_of_eventuallyEq base
  have dc:=C.unique Q0
  let X:=fun z:ℝ×ℝ=>(z.1^2,z.2)
  have X0:X (0,c₀)=(0,c₀):=by simp [X]
  have Xc:ContinuousAt X (0,c₀):=by unfold X;fun_prop
  have p0:P (0,c₀)= -B₄-2*c₀*L:=base.self_of_nhds
  have pc:ContinuousAt P (X (0,c₀)):=by rw [X0];exact D.continuousAt
  have CP:ContinuousAt (P ∘ X) (0,c₀):=pc.comp Xc
  have jC:ContinuousAt (fderiv ℝ P) (X (0,c₀)):=by rw [X0];exact D.continuousAt_fderiv (by norm_num)
  have JC:=jC.comp Xc
  have aC:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ P (X z) (1,0)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((1:ℝ),0)).continuous.continuousAt).comp JC
  have cC:ContinuousAt (fun z:ℝ×ℝ=>fderiv ℝ P (X z) (0,1)) (0,c₀):=
    ((ContinuousLinearMap.apply ℝ ℝ ((0:ℝ),1)).continuous.continuousAt).comp JC
  have H:ContinuousAt (fun z:ℝ×ℝ=>freeQuotientFixedEntropyCurvatureCoeff P z.1 z.2) (0,c₀):=by
    change ContinuousAt (fun z:ℝ×ℝ=>(P ∘ X) z+z.1^2*fderiv ℝ P (X z) (1,0)-z.2*fderiv ℝ P (X z) (0,1)) _
    fun_prop
  have Z:freeQuotientFixedEntropyCurvatureCoeff P 0 c₀= -B₄:=by
    simp [freeQuotientFixedEntropyCurvatureCoeff,p0,dc]
    ring
  exact H.tendsto.eventually (Iio_mem_nhds (show freeQuotientFixedEntropyCurvatureCoeff P 0 c₀<0 by rw [Z];linarith))

#print axioms free_quotient_fixed_radius_source_ratio_derivative
#print axioms free_quotient_fixed_entropy_coeff_negative_near_bald
end AdS4CFT3.Scalar.Thermal.Homogeneous
