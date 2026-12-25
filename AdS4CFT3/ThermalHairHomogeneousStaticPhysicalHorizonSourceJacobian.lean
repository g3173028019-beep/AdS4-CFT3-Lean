import AdS4CFT3.ThermalHairHomogeneousStaticSourceLocalChart
import AdS4CFT3.ThermalHairHomogeneousStaticHorizonControlJacobian

/-! # Determine the source Jacobian in physical horizon coordinates from the two true tangent columns

Take a genuine differentiable nonlinear local family labelled by its
moving scalar tip and horizon radius. The two coordinate tangent
directions have Jacobi data (a,J)=(1,0) and (-p_H,kR/2).
Once their radial/thermal/BF readouts equal the actual source partial
derivatives, the entire Fréchet derivative is determined, not an
extra source-map Jacobian hypothesis. Its determinant is the genuine
canonical static determinant times kR/2. The ordinary local inverse
therefore exists exactly when the genuine two-column canonical
Jacobian is nondegenerate (for the differentiable inverse direction).
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem real_source_jacobian_from_horizon_partials
    {F:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {ta tJ ja jJ p u:ℝ}
    (D:DifferentiableAt ℝ F x)
    (Ha:HasDerivAt (fun s=>F (s,x.2)) (ta,ja) x.1)
    (HR:HasDerivAt (fun s=>F (x.1,s)) (-p*ta+u*tJ,-p*ja+u*jJ) x.2):
    HasFDerivAt F (realThermalJacobian ta (-p*ta+u*tJ) ja (-p*ja+u*jJ)) x:=by
  let L:=fderiv ℝ F x
  have H:HasFDerivAt F L x:=D.hasFDerivAt
  have aJet:HasDerivAt (fun s:ℝ=>(s,x.2)) ((1:ℝ),0) x.1:=
    (hasDerivAt_id' x.1).prodMk (hasDerivAt_const _ _)
  have RJ:HasDerivAt (fun s:ℝ=>(x.1,s)) ((0:ℝ),1) x.2:=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' x.2)
  have aH:HasFDerivAt F L (x.1,x.2):=H
  have ea:L (1,0)=(ta,ja):=by
    have Q:=aH.comp_hasDerivAt x.1 aJet
    exact Q.unique Ha
  have eR:L (0,1)=(-p*ta+u*tJ,-p*ja+u*jJ):=by
    have Q:=aH.comp_hasDerivAt x.2 RJ
    exact Q.unique HR
  apply H.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  have vdecomp:v=v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1):=by
    apply Prod.ext <;> simp
  calc
    L v=L (v.1 • ((1:ℝ),0)+v.2 • ((0:ℝ),1)):=congrArg L vdecomp
    _=v.1 • (ta,ja)+v.2 • (-p*ta+u*tJ,-p*ja+u*jJ):=by rw [map_add,map_smul,map_smul,ea,eR]
    _=realThermalJacobian ta (-p*ta+u*tJ) ja (-p*ja+u*jJ) v:=by
      apply Prod.ext <;> simp [realThermalJacobian,smul_eq_mul] <;> ring

theorem horizon_source_jacobian_det (ta tJ ja jJ p u:ℝ):
    ta*(-p*ja+u*jJ)-(-p*ta+u*tJ)*ja=u*(ta*jJ-tJ*ja):=by ring

theorem actual_nonlinear_horizon_source_inverse
    {F:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {R k ta tJ ja jJ p:ℝ}
    (Rn:R≠0) (kn:k≠0) (ne:ta*jJ-tJ*ja≠0)
    (C:ContDiffAt ℝ 1 F x)
    (Ha:HasDerivAt (fun s=>F (s,x.2)) (ta,ja) x.1)
    (HR:HasDerivAt (fun s=>F (x.1,s)) (-p*ta+(k*R/2)*tJ,-p*ja+(k*R/2)*jJ) x.2):
    let u:=k*R/2
    ∃g:(ℝ×ℝ)→(ℝ×ℝ),g (F x)=x∧
      (∀ᶠ z in 𝓝 x,g (F z)=z)∧(∀ᶠ y in 𝓝 (F x),F (g y)=y)∧
      ∃dn:ta*(-p*ja+u*jJ)-(-p*ta+u*tJ)*ja≠0,
        HasFDerivAt g ((realThermalJacobianEquiv ta (-p*ta+u*tJ) ja (-p*ja+u*jJ) dn).symm:
          (ℝ×ℝ)→L[ℝ](ℝ×ℝ)) (F x):=by
  let u:=k*R/2
  have dn:ta*(-p*ja+u*jJ)-(-p*ta+u*tJ)*ja≠0:=by
    rw [horizon_source_jacobian_det]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero kn Rn) (by norm_num)) ne
  have H:=real_source_jacobian_from_horizon_partials (C.differentiableAt (by norm_num)) Ha HR
  obtain ⟨g,e,l,r,q⟩:=actual_nonlinear_thermal_source_local_inverse dn C H
  exact ⟨g,e,l,r,dn,q⟩

#print axioms real_source_jacobian_from_horizon_partials
#print axioms actual_nonlinear_horizon_source_inverse
end AdS4CFT3.Scalar.Thermal.Homogeneous
