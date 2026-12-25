import AdS4CFT3.D4FluxActualCoexactFormLayers

/-! # True Haar Green form for exterior derivative and coexact Laplacian

The scalar orbital Green identity plus the actual exterior
creation/contraction adjoints give the full derivative adjoint
on every true ambient radial-kernel tangential form, not only
on the harmonic modes. Both projected Euler terms are exactly
radial contractions and hence vanish; the codifferential is
minus the actual ambient divergence. The radius-adjusted
tangentially projected spherical derivative has the same
pairing with tangent test forms because normal wedge is
orthogonal to tangency. Thus its actual positive coexact
Laplacian is symmetric and its energy exactly the squared
Haar tangent derivative norm on polynomial representatives. -/
noncomputable section
namespace AdS4CFT3.D4FluxActualHaarDeRhamLaplacianGreen
open D4FluxAmbientFormOscillator (Axis degree exterior codiff radial wedgeRadial euler compose_apply c_radial)
open D4FluxAmbientFormGradeShift (degree_p degree_radial)
open D4FluxActualAmbientExteriorForms (Form actual)
open D4FluxActualHaarFormHilbertRestriction (H restrict restrict_radius)
open D4FluxActualHaarExteriorAdjoint (wedge_contract coordinate_adjoint normal_adjoint)
open D4FluxActualHaarFormGradientAdjoint (gradOp grad_apply grad_adjoint grad_contraction_sum)
open D4FluxActualSphericalFormHodgeLaplacian (sphereD sphereD_apply sphereD_tangent sphereD_grade sphereLap)
open scoped InnerProductSpace

theorem derivative_adjoint (p:ℕ) {T U:Form}
    (hT:degree actual T=(p:ℂ) • T) (hU:degree actual U=((p+1:ℕ):ℂ) • U) (hR:radial actual U=0):
    inner ℂ (restrict (p+1) (exterior actual T)) (restrict (p+1) U)=
      -inner ℂ (restrict p T) (restrict p (codiff actual U)):=by
  have each (i:Axis):
      inner ℂ (restrict (p+1) (actual.w i (actual.p i T))) (restrict (p+1) U)=
        -inner ℂ (restrict p T) (restrict p (gradOp i (actual.c i U)))+
          (7:ℂ)*inner ℂ (restrict p T) (restrict p (actual.x i (actual.c i U)))+
          inner ℂ (restrict p (euler actual T)) (restrict p (actual.x i (actual.c i U))):=by
    have hP:degree actual (actual.p i T)=(p:ℂ) • actual.p i T:=by rw [degree_p,hT,map_smul]
    rw [wedge_contract p i hP hU]
    rw [show actual.p i T=gradOp i T+actual.x i (euler actual T) by rw [grad_apply,sub_add_cancel],
      map_add,inner_add_left,grad_adjoint,coordinate_adjoint]
  rw [exterior,compose_apply,map_sum,sum_inner]
  simp only [each,Finset.sum_add_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,←inner_sum,←map_sum]
  rw [grad_contraction_sum]
  have R:(∑i:Axis,actual.x i (actual.c i U))=radial actual U:=by
    simp only [radial,compose_apply,actual.xc]
  have E:radial actual (euler actual U)=0:=by
    have K:=D4FluxAmbientFormGradeShift.euler_radial actual U
    rw [hR,map_zero,add_zero] at K
    exact K.symm
  rw [R,hR,E,sub_zero,map_zero,inner_zero_right]
  simp
theorem sphereD_adjoint (p:ℕ) {T U:Form}
    (hT:degree actual T=(p:ℂ) • T) (hU:degree actual U=((p+1:ℕ):ℂ) • U) (hR:radial actual U=0):
    inner ℂ (restrict (p+1) (sphereD T)) (restrict (p+1) U)=
      inner ℂ (restrict p T) (restrict p (-(codiff actual U))):=by
  have hD:degree actual (radial actual (exterior actual T))=(p:ℂ) • radial actual (exterior actual T):=by
    rw [degree_radial,D4FluxAmbientFormGradeShift.degree_exterior,hT,map_smul,map_add,map_smul]
    module
  rw [sphereD_apply,map_sub,inner_sub_left,restrict_radius,normal_adjoint p hD hU,hR,map_zero,
    inner_zero_right,sub_zero,derivative_adjoint p hT hU hR,map_neg,inner_neg_right]
theorem laplace_green (p:ℕ) {T U:Form}
    (hT:degree actual T=(p:ℂ) • T) (hU:degree actual U=(p:ℂ) • U):
    inner ℂ (restrict p T) (restrict p (sphereLap U))=
      inner ℂ (restrict (p+1) (sphereD T)) (restrict (p+1) (sphereD U)):=by
  have E:degree actual (sphereD U)=((p+1:ℕ):ℂ) • sphereD U:=by
    push_cast
    exact sphereD_grade hU
  rw [sphereD_adjoint p hT E (sphereD_tangent U)]
  rfl
theorem laplace_symmetric (p:ℕ) {T U:Form}
    (hT:degree actual T=(p:ℂ) • T) (hU:degree actual U=(p:ℂ) • U):
    inner ℂ (restrict p (sphereLap T)) (restrict p U)=
      inner ℂ (restrict p T) (restrict p (sphereLap U)):=by
  calc
    _=star (inner ℂ (restrict p U) (restrict p (sphereLap T))):=(inner_conj_symm _ _).symm
    _=star (inner ℂ (restrict (p+1) (sphereD U)) (restrict (p+1) (sphereD T))):=
      congrArg star (laplace_green p hU hT)
    _=inner ℂ (restrict (p+1) (sphereD T)) (restrict (p+1) (sphereD U)):=inner_conj_symm _ _
    _=_:=(laplace_green p hT hU).symm
theorem laplace_energy (p:ℕ) {T:Form} (hT:degree actual T=(p:ℂ) • T):
    inner ℂ (restrict p T) (restrict p (sphereLap T))=
      (‖restrict (p+1) (sphereD T)‖:ℂ)^2:=by
  rw [laplace_green p hT hT,inner_self_eq_norm_sq_to_K]
  rfl
theorem no_exact_nonzero_coexact (p:ℕ) {T U:Form}
    (hT:degree actual T=(p:ℂ) • T)
    (hU:degree actual U=((p+1:ℕ):ℂ) • U) (hR:radial actual U=0) (hC:codiff actual U=0)
    (h:(restrict (p+1) (sphereD T))=restrict (p+1) U):
    restrict (p+1) U=0:=by
  have E:=sphereD_adjoint p hT hU hR
  rw [h,hC,neg_zero,map_zero,inner_zero_right] at E
  exact inner_self_eq_zero.mp E
end D4FluxActualHaarDeRhamLaplacianGreen
#print axioms AdS4CFT3.D4FluxActualHaarDeRhamLaplacianGreen.derivative_adjoint
#print axioms AdS4CFT3.D4FluxActualHaarDeRhamLaplacianGreen.laplace_green
