import AdS4CFT3.ThermalHairHomogeneousStaticPhysicalHorizonSourceJacobian

/-! # A singular true source Jacobian obstructs a differentiable nonlinear local inverse

A differentiable left inverse forces the derivative to be injective,
by differentiating the actual local composition identity. In two
physical horizon controls, determinant zero gives a nontrivial kernel
vector of the actual source Jacobian. Hence at a canonical static
critical point no differentiable local inverse to independent
(T,Robin source) coordinates exists. This is a local chart obstruction
and does not establish nonlinear instability or failure of topological
invertibility at a singular point.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Filter
open scoped Topology

theorem realThermalJacobian_has_nonzero_kernel {ta tJ ja jJ:ℝ}
    (Z:ta*jJ-tJ*ja=0):
    ∃v:ℝ×ℝ,v≠0∧realThermalJacobian ta tJ ja jJ v=0:=by
  by_cases H:ta≠0∨tJ≠0
  · refine ⟨(tJ,-ta),?_,?_⟩
    · intro e
      have e1:tJ=0:=congrArg Prod.fst e
      have e2:-ta=0:=congrArg Prod.snd e
      exact H.elim (fun n=>n (neg_eq_zero.mp e2)) (fun n=>n e1)
    · apply Prod.ext
      · simp [realThermalJacobian,smul_eq_mul]
        ring
      · simp [realThermalJacobian,smul_eq_mul]
        linear_combination -Z
  · have a0:ta=0:=by exact not_ne_iff.mp (fun a=>H (Or.inl a))
    have j0:tJ=0:=by exact not_ne_iff.mp (fun a=>H (Or.inr a))
    by_cases K:ja≠0∨jJ≠0
    · refine ⟨(jJ,-ja),?_,?_⟩
      · intro e
        have e1:jJ=0:=congrArg Prod.fst e
        have e2:-ja=0:=congrArg Prod.snd e
        exact K.elim (fun n=>n (neg_eq_zero.mp e2)) (fun n=>n e1)
      · apply Prod.ext <;> simp [realThermalJacobian,smul_eq_mul,a0,j0] <;> ring
    · have a1:ja=0:=not_ne_iff.mp (fun a=>K (Or.inl a))
      have j1:jJ=0:=not_ne_iff.mp (fun a=>K (Or.inr a))
      refine ⟨(1,0),by simp,?_⟩
      simp [realThermalJacobian,a0,j0,a1,j1]

theorem realThermalJacobian_det_nonzero_of_differentiable_local_left_inverse
    {F G:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {ta tJ ja jJ:ℝ}
    (H:HasFDerivAt F (realThermalJacobian ta tJ ja jJ) x)
    (Q:DifferentiableAt ℝ G (F x))
    (E:∀ᶠ y in 𝓝 x,G (F y)=y):
    ta*jJ-tJ*ja≠0:=by
  intro Z
  obtain ⟨v,vn,v0⟩:=realThermalJacobian_has_nonzero_kernel Z
  have J:=Q.hasFDerivAt.comp x H
  have Ee:(fun y:ℝ×ℝ=>y)=ᶠ[𝓝 x] (G ∘ F):=E.mono fun _ ey=>ey.symm
  have J' := J.congr_of_eventuallyEq Ee
  have eq:=J'.unique (hasFDerivAt_id x)
  have ev:=congrArg (fun L:(ℝ×ℝ)→L[ℝ](ℝ×ℝ)=>L v) eq
  change fderiv ℝ G (F x) (realThermalJacobian ta tJ ja jJ v)=v at ev
  rw [v0,map_zero] at ev
  exact vn ev.symm

theorem canonical_det_nonzero_of_horizon_source_inverse
    {F G:(ℝ×ℝ)→(ℝ×ℝ)} {x:ℝ×ℝ} {ta tJ ja jJ p u:ℝ}
    (D:DifferentiableAt ℝ F x)
    (Ha:HasDerivAt (fun s=>F (s,x.2)) (ta,ja) x.1)
    (HR:HasDerivAt (fun s=>F (x.1,s)) (-p*ta+u*tJ,-p*ja+u*jJ) x.2)
    (Q:DifferentiableAt ℝ G (F x))
    (E:∀ᶠ y in 𝓝 x,G (F y)=y):
    ta*jJ-tJ*ja≠0:=by
  have H:=real_source_jacobian_from_horizon_partials D Ha HR
  have N:=realThermalJacobian_det_nonzero_of_differentiable_local_left_inverse H Q E
  rw [horizon_source_jacobian_det] at N
  exact fun z=>N (by rw [z,mul_zero])

#print axioms realThermalJacobian_det_nonzero_of_differentiable_local_left_inverse
#print axioms canonical_det_nonzero_of_horizon_source_inverse
end AdS4CFT3.Scalar.Thermal.Homogeneous
