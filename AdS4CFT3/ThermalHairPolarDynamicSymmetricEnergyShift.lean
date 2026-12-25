import AdS4CFT3.ThermalHairPolarDynamicCoupledEnergyCriterion

/-!
# General two-field canonical S-deformation

The z² drift-removing transformation of the actual finite-hair
chart is genuinely mixed: it cannot be represented by a diagonal
shift alone. This fully symmetric form gives exact shifted kinetic,
drift and potential blocks and transfers differentiable physical
canonical paths. The remaining spectral estimate is a concrete
Schur sign plus the physical shifted boundary energy.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex ComplexConjugate
open scoped Topology

structure SymShift where
  a : ℝ
  c : ℝ
  b : ℝ

def fullShift (S:SymShift) (u:Canonical):Canonical:=
  ⟨u.x,u.y,u.p+S.a*u.x+S.c*u.y,u.q+S.c*u.x+S.b*u.y⟩

def fullShiftBlocks (A:RealBlocks) (S T:SymShift):RealBlocks:=
  ⟨A.k11,A.k12,A.k22,
   A.d11-A.k11*S.a-A.k12*S.c,A.d12-A.k11*S.c-A.k12*S.b,
   A.d21-A.k12*S.a-A.k22*S.c,A.d22-A.k12*S.c-A.k22*S.b,
   A.v11+T.a+2*(S.a*A.d11+S.c*A.d21)-
      (A.k11*S.a^2+2*A.k12*S.a*S.c+A.k22*S.c^2),
   A.v12+T.c+S.a*A.d12+S.c*A.d22+A.d11*S.c+A.d21*S.b-
      (A.k11*S.a*S.c+A.k12*(S.a*S.b+S.c^2)+A.k22*S.c*S.b),
   A.v22+T.b+2*(S.c*A.d12+S.b*A.d22)-
      (A.k11*S.c^2+2*A.k12*S.c*S.b+A.k22*S.b^2)⟩

theorem full_shift_velocity (A:RealBlocks) (S T:SymShift) (u:Canonical):
    let v:=canonicalVelocity A u
    (⟨v.x,v.y,v.p+T.a*u.x+T.c*u.y+S.a*v.x+S.c*v.y,
      v.q+T.c*u.x+T.b*u.y+S.c*v.x+S.b*v.y⟩:Canonical)=
      canonicalVelocity (fullShiftBlocks A S T) (fullShift S u):=by
  dsimp [canonicalVelocity,fullShiftBlocks,fullShift]
  push_cast
  congr 1 <;> ring

theorem full_shift_energy (S:SymShift) (u:Canonical):
    pairEnergy (fullShift S u)=pairEnergy u+quadratic S.a S.c S.b u.x u.y:=by
  dsimp [pairEnergy,fullShift,quadratic]
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,add_zero,sub_zero]
  ring

def shiftDerivative (S:ℝ→SymShift) (r:ℝ):SymShift:=
  ⟨deriv (fun t=>(S t).a) r,deriv (fun t=>(S t).c) r,deriv (fun t=>(S t).b) r⟩

structure ShiftSmooth (R:ℝ) (S:ℝ→SymShift):Prop where
  a : ∀r>R,DifferentiableAt ℝ (fun t=>(S t).a) r
  c : ∀r>R,DifferentiableAt ℝ (fun t=>(S t).c) r
  b : ∀r>R,DifferentiableAt ℝ (fun t=>(S t).b) r

theorem full_shift_path {R:ℝ} {A:ℝ→RealBlocks} {u:ℝ→Canonical} (H:BlockPath R A u)
    {S:ℝ→SymShift} (D:ShiftSmooth R S):
    BlockPath R (fun r=>fullShiftBlocks (A r) (S r) (shiftDerivative S r))
      (fun r=>fullShift (S r) (u r)):=by
  have J (r:ℝ) (hr:R<r):=
    full_shift_velocity (A r) (S r) (shiftDerivative S r) (u r)
  constructor
  · intro r hr
    have j:=congrArg Canonical.x (J r hr)
    exact (H.xpos r hr).congr_deriv j
  · intro r hr
    have j:=congrArg Canonical.y (J r hr)
    exact (H.ypos r hr).congr_deriv j
  · intro r hr
    have a:=(D.a r hr).hasDerivAt.ofReal_comp
    have c:=(D.c r hr).hasDerivAt.ofReal_comp
    have e:=((H.ppos r hr).fun_add (a.fun_mul (H.xpos r hr))).fun_add (c.fun_mul (H.ypos r hr))
    apply e.congr_deriv
    have eq:=congrArg Canonical.p (J r hr)
    change _=_ at eq
    rw [←eq]
    dsimp [shiftDerivative]
    ring
  · intro r hr
    have c:=(D.c r hr).hasDerivAt.ofReal_comp
    have b:=(D.b r hr).hasDerivAt.ofReal_comp
    have e:=((H.qpos r hr).fun_add (c.fun_mul (H.xpos r hr))).fun_add (b.fun_mul (H.ypos r hr))
    apply e.congr_deriv
    have eq:=congrArg Canonical.q (J r hr)
    change _=_ at eq
    rw [←eq]
    dsimp [shiftDerivative]
    ring

theorem full_shift_faithful (S:SymShift) (u:Canonical)
    (X:(fullShift S u).x=0) (Y:(fullShift S u).y=0)
    (P:(fullShift S u).p=0) (Q:(fullShift S u).q=0):
    u.x=0 ∧ u.y=0 ∧ u.p=0 ∧ u.q=0:=by
  change u.x=0 at X
  change u.y=0 at Y
  dsimp [fullShift] at P Q
  rw [X,Y,mul_zero,mul_zero,add_zero,add_zero] at P Q
  exact ⟨X,Y,P,Q⟩

theorem positive_deformed_potential_exclusion {R:ℝ} {A:ℝ→RealBlocks} {u:ℝ→Canonical} (H:BlockPath R A u)
    {S:ℝ→SymShift} (D:ShiftSmooth R S)
    (K:∀r>R,0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11)
    (V:∀r>R,let B:=fullShiftBlocks (A r) (S r) (shiftDerivative S r)
      0<B.v11 ∧ 0<B.v22-B.v12^2/B.v11)
    (ir:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) (𝓝[>]R) (𝓝 0))
    (uv:Tendsto (fun r=>pairEnergy (fullShift (S r) (u r))) atTop (𝓝 0)):
    ∀r>R,(u r).x=0 ∧ (u r).y=0 ∧ (u r).p=0 ∧ (u r).q=0:=by
  have P:=full_shift_path H D
  have K':∀r>R,0<(fullShiftBlocks (A r) (S r) (shiftDerivative S r)).k11 ∧
      0<(fullShiftBlocks (A r) (S r) (shiftDerivative S r)).k22-
        (fullShiftBlocks (A r) (S r) (shiftDerivative S r)).k12^2/
        (fullShiftBlocks (A r) (S r) (shiftDerivative S r)).k11:=K
  intro r hr
  obtain ⟨x,y,p,q⟩:=zero_energy_ends_block_exclusion P K' V ir uv r hr
  exact full_shift_faithful (S r) (u r) x y p q

#print axioms full_shift_velocity
#print axioms full_shift_path
#print axioms positive_deformed_potential_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
