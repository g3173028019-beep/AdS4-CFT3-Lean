import AdS4CFT3.ThermalHairPolarDynamicKineticEnergy
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A coupled dynamical Hamiltonian S-deformation energy criterion

The exact new finite-hair canonical kinetic block is symmetric
but not diagonal. This general two-pair energy identity retains
that kinetic mixing and arbitrary real drift. A diagonal real
momentum shift changes the potential by the exact Riccati
combination V+S′+S D+DᵀS−S K S. If the resulting potential is
strictly positive and the shifted physical flux has zero values
at both ends, then every canonical component is zero.
For the actual finite-hair dynamics, the remaining task is to
identify and bound the adjoint momentum block and these flux ends;
this theorem does not assert that those hypotheses always hold.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
open Set Filter Complex ComplexConjugate
open scoped Topology

structure RealBlocks where
  k11 : ℝ
  k12 : ℝ
  k22 : ℝ
  d11 : ℝ
  d12 : ℝ
  d21 : ℝ
  d22 : ℝ
  v11 : ℝ
  v12 : ℝ
  v22 : ℝ

structure Canonical where
  x : ℂ
  y : ℂ
  p : ℂ
  q : ℂ

def canonicalVelocity (A : RealBlocks) (u : Canonical):Canonical:=
  ⟨A.d11*u.x+A.d12*u.y+A.k11*u.p+A.k12*u.q,
   A.d21*u.x+A.d22*u.y+A.k12*u.p+A.k22*u.q,
   A.v11*u.x+A.v12*u.y-A.d11*u.p-A.d21*u.q,
   A.v12*u.x+A.v22*u.y-A.d12*u.p-A.d22*u.q⟩

def shiftCanonical (a b : ℝ) (u : Canonical):Canonical:=
  ⟨u.x,u.y,u.p+a*u.x,u.q+b*u.y⟩

def shiftedBlocks (A : RealBlocks) (a b a' b' : ℝ):RealBlocks:=
  ⟨A.k11,A.k12,A.k22,A.d11-A.k11*a,A.d12-A.k12*b,
    A.d21-A.k12*a,A.d22-A.k22*b,
    A.v11+a'+2*a*A.d11-a^2*A.k11,
    A.v12+a*A.d12+b*A.d21-a*b*A.k12,
    A.v22+b'+2*b*A.d22-b^2*A.k22⟩

theorem shifted_velocity_exact (A : RealBlocks) (a b a' b' : ℝ) (u : Canonical):
    let v:=canonicalVelocity A u
    (⟨v.x,v.y,v.p+a'*u.x+a*v.x,v.q+b'*u.y+b*v.y⟩ : Canonical)=
      canonicalVelocity (shiftedBlocks A a b a' b') (shiftCanonical a b u):=by
  dsimp [canonicalVelocity,shiftedBlocks,shiftCanonical]
  push_cast
  congr 1 <;> ring

def pairEnergy (u : Canonical):ℝ:=(conj u.x*u.p+conj u.y*u.q).re
def quadratic (a b c : ℝ) (u v : ℂ):ℝ:=
  a*normSq u+2*b*(conj u*v).re+c*normSq v

theorem exact_canonical_energy_density (A : RealBlocks) (u : Canonical):
    let v:=canonicalVelocity A u
    (conj v.x*u.p+conj u.x*v.p+conj v.y*u.q+conj u.y*v.q).re=
      quadratic A.k11 A.k12 A.k22 u.p u.q+quadratic A.v11 A.v12 A.v22 u.x u.y:=by
  dsimp [canonicalVelocity,quadratic]
  simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,Complex.normSq_apply]
  ring

theorem real_quadratic_square {a b c : ℝ} (an : a≠0) (u v : ℂ):
    quadratic a b c u v=a*normSq (u+(b/a:ℝ)*v)+(c-b^2/a)*normSq v:=by
  unfold quadratic
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,Complex.conj_im,zero_mul,sub_zero,add_zero]
  field_simp [an] <;> ring

theorem real_quadratic_strict {a b c : ℝ} (ap : 0<a) (hp : 0<c-b^2/a) (u v : ℂ):
    0≤quadratic a b c u v ∧ (quadratic a b c u v=0 ↔ u=0 ∧ v=0):=by
  rw [real_quadratic_square ap.ne']
  have h:0≤a*normSq (u+(b/a:ℝ)*v):=mul_nonneg ap.le (normSq_nonneg _)
  have j:0≤(c-b^2/a)*normSq v:=mul_nonneg hp.le (normSq_nonneg _)
  refine ⟨add_nonneg h j,?_⟩
  constructor
  · intro e
    have v0:v=0:=normSq_eq_zero.mp ((mul_eq_zero.mp (show (c-b^2/a)*normSq v=0 by linarith)).resolve_left hp.ne')
    have u0:u+(b/a:ℝ)*v=0:=normSq_eq_zero.mp ((mul_eq_zero.mp (show a*normSq (u+(b/a:ℝ)*v)=0 by linarith)).resolve_left ap.ne')
    rw [v0,mul_zero,add_zero] at u0
    exact ⟨u0,v0⟩
  · rintro ⟨e,f⟩;simp [e,f]

structure BlockPath (R : ℝ) (A : ℝ→RealBlocks) (u : ℝ→Canonical) : Prop where
  xpos : ∀r>R,HasDerivAt (fun t=>(u t).x) (canonicalVelocity (A r) (u r)).x r
  ypos : ∀r>R,HasDerivAt (fun t=>(u t).y) (canonicalVelocity (A r) (u r)).y r
  ppos : ∀r>R,HasDerivAt (fun t=>(u t).p) (canonicalVelocity (A r) (u r)).p r
  qpos : ∀r>R,HasDerivAt (fun t=>(u t).q) (canonicalVelocity (A r) (u r)).q r

theorem block_energy_jet {R : ℝ} {A : ℝ→RealBlocks} {u : ℝ→Canonical}
    (H : BlockPath R A u) {r : ℝ} (hr : R<r):
    HasDerivAt (fun t=>pairEnergy (u t))
      (quadratic (A r).k11 (A r).k12 (A r).k22 (u r).p (u r).q+
       quadratic (A r).v11 (A r).v12 (A r).v22 (u r).x (u r).y) r:=by
  have X:=((H.xpos r hr).star).fun_mul (H.ppos r hr)
  have Y:=((H.ypos r hr).star).fun_mul (H.qpos r hr)
  have j:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt r (X.fun_add Y)
  apply j.congr_deriv
  change (conj (canonicalVelocity (A r) (u r)).x*(u r).p+
    conj (u r).x*(canonicalVelocity (A r) (u r)).p+
    (conj (canonicalVelocity (A r) (u r)).y*(u r).q+
     conj (u r).y*(canonicalVelocity (A r) (u r)).q)).re=_
  rw [←add_assoc]
  exact exact_canonical_energy_density (A r) (u r)

theorem zero_energy_ends_block_exclusion {R : ℝ} {A : ℝ→RealBlocks} {u : ℝ→Canonical}
    (H : BlockPath R A u)
    (K : ∀r>R,0<(A r).k11 ∧ 0<(A r).k22-(A r).k12^2/(A r).k11)
    (V : ∀r>R,0<(A r).v11 ∧ 0<(A r).v22-(A r).v12^2/(A r).v11)
    (ir : Tendsto (fun r=>pairEnergy (u r)) (𝓝[>]R) (𝓝 0))
    (uv : Tendsto (fun r=>pairEnergy (u r)) atTop (𝓝 0)):
    ∀r>R,(u r).x=0 ∧ (u r).y=0 ∧ (u r).p=0 ∧ (u r).q=0:=by
  let F:=fun r=>pairEnergy (u r)
  have nn(r : ℝ)(hr : R<r):0≤quadratic (A r).k11 (A r).k12 (A r).k22 (u r).p (u r).q+
       quadratic (A r).v11 (A r).v12 (A r).v22 (u r).x (u r).y:=
    add_nonneg (real_quadratic_strict (K r hr).1 (K r hr).2 _ _).1
      (real_quadratic_strict (V r hr).1 (V r hr).2 _ _).1
  have mono:MonotoneOn F (Ioi R):=by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi R)
      (fun r h=>(block_energy_jet H h).continuousAt.continuousWithinAt)
    · intro r h;rw [interior_Ioi] at h;exact (block_energy_jet H h).differentiableAt.differentiableWithinAt
    · intro r h;rw [interior_Ioi] at h;rw [(block_energy_jet H h).deriv];exact nn r h
  have zero(r : ℝ)(hr : R<r):F r=0:=by
    apply le_antisymm
    · apply ge_of_tendsto uv
      filter_upwards [eventually_gt_atTop r] with t h
      exact mono hr (hr.trans h) h.le
    · apply le_of_tendsto ir
      filter_upwards [Ioo_mem_nhdsGT hr] with t h
      exact mono h.1 hr h.2.le
  intro r hr
  have e:HasDerivAt F 0 r:=(hasDerivAt_const r (0:ℝ)).congr_of_eventuallyEq
    (by filter_upwards [Ioi_mem_nhds hr] with t h;exact zero t h)
  have j:quadratic (A r).k11 (A r).k12 (A r).k22 (u r).p (u r).q+
    quadratic (A r).v11 (A r).v12 (A r).v22 (u r).x (u r).y=0:=
    (block_energy_jet H hr).unique e
  have A0:=real_quadratic_strict (K r hr).1 (K r hr).2 (u r).p (u r).q
  have B0:=real_quadratic_strict (V r hr).1 (V r hr).2 (u r).x (u r).y
  obtain ⟨p,q⟩:=A0.2.mp (by linarith [A0.1,B0.1])
  obtain ⟨x,y⟩:=B0.2.mp (by linarith [A0.1,B0.1])
  exact ⟨x,y,p,q⟩

#print axioms shifted_velocity_exact
#print axioms exact_canonical_energy_density
#print axioms zero_energy_ends_block_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart
