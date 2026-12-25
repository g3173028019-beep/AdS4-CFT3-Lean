import AdS4CFT3.ThermalHairHomogeneousExactModeLinearization
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.RealDeriv

/-!
# True nonstatic homogeneous Einstein–KG scalar master equation

The exact time-dependent areal Einstein variation fixes
f=delta F=-2 gamma r F p v for every z != 0, and
rho'=2 gamma r p v', where delta D = D rho.
Here S=DF, p=background phi', v=delta phi. The true linear
radial KG density is

    r² [S v' + (D f + S rho) p].

Using the actual background KG identity
(r² S p)'=r² D b and the lapse perturbation derivative,
the rho and v' terms cancel exactly. The remaining genuine
radial Sturm–Liouville master is

    (r² S v')' =
      [z² r²/S + r² D M + 2 gamma (r³ S p²)'] v.

Both directions of this reduction are proved from the
actual derivative rows. The static case is excluded from
the nonstatic momentum constraint rather than being
silently assigned zero thermal charge.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Homogeneous
open Set Filter Complex
open scoped Topology

structure BackgroundJets (R:ℝ) (γ:ℂ) (d s p b:ℝ→ℂ):Prop where
  radius : 0<R
  lapse_ne : ∀r>R,d r≠0
  speed_ne : ∀r>R,s r≠0
  lapse : ∀r>R,HasDerivAt d (γ*(r:ℂ)*d r*(p r)^2) r
  speedDiff : ∀r>R,DifferentiableAt ℝ s r
  gradientDiff : ∀r>R,DifferentiableAt ℝ p r
  KG : ∀r>R,HasDerivAt (fun t:ℝ=>(t:ℂ)^2*s t*p t) ((r:ℂ)^2*d r*b r) r

def black (d s:ℝ→ℂ) (r:ℝ):ℂ:=s r/d r
def backgroundMomentum (s p:ℝ→ℂ) (r:ℝ):ℂ:=(r:ℂ)^2*s r*p r
def backreaction (s p:ℝ→ℂ) (r:ℝ):ℂ:=(r:ℂ)^3*s r*(p r)^2
def scalarMomentum (s u:ℝ→ℂ) (r:ℝ):ℂ:=(r:ℂ)^2*s r*u r

def linearKGMomentum (d s p f ρ u:ℝ→ℂ) (r:ℝ):ℂ:=
  (r:ℂ)^2*(s r*u r+(d r*f r+s r*ρ r)*p r)

def masterLoad (γ z:ℂ) (d s p M v:ℝ→ℂ) (r:ℝ):ℂ:=
  (z^2*(r:ℂ)^2/s r+(r:ℂ)^2*d r*M r+2*γ*deriv (backreaction s p) r)*v r

structure NonstaticConstraintRows (R:ℝ) (γ z:ℂ) (d s p f ρ v u:ℝ→ℂ):Prop where
  scalar : ∀r>R,HasDerivAt v (u r) r
  momentum : ∀r>R,z*(f r+2*γ*(r:ℂ)*black d s r*p r*v r)=0
  density : ∀r>R,HasDerivAt ρ (2*γ*(r:ℂ)*p r*u r) r

def ActualLinearKGRow (R:ℝ) (γ z:ℂ) (d s p b M f ρ v u:ℝ→ℂ):Prop:=
  ∀r>R,HasDerivAt (linearKGMomentum d s p f ρ u)
    (z^2*(r:ℂ)^2/s r*v r+(r:ℂ)^2*d r*(b r*ρ r+M r*v r)) r

def HomogeneousMasterRow (R:ℝ) (γ z:ℂ) (d s p M v u:ℝ→ℂ):Prop:=
  ∀r>R,HasDerivAt (scalarMomentum s u) (masterLoad γ z d s p M v r) r

theorem nonstatic_black_variation_solved {R:ℝ} {γ z:ℂ} {d s p f ρ v u:ℝ→ℂ}
    (H:NonstaticConstraintRows R γ z d s p f ρ v u) (zn:z≠0)
    {r:ℝ} (hr:R<r):
    f r= -2*γ*(r:ℂ)*black d s r*p r*v r:=by
  have E:=(mul_eq_zero.mp (H.momentum r hr)).resolve_left zn
  linear_combination E

theorem background_backreaction_differentiable {R:ℝ} {γ:ℂ} {d s p b:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) {r:ℝ} (hr:R<r):
    DifferentiableAt ℝ (backreaction s p) r:=by
  have I:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 r:=by simpa using (hasDerivAt_id' r).ofReal_comp
  exact ((I.differentiableAt.fun_pow 3).fun_mul (G.speedDiff r hr)).fun_mul
    ((G.gradientDiff r hr).fun_pow 2)

theorem actual_KG_momentum_eliminated {R:ℝ} {γ z:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) (H:NonstaticConstraintRows R γ z d s p f ρ v u)
    (zn:z≠0) {r:ℝ} (hr:R<r):
    linearKGMomentum d s p f ρ u r=
      scalarMomentum s u r+backgroundMomentum s p r*ρ r-2*γ*backreaction s p r*v r:=by
  unfold linearKGMomentum scalarMomentum backgroundMomentum backreaction
  rw [nonstatic_black_variation_solved H zn hr]
  unfold black
  field_simp [G.lapse_ne r hr] <;> ring

theorem actual_lapse_backreaction_derivative {R:ℝ} {γ z:ℂ} {d s p b f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) (H:NonstaticConstraintRows R γ z d s p f ρ v u)
    {r:ℝ} (hr:R<r):
    HasDerivAt (fun t=>backgroundMomentum s p t*ρ t-2*γ*(backreaction s p t*v t))
      ((r:ℂ)^2*d r*b r*ρ r-2*γ*deriv (backreaction s p) r*v r) r:=by
  have K:HasDerivAt (backgroundMomentum s p) ((r:ℂ)^2*d r*b r) r:=G.KG r hr
  have W:HasDerivAt (backreaction s p) (deriv (backreaction s p) r) r:=
    (background_backreaction_differentiable G hr).hasDerivAt
  apply (((K.fun_mul (H.density r hr)).fun_sub
    ((W.fun_mul (H.scalar r hr)).const_mul (2*γ))).congr_deriv)
  unfold backgroundMomentum backreaction
  ring

theorem true_nonstatic_homogeneous_master_equivalence
    {R:ℝ} {γ z:ℂ} {d s p b M f ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b)
    (H:NonstaticConstraintRows R γ z d s p f ρ v u) (zn:z≠0):
    ActualLinearKGRow R γ z d s p b M f ρ v u↔
      HomogeneousMasterRow R γ z d s p M v u:=by
  have eq(r:ℝ)(hr:R<r):linearKGMomentum d s p f ρ u=ᶠ[𝓝 r]
      (fun t=>scalarMomentum s u t+
        (backgroundMomentum s p t*ρ t-2*γ*(backreaction s p t*v t))):=by
    filter_upwards [Ioi_mem_nhds hr] with t ht
    rw [actual_KG_momentum_eliminated G H zn ht]
    ring
  constructor
  · intro L r hr
    have K:=(L r hr).congr_of_eventuallyEq (eq r hr).symm
    have J:=actual_lapse_backreaction_derivative G H hr
    have E:=K.fun_sub J
    apply (E.congr_of_eventuallyEq (Eventually.of_forall (fun t=>by ring))).congr_deriv
    unfold masterLoad
    ring
  · intro L r hr
    have J:=actual_lapse_backreaction_derivative G H hr
    have E:=(L r hr).fun_add J
    apply (E.congr_of_eventuallyEq (eq r hr)).congr_deriv
    unfold masterLoad
    ring

/-- The scalar master reconstructs the true nonstatic radial
Einstein constraints and KG equation once the lapse variation
has the required derivative. Its residual constant is a time
normalization choice, not a second propagating degree of freedom. -/
theorem reconstruct_homogeneous_nonstatic_master
    {R:ℝ} {γ z:ℂ} {d s p b M ρ v u:ℝ→ℂ}
    (G:BackgroundJets R γ d s p b) (zn:z≠0)
    (V:∀r>R,HasDerivAt v (u r) r)
    (L:∀r>R,HasDerivAt ρ (2*γ*(r:ℂ)*p r*u r) r)
    (K:HomogeneousMasterRow R γ z d s p M v u):
    let f:=fun r:ℝ=> -2*γ*(r:ℂ)*black d s r*p r*v r
    NonstaticConstraintRows R γ z d s p f ρ v u∧
      ActualLinearKGRow R γ z d s p b M f ρ v u:=by
  let f:=fun r:ℝ=> -2*γ*(r:ℂ)*black d s r*p r*v r
  have H:NonstaticConstraintRows R γ z d s p f ρ v u:=
    ⟨V,fun r hr=>by dsimp [f];ring,L⟩
  exact ⟨H,(true_nonstatic_homogeneous_master_equivalence G H zn).mpr K⟩

#print axioms actual_KG_momentum_eliminated
#print axioms true_nonstatic_homogeneous_master_equivalence
#print axioms reconstruct_homogeneous_nonstatic_master
end AdS4CFT3.Scalar.Thermal.Homogeneous
