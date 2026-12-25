import AdS4CFT3.ThermalHairPolarConstraintTangency
import AdS4CFT3.ThermalHairPolarSeedProjectedEvolution

/-!
# Four projected derivatives plus the genuine constraint imply all five

The missing lapse derivative is not supplied. Reconstruct the lapse
from the four differentiable projected observations using the local
nonzero Schur coefficient. The scalar directional Bianchi identity
then says the entire error is precisely this coefficient times the
lapse error. It must vanish. This closes the geometric seed equations
before any conformal-boundary or source determinant is used.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
open Set Filter Complex Window
open scoped Topology

theorem missing_differentiable {x : ℝ} {A w : ℝ→Cell} {v : Cell}
    (row : ∀i,DifferentiableAt ℝ (fun t=>A t i) x)
    (n : A x 0+A x 1≠0) (zero : ∀ᶠ t in 𝓝 x,dot (A t) (w t)=0) (J : ProjectedRows w x v) :
    DifferentiableAt ℝ (fun t=>w t 0) x :=by
  have dn:∀ᶠ t in 𝓝 x,A t 0+A t 1≠0:=((row 0).continuousAt.add (row 1).continuousAt).eventually_ne n
  have f:=(((((row 1).mul J.currentDifference.differentiableAt).add ((row 2).mul J.size.differentiableAt)).add
    ((row 3).mul J.scalar.differentiableAt)).add ((row 4).mul J.normal.differentiableAt)).neg.div ((row 0).add (row 1)) n
  apply f.congr_of_eventuallyEq
  filter_upwards [zero,dn] with t z k using reconstruction (A t) (w t) k z

set_option maxHeartbeats 750000 in
theorem all_five_from_projected {x : ℝ} {d s Z p b M : ℝ→ℂ} {γ : ℂ} (G : GeometricJet x d s Z p b M γ)
    (rn : (x:ℂ)≠0) (sn : s x≠0) (Zn : Z x≠0) (lam z : ℂ) {w : ℝ→Cell}
    (reg : gap x (d x) (s x) (Z x) (p x) γ lam z≠0)
    (c : ∀ᶠ r : ℝ in 𝓝 x,residual r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0)
    (P : ProjectedRows w x (polynomialVelocity x (d x) (s x) (Z x) (p x) (b x) (M x) γ lam z (w x))) :
    HasDerivAt w (polynomialVelocity x (d x) (s x) (Z x) (p x) (b x) (M x) γ lam z (w x)) x :=by
  let A:=rowCurve d s Z p b γ lam z
  let V:=polynomialVelocity x (d x) (s x) (Z x) (p x) (b x) (M x) γ lam z (w x)
  have n:A x 0+A x 1≠0:=source_rank rn sn (d x) (Z x) (p x) (b x) γ lam z reg
  have row (i : Fin 5):DifferentiableAt ℝ (fun t=>A t i) x:=(rowJet_derivative G lam z i).differentiableAt
  have h:=missing_differentiable row n c P
  let H:=deriv (fun t=>w t 0) x
  let v:=pack H (V 1-V 0+H) (V 2) (V 3) (V 4)
  have j₀ : HasDerivAt (fun t=>w t 0) H x:=h.hasDerivAt
  have j₁ : HasDerivAt (fun t=>w t 1) (V 1 - V 0 + H) x:=by
    apply (P.currentDifference.fun_add j₀).congr_of_eventuallyEq
    filter_upwards with t;ring
  have J (i : Fin 5) : HasDerivAt (fun t=>w t i) (v i) x:=by
    fin_cases i
    · exact j₀
    · exact j₁
    · exact P.size
    · exact P.scalar
    · exact P.normal
  have D:=residual_with_error G rn sn Zn lam z J
  have zero:HasDerivAt (fun t=>dot (A t) (w t)) 0 x:=(hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq c
  have e:=D.unique zero
  have eq:dot (A x) (w x)=0:=c.self_of_nhds
  change transport x (d x) (s x) (Z x) (p x) γ z*dot (A x) (w x)+dot (A x) (fun i=>v i-V i)=0 at e
  rw [eq,mul_zero,zero_add] at e
  have hv:H=V 0:=by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (A x 0+A x 1)*(H-V 0)=0 from ?_)).resolve_left n
    dsimp [dot,v,pack] at e;linear_combination (norm:=ring) e
  apply hasDerivAt_pi.mpr;intro i
  have q:v i=V i:=by fin_cases i <;> dsimp [v,pack] <;> first | rfl | rw [hv] <;> ring
  exact (J i).congr_deriv q

#print axioms missing_differentiable
#print axioms all_five_from_projected
end AdS4CFT3.Scalar.Thermal.Polar.Flux.ConstraintLift
