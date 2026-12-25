import AdS4CFT3.DiskQESAngularExactWeakAreaLocalEllipticity
import AdS4CFT3.DiskQESAngularRadialSignedQuadraticState
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Nonconvex small-source QES has positive physical second variation
For the actual signed quadratic state model, the exact
generalized entropy second variation on a complete
physical periodic direction is
A''[u](v,v)/ε + λ‖Jv‖².
The true small radial source finite-slope Hessian bound
A''≥‖v‖²/3, together with the actual height contraction
‖Jv‖≤‖v‖ and ε|λ|<1/4, yields positive second
variation for every nonzero physical direction.
This is local along each physical line, not a claim of
global convexity or coercivity; the negative-state model
indeed has no global lower bound as already proved.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

theorem physical_local_quadratic_state_line_deriv (F : DiskGradientL2) (l : ℝ)
    (z w : DiskGradientL2) (s : ℝ):
    HasDerivAt (fun c:ℝ=>physicalLocalQuadraticStateEntropy F l (z+c • w))
      (inner ℝ (physicalLocalQuadraticStateForce F l z) w+l*inner ℝ w w*s) s := by
  have E:(fun c:ℝ=>physicalLocalQuadraticStateEntropy F l (z+c • w))=
      fun c=>physicalLocalQuadraticStateEntropy F l z+c*inner ℝ (physicalLocalQuadraticStateForce F l z) w+
        (l*inner ℝ w w/2)*c^2:=funext (physical_local_quadratic_state_line_expansion F l z w)
  rw [E]
  have L:=(((hasDerivAt_id s).mul_const (inner ℝ (physicalLocalQuadraticStateForce F l z) w)).const_add
    (physicalLocalQuadraticStateEntropy F l z)).add
      (((hasDerivAt_id s).pow 2).const_mul (l*inner ℝ w w/2))
  convert L using 1
  · funext c; rfl
  · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul,mul_one]
    ring

theorem actual_signed_quadratic_generalized_entropy_line_deriv {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (l eps : ℝ)
    (u v : periodicPhysicalClosure H P) (s : ℝ):
    deriv (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l)
      (u+c • v) eps) s=
      deriv (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)) s/eps+
      inner ℝ (physicalLocalQuadraticStateForce F l (periodicHeightOperator H P u)) (periodicHeightOperator H P v)+
        l*‖periodicHeightOperator H P v‖^2*s := by
  let z:=periodicHeightOperator H P u
  let w:=periodicHeightOperator H P v
  have A:HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1))
      (deriv (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)) s) s:=by
    have E:HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u.1+s • v.1+c • v.1))
      (actualWeakAreaDirectionalVariation (u.1+s • v.1) v.1) (s-s):=by
      rw [sub_self]
      exact actual_weak_area_first_variation (u.1+s • v.1) v.1
    have H0:HasDerivAt (fun c:ℝ=>c-s) 1 s:=(hasDerivAt_id s).sub_const s
    have D:=E.comp_of_eq s H0 rfl
    have L:(fun c:ℝ=>weakPhysicalAreaDefect (u.1+s • v.1+(c-s) • v.1))=
        (fun c=>weakPhysicalAreaDefect (u.1+c • v.1)):=by
      funext c
      congr 1
      module
    change HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u.1+s • v.1+(c-s) • v.1))
      (actualWeakAreaDirectionalVariation (u.1+s • v.1) v.1*1) s at D
    rw [L,mul_one] at D
    rw [actual_weak_area_deriv_on_line]
    exact D
  have B:=physical_local_quadratic_state_line_deriv F l z w s
  have C:=(A.div_const eps).add B
  have E:(fun c:ℝ=>actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l) (u+c • v) eps)=
      fun c=>weakPhysicalAreaDefect (u.1+c • v.1)/eps+
        physicalLocalQuadraticStateEntropy F l (z+c • w):=by
    funext c
    unfold actualExactWeakGeneralizedEntropy
    rw [map_add,map_smul]
    rfl
  rw [E]
  change HasDerivAt (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)/eps+physicalLocalQuadraticStateEntropy F l (z+c • w))
    (deriv (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)) s/eps+(inner ℝ (physicalLocalQuadraticStateForce F l z) w+l*inner ℝ w w*s)) s at C
  rw [C.deriv,real_inner_self_eq_norm_sq]
  change _=_
  unfold z w
  ring

theorem actual_signed_quadratic_generalized_entropy_second_variation {h : ℝ→ℝ→ℝ}
    (H : PhysicalFiniteGraph h) (P : CirclePeriodicGraph h) (F : DiskGradientL2) (l eps : ℝ)
    (u v : periodicPhysicalClosure H P):
    HasDerivAt (fun s:ℝ=>deriv (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l)
      (u+c • v) eps) s)
      (actualWeakAreaSecondVariation u.1 v.1/eps+l*‖periodicHeightOperator H P v‖^2) 0 := by
  rw [show (fun s:ℝ=>deriv (fun c:ℝ=>actualExactWeakGeneralizedEntropy H P (physicalLocalQuadraticStateEntropy F l)
    (u+c • v) eps) s)=fun s=>deriv (fun c:ℝ=>weakPhysicalAreaDefect (u.1+c • v.1)) s/eps+
      inner ℝ (physicalLocalQuadraticStateForce F l (periodicHeightOperator H P u)) (periodicHeightOperator H P v)+
        l*‖periodicHeightOperator H P v‖^2*s from funext (actual_signed_quadratic_generalized_entropy_line_deriv H P F l eps u v)]
  have A:=((actual_weak_area_second_variation u.1 v.1).div_const eps).add_const
    (inner ℝ (physicalLocalQuadraticStateForce F l (periodicHeightOperator H P u)) (periodicHeightOperator H P v))
  have B:=((hasDerivAt_id (0:ℝ)).const_mul (l*‖periodicHeightOperator H P v‖^2))
  convert A.add B using 1
  · funext c; rfl
  · simp

theorem actual_signed_small_radial_qes_positive_second_variation {eps l : ℝ} {F0 : ℝ→ℝ}
    (S : SmallRadialQuadraticState eps F0 |l|) (v : RadialHeightBall)
    (w : periodicPhysicalClosure
      (radial_affine_graph_physical (radial_general_feedback_affine_source (radial_signed_quadratic_response S) v))
      (radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1))) (W : w≠0):
    let T:=radial_general_feedback_affine_source (radial_signed_quadratic_response S) v
    let H:=radial_affine_graph_physical T
    let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
    let u:=radialAffineExactWeakQES T
    0<actualWeakAreaSecondVariation u.1 w.1/eps+l*‖periodicHeightOperator H P w‖^2 := by
  dsimp only
  let T:=radial_general_feedback_affine_source (radial_signed_quadratic_response S) v
  let H:=radial_affine_graph_physical T
  let P:=radial_affine_graph_periodic eps (radialQuadraticSource F0 l v.1)
  let u:=radialAffineExactWeakQES T
  have A:=actual_half_source_radial_area_second_variation_lower T ((radial_signed_quadratic_response S).halfSmall v) w.1
  have D:=periodic_height_operator_norm_bound H P w
  have B:‖periodicHeightOperator H P w‖^2≤‖w‖^2:=(sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr D
  have E:eps*|l|<1/4:=by
    have K:=radial_quadratic_feedback_contraction_factor S
    linarith only [K]
  have N:0<‖w‖:=norm_pos_iff.mpr W
  have C:0≤eps*|l|:=mul_nonneg S.epsPos.le (abs_nonneg _)
  have A0:‖w‖^2/3≤actualWeakAreaSecondVariation u.1 w.1:=A
  have B0: -(eps*|l|)*‖w‖^2≤eps*l*‖periodicHeightOperator H P w‖^2:=by
    have K:=mul_le_mul_of_nonneg_left B C
    have L:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (neg_abs_le l) S.epsPos.le)
      (sq_nonneg ‖periodicHeightOperator H P w‖)
    nlinarith only [K,L]
  have D0:=mul_pos (show 0<(1/3:ℝ)-eps*|l| by linarith only [E]) (sq_pos_of_pos N)
  have Z:0<actualWeakAreaSecondVariation u.1 w.1+eps*l*‖periodicHeightOperator H P w‖^2:=by
    nlinarith only [A0,B0,D0]
  have L:0<(actualWeakAreaSecondVariation u.1 w.1+eps*l*‖periodicHeightOperator H P w‖^2)/eps:=
    div_pos Z S.epsPos
  change 0<actualWeakAreaSecondVariation u.1 w.1/eps+l*‖periodicHeightOperator H P w‖^2
  convert L using 1
  field_simp [S.epsPos.ne']

#print axioms actual_signed_quadratic_generalized_entropy_second_variation
#print axioms actual_signed_small_radial_qes_positive_second_variation
end AdS4CFT3.DiskQES.Angular
