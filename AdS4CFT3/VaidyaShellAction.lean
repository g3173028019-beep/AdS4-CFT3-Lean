import AdS4CFT3.VaidyaDiskMeridianAction

/-!
# Nonlinear disk HRT mechanics at an ingoing null-shell crossing

On a patch with strictly monotone v use v itself as parameter. Write
u=dρ/dv, w=dz/dv and Q=u²−(1−mz³)−2w. The variational derivatives here
are those of the actual EF sheet density ρ√Q/z² throughout the spacelike
sector Q>0, including at a black-brane horizon. Neither constant time
nor a small mass expansion is imposed.
-/
noncomputable section
open Real Set Filter
namespace AdS4CFT3.VaidyaShell
open AdS4CFT3.VaidyaDisk

def q (m z u w : ℝ) := u^2-1+m*z^3-2*w
def lag (m r z u w : ℝ) := r*sqrt (q m z u w)/z^2
def pref (m r z u w : ℝ) := r/(z^2*sqrt (q m z u w))
def pRad (m r z u w : ℝ) := pref m r z u w*u
def pDepth (m r z u w : ℝ) := -pref m r z u w
def pTime (m r z u w : ℝ) := -pref m r z u w*(1-m*z^3+w)
def forceRad (m z u w : ℝ) := sqrt (q m z u w)/z^2
def forceDepth (m r z u w : ℝ) := -2*r*sqrt (q m z u w)/z^3+3*r*m/(2*sqrt (q m z u w))
def forceMass (m r z u w : ℝ) := r*z/(2*sqrt (q m z u w))

theorem ef_action (m r z u w : ℝ) : curveDensity r z u w (1+w) m=lag m r z u w := by
  unfold curveDensity lag; congr 3; unfold speedSquare q; ring

theorem source_density_positive {m r z u w : ℝ} (R : 0<r) (Z : 0<z) (Q : 0<q m z u w) :
    0<forceMass m r z u w ∧ 0<pref m r z u w := by
  have s := sqrt_pos.mpr Q; unfold forceMass pref; constructor <;> positivity

theorem action_differential {m r z u w : ℝ→ℝ} {s dm dr dz du dw : ℝ}
    (M : HasDerivAt m dm s) (R : HasDerivAt r dr s) (Z : HasDerivAt z dz s)
    (U : HasDerivAt u du s) (W : HasDerivAt w dw s)
    (Z0 : z s≠0) (P : 0<q (m s) (z s) (u s) (w s)) :
    HasDerivAt (fun η=>lag (m η) (r η) (z η) (u η) (w η))
      (forceRad (m s) (z s) (u s) (w s)*dr+forceDepth (m s) (r s) (z s) (u s) (w s)*dz+
        pRad (m s) (r s) (z s) (u s) (w s)*du+pDepth (m s) (r s) (z s) (u s) (w s)*dw+
          forceMass (m s) (r s) (z s) (u s) (w s)*dm) s := by
  let sq := fun η=>q (m η) (z η) (u η) (w η)
  have D : HasDerivAt sq (2*u s*du+dm*(z s)^3+3*m s*(z s)^2*dz-2*dw) s := by
    apply (((((U.pow 2).sub_const 1).fun_add (M.fun_mul (Z.pow 3)))).fun_sub (W.const_mul 2)).congr_deriv
    dsimp only [Pi.pow_apply]; ring
  apply ((R.fun_mul (D.sqrt P.ne')).fun_div (Z.pow 2) (pow_ne_zero 2 Z0)).congr_deriv
  dsimp only [sq,Pi.pow_apply]
  unfold forceRad forceDepth forceMass pRad pDepth pref
  field_simp [Z0,(sqrt_pos.mpr P).ne']; ring

theorem energy_legendre {m r z u w : ℝ} (Z : z≠0) (P : 0<q m z u w) :
    pRad m r z u w*u+pDepth m r z u w*w-lag m r z u w= -pTime m r z u w := by
  let S := sqrt (q m z u w)
  have s0 : 0<S := sqrt_pos.mpr P
  have S2 : S^2=q m z u w := sq_sqrt P.le
  change r/(z^2*S)*u*u+(-(r/(z^2*S)))*w-r*S/z^2= -(-(r/(z^2*S))*(1-m*z^3+w))
  field_simp [Z,s0.ne']; unfold q at S2; linear_combination (norm:=ring_nf) -r*S2

/-- At an interior stationary point, pTime changes by the local
explicit-in-v source. This is a Beltrami identity obtained from the
two Euler-Lagrange equations, and not a separately postulated charge. -/
theorem time_momentum_equation {m r z u w : ℝ→ℝ} {s dm du dw : ℝ}
    (M : HasDerivAt m dm s) (R : HasDerivAt r (u s) s) (Z : HasDerivAt z (w s) s)
    (U : HasDerivAt u du s) (W : HasDerivAt w dw s)
    (Z0 : z s≠0) (Q : 0<q (m s) (z s) (u s) (w s))
    (ER : HasDerivAt (fun v=>pRad (m v) (r v) (z v) (u v) (w v)) (forceRad (m s) (z s) (u s) (w s)) s)
    (EZ : HasDerivAt (fun v=>pDepth (m v) (r v) (z v) (u v) (w v)) (forceDepth (m s) (r s) (z s) (u s) (w s)) s) :
    HasDerivAt (fun v=>pTime (m v) (r v) (z v) (u v) (w v)) (forceMass (m s) (r s) (z s) (u s) (w s)*dm) s := by
  have dL := action_differential M R Z U W Z0 Q
  have Y := (((ER.fun_mul U).fun_add (EZ.fun_mul W)).fun_sub dL).neg
  have A := Z.continuousAt.eventually_ne Z0
  have B : ContinuousAt (fun v=>q (m v) (z v) (u v) (w v)) s := by
    unfold q; exact (((U.continuousAt.pow 2).sub continuousAt_const).add (M.continuousAt.mul (Z.continuousAt.pow 3))).sub (continuousAt_const.mul W.continuousAt)
  have B0 := B.eventually (Ioi_mem_nhds Q)
  apply (Y.congr_of_eventuallyEq ?_).congr_deriv
  · ring
  · filter_upwards [A,B0] with v Z1 B1
    simpa only [Pi.neg_apply,neg_neg] using (congrArg Neg.neg (energy_legendre (m:=m v) (r:=r v) (u:=u v) (w:=w v) Z1 B1)).symm

#print axioms action_differential
#print axioms time_momentum_equation
end AdS4CFT3.VaidyaShell
