import AdS4CFT3.D4FluxM2TorusNoether
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # The calibrated meridional Jacobi density from the M2 action

On the helical BPS frequency the reduced Lagrangian plus the exact
boundary derivative is nonpositive. On a positively oriented regular
solution its local deficit has a rank-one quadratic expansion: only
the linearization of the actual calibration defect contributes.
This probes arbitrary meridional jet variations at fixed winding, not
unrestricted transverse eleven-dimensional perturbations. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusJacobiForm
open Real Filter Set
open D4FluxM2TorusCalibration
open D4FluxM2TorusNoether (reduced action)
def slack (r θ u v w:ℝ):ℝ:=density r θ u v w (w+1/2)-calibration r θ u v w
def denom (r θ u v w:ℝ):ℝ:=g r*(density r θ u v w (w+1/2)+calibration r θ u v w)
def linearized (r θ u v w R A U V:ℝ):ℝ:=
  (2*r*u*sin θ-2*w*(1+3*r^2)*cos θ*v)*R+
  ((r^2-2*w)*cos θ*u+2*w*r*g r*sin θ*v)*A+
  (r^2-2*w)*sin θ*U-2*w*r*g r*cos θ*V
theorem action_deficit (r θ u v w:ℝ) :
    -2*w*primitiveSlope r θ u v-action r θ u v w (w+1/2) 0=slack r θ u v w := by
  rw [D4FluxM2TorusNoether.helical,mul_zero,add_zero,reduced,slack,calibration];ring
theorem nonnegative (r θ u v w:ℝ):0≤slack r θ u v w :=
  sub_nonneg.mpr ((le_abs_self _).trans (bound ..))
theorem product (r θ u v w:ℝ):slack r θ u v w*denom r θ u v w=(defect r θ u v w)^2 := by
  have nn:0≤radicand r θ u v w (w+1/2):=by rw [square];positivity [positive_g r]
  have q:density r θ u v w (w+1/2)^2=radicand r θ u v w (w+1/2):=Real.sq_sqrt nn
  rw [square] at q
  calc
    _=(density r θ u v w (w+1/2)^2-calibration r θ u v w^2)*g r:=by unfold slack denom;ring
    _=((defect r θ u v w)^2/g r)*g r:=by rw [q];ring
    _=_:=div_mul_cancel₀ _ (positive_g r).ne'
theorem quotient {r θ u v w:ℝ} (nz:denom r θ u v w≠0) :
    slack r θ u v w=(defect r θ u v w)^2/denom r θ u v w :=
  (eq_div_iff nz).mpr (product ..)
theorem on_shell {r θ u v w:ℝ} (d:defect r θ u v w=0) (c:0<calibration r θ u v w) :
    denom r θ u v w=2*g r*calibration r θ u v w ∧ slack r θ u v w=0 := by
  have sq:=(saturated ..).mpr ⟨d,c.le⟩
  exact ⟨by rw [denom,sq];ring,by rw [slack,sq,sub_self]⟩
theorem jet {r θ u v:ℝ→ℝ} {R A U V t:ℝ} (w:ℝ) (dr:HasDerivAt r R t)
    (dθ:HasDerivAt θ A t) (du:HasDerivAt u U t) (dv:HasDerivAt v V t) :
    HasDerivAt (fun z=>defect (r z) (θ z) (u z) (v z) w)
      (linearized (r t) (θ t) (u t) (v t) w R A U V) t := by
  have a:=((((dr.pow 2).sub_const (2*w)).mul dθ.sin).mul du)
  have b:=(((((dr.const_mul (2*w)).mul ((dr.pow 2).const_add 1)).mul dθ.cos).mul dv))
  convert a.sub b using 1 <;> first |rfl|(unfold linearized g;simp only [Pi.mul_apply,Pi.pow_apply,Nat.reduceSub,pow_one,Nat.cast_ofNat];ring)
theorem denom_cont {X:Type*} [TopologicalSpace X] {x:X} {r θ u v:X→ℝ} (w:ℝ)
    (R:ContinuousAt r x) (A:ContinuousAt θ x) (U:ContinuousAt u x) (V:ContinuousAt v x) :
    ContinuousAt (fun z=>denom (r z) (θ z) (u z) (v z) w) x := by
  have gp:ContinuousAt (fun z=>g (r z)) x:=continuousAt_const.add (R.pow 2)
  have line:ContinuousAt (fun z=>lineSq (r z) (u z) (v z)) x:=
    ((U.pow 2).div gp (positive_g _).ne').add ((R.pow 2).mul (V.pow 2))
  have azm:ContinuousAt (fun z=>az (r z) (θ z)) x:=(R.pow 2).mul ((Real.continuous_sin.continuousAt.comp A).pow 2)
  have rad:ContinuousAt (fun z=>radicand (r z) (θ z) (u z) (v z) w (w+1/2)) x:=
    line.mul ((gp.mul (azm.add continuousAt_const)).sub (continuousAt_const.mul azm))
  have pp:ContinuousAt (fun z=>primitiveSlope (r z) (θ z) (u z) (v z)) x:=
    (U.mul (Real.continuous_cos.continuousAt.comp A)).sub ((R.mul V).mul (Real.continuous_sin.continuousAt.comp A))
  have cal:ContinuousAt (fun z=>calibration (r z) (θ z) (u z) (v z) w) x:=
    (continuousAt_const.mul pp).add (((R.pow 3).mul V).mul (Real.continuous_sin.continuousAt.comp A))
  exact gp.mul ((Real.continuous_sqrt.continuousAt.comp rad).add cal)
theorem second_variation {r θ u v:ℝ→ℝ} {R A U V w:ℝ} (dr:HasDerivAt r R 0)
    (dθ:HasDerivAt θ A 0) (du:HasDerivAt u U 0) (dv:HasDerivAt v V 0)
    (d:defect (r 0) (θ 0) (u 0) (v 0) w=0)
    (c:0<calibration (r 0) (θ 0) (u 0) (v 0) w) :
    Tendsto (fun t:ℝ=>slack (r t) (θ t) (u t) (v t) w/t^2)
      (nhdsWithin 0 ({0}:Set ℝ)ᶜ)
      (nhds ((linearized (r 0) (θ 0) (u 0) (v 0) w R A U V)^2/
        (2*g (r 0)*calibration (r 0) (θ 0) (u 0) (v 0) w))) := by
  let D:=fun t=>defect (r t) (θ t) (u t) (v t) w
  let B:=fun t=>denom (r t) (θ t) (u t) (v t) w
  have d0:D 0=0:=d
  have dz:Tendsto (fun t:ℝ=>D t/t) (nhdsWithin 0 ({0}:Set ℝ)ᶜ)
      (nhds (linearized (r 0) (θ 0) (u 0) (v 0) w R A U V)):=by
    apply (jet w dr dθ du dv).tendsto_slope.congr
    intro t;rw [slope_def_field];simp only [d,sub_zero];rfl
  have bc:ContinuousAt B 0:=denom_cont w dr.continuousAt dθ.continuousAt du.continuousAt dv.continuousAt
  have bs:B 0=2*g (r 0)*calibration (r 0) (θ 0) (u 0) (v 0) w:=(on_shell d c).1
  have b0:B 0≠0:=by rw [bs];exact (mul_pos (mul_pos (by norm_num) (positive_g _)) c).ne'
  rw [←bs]
  apply ((dz.pow 2).div (bc.tendsto.mono_left nhdsWithin_le_nhds) b0).congr'
  filter_upwards [(bc.eventually_ne b0).filter_mono nhdsWithin_le_nhds] with t nz
  change (D t/t)^2/B t=slack (r t) (θ t) (u t) (v t) w/t^2
  rw [quotient nz];unfold D B;ring
theorem kernel {r θ u v w R A U V:ℝ} (c:0<calibration r θ u v w) :
    (linearized r θ u v w R A U V)^2/(2*g r*calibration r θ u v w)=0 ↔
      linearized r θ u v w R A U V=0 := by
  simp [(mul_pos (mul_pos (by norm_num : 0<(2:ℝ)) (positive_g r)) c).ne']
end AdS4CFT3.D4FluxM2TorusJacobiForm
#print axioms AdS4CFT3.D4FluxM2TorusJacobiForm.second_variation
