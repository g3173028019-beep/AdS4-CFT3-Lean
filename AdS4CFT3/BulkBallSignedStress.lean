import AdS4CFT3.BulkBallOffcenterInjectivity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Signed inhomogeneous stress and the physical off-center ball readout

For an integrable signed proper energy density divided by z⁴,
the off-center vacuum modular signal is injective almost everywhere.
The proof separates positive and negative densities as finite
measures; no pointwise energy condition is imposed. On a physical
AdS slice the remaining coefficient in Cartesian volume coordinates
is π L⁴/R. This includes arbitrary spatial/angular dependence;
it is independent of any gravitational field equation.
-/
noncomputable section
open Real Set MeasureTheory
open scoped Topology NNReal ENNReal
namespace AdS4CFT3.BulkBallTomography

def signedBall (m : Measure HalfSpace) (f : HalfSpace→ℝ) (a b R : ℝ) :=
  ∫p,f p*hinge (R^2) (distanceSq a b p) ∂m
def modularSignal (L : ℝ) (m : Measure HalfSpace) (f : HalfSpace→ℝ) (a b R : ℝ) :=
  π*L^4/R*signedBall m f a b R
def posMass (m : Measure HalfSpace) (f : HalfSpace→ℝ) :=
  m.withDensity (fun x=>ENNReal.ofReal (f x))

theorem weighted_integrable {m : Measure HalfSpace} {f : HalfSpace→ℝ} (F : Integrable f m) (a b R : ℝ) :
    Integrable (fun p=>f p*hinge (R^2) (distanceSq a b p)) m := by
  apply F.mul_bdd (c:=R^2) (Measurable.aestronglyMeasurable (by have K:=(distance_cont a b).measurable; unfold hinge; fun_prop))
  apply ae_of_all; intro p
  rw [norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (distance_nonneg a b p)) (sq_nonneg _)

theorem positive_readout {m : Measure HalfSpace} {f : HalfSpace→ℝ} (F : Integrable f m) (a b R : ℝ) :
    ballSignal (posMass m f) a b R=signedBall m (fun p=>max (f p) 0) a b R := by
  unfold ballSignal observable posMass signedBall
  rw [integral_withDensity_eq_integral_toReal_smul₀ (F.aemeasurable.ennreal_ofReal) (.of_forall fun _=>ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal',smul_eq_mul]

theorem positive_negative_split {m : Measure HalfSpace} {f : HalfSpace→ℝ} (F : Integrable f m) (a b R : ℝ) :
    signedBall m f a b R=ballSignal (posMass m f) a b R-ballSignal (posMass m (fun p=> -f p)) a b R := by
  have NF : Integrable (fun p=> -f p) m := F.neg
  rw [positive_readout F,positive_readout NF]
  unfold signedBall; rw [←integral_sub (weighted_integrable F.pos_part _ _ _) (weighted_integrable F.neg_part _ _ _)]
  apply integral_congr_ae; apply ae_of_all; intro p; dsimp only []
  rw [←sub_mul,max_zero_sub_max_neg_zero_eq_self]

theorem signed_kernel {m : Measure HalfSpace} {f : HalfSpace→ℝ} (F : Integrable f m)
    (data : ∀a b R,0<R→signedBall m f a b R=0) : f=ᵐ[m] 0 := by
  haveI : IsFiniteMeasure (posMass m f) := isFiniteMeasure_withDensity_ofReal F.hasFiniteIntegral
  haveI : IsFiniteMeasure (posMass m (fun p=> -f p)) := isFiniteMeasure_withDensity_ofReal F.neg.hasFiniteIntegral
  have H : posMass m f=posMass m (fun p=> -f p) := by
    apply all_offcenter_balls_identify; intro a b R P
    exact sub_eq_zero.mp ((positive_negative_split F a b R).symm.trans (data a b R P))
  have B : (∫⁻x,ENNReal.ofReal (f x) ∂m)≠∞ := by
    have C:=measure_ne_top (posMass m f) univ
    simpa [posMass,withDensity_apply _ MeasurableSet.univ] using C
  have D:=(withDensity_eq_iff F.aemeasurable.ennreal_ofReal F.neg.aemeasurable.ennreal_ofReal B).mp H
  filter_upwards [D] with p hp
  have V:=congrArg ENNReal.toReal hp
  change ENNReal.toReal (ENNReal.ofReal (f p))=ENNReal.toReal (ENNReal.ofReal (-f p)) at V
  simp only [ENNReal.toReal_ofReal'] at V
  have q:=max_zero_sub_max_neg_zero_eq_self (f p); rw [V,sub_self] at q
  exact q.symm

theorem physical_signals_identify {m : Measure HalfSpace} {f g : HalfSpace→ℝ}
    (F : Integrable f m) (G : Integrable g m) {L : ℝ} (lp : 0<L)
    (data : ∀a b R,0<R→modularSignal L m f a b R=modularSignal L m g a b R) : f=ᵐ[m] g := by
  have K : ∀a b R,0<R→signedBall m (fun x=>f x-g x) a b R=0 := by
    intro a b R R0
    have U:=data a b R R0; unfold modularSignal at U
    have Z : π*L^4/R≠0 := by positivity
    have Q:=(mul_right_inj' Z).mp U
    unfold signedBall at Q ⊢
    have Eq : (fun x=> (f x-g x)*hinge (R^2) (distanceSq a b x))=
        fun x=>f x*hinge (R^2) (distanceSq a b x)-g x*hinge (R^2) (distanceSq a b x) := by funext x; ring
    rw [Eq,integral_sub (weighted_integrable F _ _ _) (weighted_integrable G _ _ _),Q,sub_self]
  have E:=signed_kernel (F.sub G) K
  filter_upwards [E] with p P; exact sub_eq_zero.mp P

#print axioms signed_kernel
#print axioms physical_signals_identify
end AdS4CFT3.BulkBallTomography
