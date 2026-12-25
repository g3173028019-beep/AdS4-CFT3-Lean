import AdS4CFT3.HydroElectricRNFiniteKThroatStability
import AdS4CFT3.HydroElectricRNFiniteKThroatEFJets
import AdS4CFT3.HydroElectricRNFiniteKThroatScaledIncoming
/-!
# Quantitative true inner RN-to-AdS₂ matching

The error between the actual selected hot field and the exact
hypergeometric EF amplitude is forced by the residual of that
reference solution in the rescaled RN equation. The weighted
energy estimate controls both the field and the scaled derivative
uniformly on a finite closed throat slab from the future horizon.
-/
noncomputable section
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
open ThroatHypergeom

def residual (ε κ K c d:ℝ) (s:ℂ) (R:ℝ):ℂ:=
  (throatMetric ε κ R:ℂ)*refDD κ d s R+
   ((throatPrime ε κ R:ℂ)+2*s)*refD κ d s R-
     (V (nearCharge ε κ) K c (nearRadius ε R):ℂ)*refY κ d s R

lemma residual_at_zero {κ K c d R:ℝ} {s:ℂ}
    (H:0<κ) (X:0≤R) (S:0≤s.re) (m:V 3 K c 1=6*localMass d):
    residual 0 κ K c d s R=0:=by
  have h:=exact_reference_EF H X d S
  have e:throatMetric 0 κ R=F2 κ R:=by unfold throatMetric F2;ring
  have p:throatPrime 0 κ R=F2p κ R:=by unfold throatPrime F2p;ring
  unfold residual nearCharge nearRadius
  simp only [zero_mul,sub_zero]
  rw [e,p,m]
  push_cast
  exact h

theorem scaled_error_bound {ε κ K c d T:ℝ} {s:ℂ}
    (E:0<ε) (H:0<κ) (A:ε*κ≤3) (S:0≤s.re) (B:ε*T≤1)
    (T0:0<T) {b p l C M:ℝ} (C0:0<C) (M0:0≤M)
    (big:2*b^2+2*p≤C)
    (bound:∀R∈Ioo 0 T,
      |1+V (nearCharge ε κ) K c (nearRadius ε R)/scaledG ε κ R|≤b ∧
      |scaledGp ε κ R/scaledG ε κ R|≤p ∧ |1/scaledG ε κ R|≤l)
    (rem:∀R∈Ioo 0 T,normSq (residual ε κ K c d s R)≤M^2)
    {R:ℝ} (X:R∈Icc 0 T):
    energy R (scaledY ε κ K c s E H A S R-refY κ d s R)
      (scaledD ε κ K c s E H A S R-refD κ d s R)
      ≤ (Real.exp (C*R)-1)*(2*l^2*M^2)/C:=by
  let Y:=fun r=>scaledY ε κ K c s E H A S r-refY κ d s r
  let D:=fun r=>scaledD ε κ K c s E H A S r-refD κ d s r
  let En:=fun r=>energy r (Y r) (D r)
  let Er:=fun r=>energyRate r (scaledG ε κ r) (scaledGp ε κ r)
    (V (nearCharge ε κ) K c (nearRadius ε r)) s (Y r) (D r) (-residual ε κ K c d s r)
  have hot:=scaled_continuous (K:=K) (c:=c) E H A S B
  have cold:=ref_smooth H d S T
  have YC:ContinuousOn Y (Icc 0 T):=hot.1.sub cold.1
  have DC:ContinuousOn D (Icc 0 T):=hot.2.sub cold.2.1
  have EC:ContinuousOn En (Icc 0 T):=(Complex.continuous_normSq.comp_continuousOn YC).add
    (continuousOn_id.mul (Complex.continuous_normSq.comp_continuousOn DC))
  have init:En 0=0:=by simp [En,Y,energy,scaled_tip E H A S,ref_tip]
  have GD (r:ℝ) (R:r∈Ioo 0 T):0<scaledG ε κ r:=
    (div_pos H (by norm_num)).trans_le
      (scaled_positive E H A R.1.le ((mul_le_mul_of_nonneg_left R.2.le E.le).trans B))
  apply forced_bound T0 C0 (by positivity) EC init (dE:=Er) _ _ X
  · intro r R
    have O:=scaled_actual_ODE (K:=K) (c:=c) E H A S B R
    have J:=ref_jets H R.1.le d S
    have G0:=GD r R
    have g0:(scaledG ε κ r:ℂ)≠0:=ofReal_ne_zero.mpr G0.ne'
    have r0:(r:ℂ)≠0:=ofReal_ne_zero.mpr R.1.ne'
    refine energyD R.1 G0 (O.1.fun_sub J.1) ?_
    apply (O.2.fun_sub J.2).congr_deriv
    unfold Y D residual
    rw [(scaled_factor ε κ r).1,(scaled_factor ε κ r).2]
    push_cast
    field_simp [g0,r0] <;>ring
  · intro r R
    obtain ⟨B1,B2,B3⟩:=bound r R
    have mm:0≤En r:=add_nonneg (normSq_nonneg _) (mul_nonneg R.1.le (normSq_nonneg _))
    have Q:=rate_bound R.1.le (GD r R) S B1 B2 B3 (y:=Y r) (v:=D r)
      (r:=-residual ε κ K c d s r)
    have W:=mul_le_mul_of_nonneg_left (rem r R) (show 0≤2*l^2 by positivity)
    have L:=mul_le_mul_of_nonneg_right big mm
    have N:normSq (-residual ε κ K c d s r)=normSq (residual ε κ K c d s r):=by simp
    unfold Er;rw [N] at Q
    linarith only [Q,W,L]

end AdS4CFT3.Planar.Hydro.FiniteKStability.ThroatMatch
