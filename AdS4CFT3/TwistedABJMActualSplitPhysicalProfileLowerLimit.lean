import AdS4CFT3.TwistedABJMActualSplitDualGridLower
/-! # Full actual split microscopic energy lower limit

The result is uniform on every sequence of genuine finite-rank
controlled saddles. The compact grid's representative points are
selected by the integrable dual penalty, not by a regular-density
or Riemann-sampling hypothesis. Grid width, cell error and strict
voltage trim all vanish in the exact physical normalization.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter MeasureTheory
open AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges
open AdS4CFT3.Twisted.FlavorCertificate

theorem actual_split_physical_original_energy_liminf
    (θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(hk:0<k)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    {q:ℝ}(Q:q<Real.sqrt (2*(k:ℝ)*(actualSplitOrderedCharges θ).prod)/(3*Real.pi)):
    ∀ᶠ n:ℕ in atTop,q≤actualSplitScaledOriginalEnergy θ (Nat.succ_pos n) (S n):=by
  let D:=actualSplitOrderedCharges θ
  let V:=Real.sqrt (2*(k:ℝ)*D.prod)/(3*Real.pi)
  let Lprice:=actualSplitContinuumDualPrice D k
  let φ:=actualSplitContinuumDualPenalty D k
  let φmass:=Real.sqrt (2*(k:ℝ)*D.prod)/(6*Real.pi)
  let Δ:=V-q
  have ⟨H,O,BalD⟩:=actual_split_ordered_charges θ P Bal
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have D0:0<D.prod:=by unfold Charges.prod;rcases H with ⟨a,b,c,d⟩;positivity
  have V0:0<V:=by unfold V;positivity
  have Δ0:0<Δ:=sub_pos.mpr Q
  have Price:Lprice-φmass=V:=by
    have B:Real.sqrt (2*(k:ℝ)*D.prod)=Real.sqrt (k:ℝ)*price D:=by
      unfold price
      rw [show 2*(k:ℝ)*D.prod=(k:ℝ)*(2*D.prod) by ring,Real.sqrt_mul K0.le]
    unfold Lprice φmass V actualSplitContinuumDualPrice
    rw [B]
    ring
  let ε:=min (1/2:ℝ) (Δ/(4*V))
  have E:ε∈Set.Ioo 0 1:=⟨lt_min (by norm_num) (div_pos Δ0 (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num)⟩
  have EBound:ε*V≤Δ/4:=by
    have F:=mul_le_mul_of_nonneg_right (min_le_right (1/2:ℝ) (Δ/(4*V))) V0.le
    unfold ε
    convert F using 1 <;>field_simp [V0.ne'] <;>ring
  let b:=max D.a D.c
  let c:ℝ:=(k:ℝ)/(2*Real.pi)*b
  have W:Tendsto (fun M:ℕ=>c*actualSplitRawGridStep D k M) atTop (𝓝 0):=by
    simpa only [mul_zero] using (actual_split_raw_grid_step_zero D k).const_mul c
  obtain ⟨M,M0,Mw⟩:=((eventually_gt_atTop (0:ℕ)).and
    (W.eventually (Iio_mem_nhds (show 0<Δ/4 by positivity)))).exists
  let w:=actualSplitRawGridStep D k M
  have w0:0<w:=actual_split_raw_grid_step_pos H O K0 M0
  let η:ℝ:=Δ/(8*(M:ℝ))
  have m0:0<(M:ℝ):=by exact_mod_cast M0
  have η0:0<η:=div_pos Δ0 (by positivity)
  have ηm:(M:ℝ)*η=Δ/8:=by unfold η;field_simp [m0.ne'] <;>ring
  have Int:Integrable φ:=actual_split_continuum_penalty_integrable H O BalD K0
  have Samp(c:Fin M):∃s∈actualSplitRawGridCell D k c,
      w*φ s≤(∫t in actualSplitRawGridCell D k c,φ t)+η:=
    actual_split_dual_cell_sample φ Int w0 η0
  choose s hs hφ using Samp
  have Sum:=Finset.sum_le_sum (s:=univ) (fun i _=>hφ i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at Sum
  have I:(∑i:Fin M,∫t in actualSplitRawGridCell D k i,φ t)=φmass:=by
    have Z:∀t,actualSplitUncenteredRho D k t=0→φ t=0:=by
      intro t ht
      unfold φ actualSplitContinuumDualPenalty
      rw [ht]
      ring
    rw [actual_split_raw_grid_integral_partition H O K0 M0 φ Int Z]
    exact actual_split_continuum_penalty_mass H O BalD K0
  rw [I,ηm] at Sum
  have R:=actual_split_actual_dual_grid_lower θ P Bal hk S M0 s hs E η0
  filter_upwards [R] with n hn
  change (1-ε)*(Lprice-∑i:Fin M,w*φ (s i))-(k:ℝ)/(2*Real.pi)*w*b-(M:ℝ)*η≤_ at hn
  rw [ηm] at hn
  have A:=mul_le_mul_of_nonneg_left Sum (sub_nonneg.mpr E.2.le)
  have C:(k:ℝ)/(2*Real.pi)*w*b≤Δ/4:=by
    change c*w<Δ/4 at Mw
    unfold c at Mw
    nlinarith [Mw]
  have B:(1-ε)*(Δ/8)≤Δ/8:=mul_le_of_le_one_left (by positivity) (by linarith [E.1])
  have T:(1-ε)*(Lprice-φmass)=(1-ε)*V:=by rw [Price]
  nlinarith only [A,T,EBound,B,C,hn,Δ0,show Δ=V-q from rfl]

#print axioms actual_split_physical_original_energy_liminf
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
