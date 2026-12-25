import AdS4CFT3.TwistedABJMActualSplitFrozenMarkSum
/-! # Actual trimmed physical continuum trial has vanishing freezing error

For every fixed balanced positive four-flavor split, positive level,
and fixed strict trimming ε∈(0,1), the true physical continuum voltage
trial is globally Lipschitz after subtracting the actual angle center.
On any sequence of actual split controlled saddles, including their
final real common shift, the exact microscopic variable-midpoint
interaction differs from the one-color frozen interaction by a sum
whose N√N-normalized absolute error tends to zero. This hypothesis
on the test marks is constructed from the actual continuum profile,
not assumed as external asymptotic regularity.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Set Filter

theorem actual_split_trimmed_trial_frozen_mark_limit(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:∑i:Fin 4,θ i=2*Real.pi){k:ℕ}(K:0<k)
    {ε:ℝ}(E:ε∈Set.Ioo 0 1)
    (S:∀n:ℕ,ActualSplitControlledSaddle (n+1) k (actualSplitLowerAngle θ)
      (actualSplitUpperAngle θ) (actualSplitAngleCenter θ))
    (shift:ℕ→ℝ):
    Tendsto (fun n:ℕ=>actualSplitFrozenMarkError (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitCommonShift (S n).x (shift n)) (actualSplitTrimmedNaturalVoltage θ k ε)/
      (((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 0):=by
  have K0:0<(k:ℝ):=by exact_mod_cast K
  obtain ⟨C,C0,L⟩:=actual_split_trimmed_natural_voltage_lipschitz θ P Bal K0 E
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  have Par:=actual_split_centered_parameters θ P Bal
  have D:-d∈actualSplitAllowedAngles a b:=Par.2
  let f:=actualSplitTrimmedNaturalVoltage θ k ε
  have F:∀t,f t∈actualSplitAllowedAngles a b:=actual_split_trimmed_natural_voltage_allowed θ P Bal K0 E
  let M:=4*C*Real.sqrt (actualSplitPhysicalCap k/actualSplitInteriorKernelFloor b (-d))/Real.pi
  have U(n:ℕ):actualSplitFrozenMarkError a b (actualSplitCommonShift (S n).x (shift n)) f/
      (((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))≤M/Real.sqrt (Real.sqrt ((n+1:ℕ):ℝ)):=
    actual_split_actual_frozen_mark_scaled (Nat.succ_pos n) Par.1 D (S n) (shift n) f F C C0 L
  have N:Tendsto (fun n:ℕ=>((n+1:ℕ):ℝ)) atTop atTop:=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have Q:Tendsto (fun n:ℕ=>Real.sqrt (Real.sqrt ((n+1:ℕ):ℝ))) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp N)
  have H:Tendsto (fun n:ℕ=>M/Real.sqrt (Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 0):=
    tendsto_const_nhds.div_atTop Q
  change Tendsto (fun n:ℕ=>actualSplitFrozenMarkError a b (actualSplitCommonShift (S n).x (shift n)) f/
      (((n+1:ℕ):ℝ)*Real.sqrt ((n+1:ℕ):ℝ))) atTop (𝓝 0)
  exact squeeze_zero' (Eventually.of_forall (fun n=>div_nonneg
    (sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>abs_nonneg _))) (by positivity)))
    (Eventually.of_forall U) H

#print axioms actual_split_trimmed_trial_frozen_mark_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
