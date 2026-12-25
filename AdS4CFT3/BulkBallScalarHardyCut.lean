import AdS4CFT3.BulkBallScalarHardyFlux

/-!
# Exact finite-cut radial energy and the BF endpoint

For each vertical ray in a ball, the upper flux vanishes. The lower
barrier contribution cannot be silently discarded at Δ=3/2: for the
no-log branch Φ=z√z u the limit is (3/2)H²u(0)². Thus the regulated
energy plus the UV term, rather than the bare negative-mass integrand,
is the manifestly nonnegative square.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.BulkBallGravity

theorem finite_radial_energy {Δ H ε : ℝ} (d : 0≤Δ) (ep : 0<ε) (eh : ε≤H) {f v : ℝ→ℝ}
    (D : ∀z∈Icc ε H,HasDerivAt f (v z) z)
    (M : IntervalIntegrable (fun z=>massEnergy Δ H z (f z) (v z)) volume ε H)
    (P : IntervalIntegrable (fun z=>positiveEnergy Δ H z (f z) (v z)) volume ε H) :
    (∫z in ε..H,massEnergy Δ H z (f z) (v z))+hardyFlux Δ H f ε=
      ∫z in ε..H,positiveEnergy Δ H z (f z) (v z) ∧
    0≤(∫z in ε..H,massEnergy Δ H z (f z) (v z))+hardyFlux Δ H f ε := by
  have K:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=ε) (b:=H) (fun z h=> by
    rw [uIcc_of_le eh] at h
    exact actual_hardy_derivative (lt_of_lt_of_le ep h.1) (D z h) Δ H) (M.sub P)
  rw [intervalIntegral.integral_sub M P,cap_flux_zero,zero_sub] at K
  have N:=intervalIntegral.integral_nonneg (μ:=volume) eh (fun z hz=>bulk_square_nonnegative d (ep.le.trans hz.1) hz.2 (f z) (v z))
  exact ⟨by linarith only [K],by linarith only [K,N]⟩

theorem bf_flux_exact (H : ℝ) (u : ℝ→ℝ) {z : ℝ} (Z : 0<z) :
    hardyFlux (3/2) H (fun t=>t*sqrt t*u t) z=(3/2)*(H^2-z^2)*(u z)^2 := by
  unfold hardyFlux
  field_simp [Z.ne']; ring_nf; rw [sq_sqrt Z.le]; ring

theorem bf_flux_limit (H : ℝ) {u : ℝ→ℝ} (U : ContinuousAt u 0) :
    Tendsto (hardyFlux (3/2) H (fun t=>t*sqrt t*u t)) (𝓝[>] 0) (𝓝 ((3/2)*H^2*(u 0)^2)) := by
  have C : ContinuousAt (fun z=>(3/2)*(H^2-z^2)*(u z)^2) 0 := by fun_prop
  have V : Tendsto (fun z=>(3/2)*(H^2-z^2)*(u z)^2) (𝓝[>] 0) (𝓝 ((3/2)*H^2*(u 0)^2)) := by
    simpa using (C.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  apply V.congr'; filter_upwards [self_mem_nhdsWithin] with z Z; exact (bf_flux_exact H u Z).symm

#print axioms finite_radial_energy
#print axioms bf_flux_limit
end AdS4CFT3.BulkBallGravity
