import AdS4CFT3.BulkBallScalarHardyCut

/-! In contrast with BF saturation, the normalizable branch above
Δ=3/2 loses its UV Hardy flux; the threshold exponent is exactly 2Δ−3. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.BulkBallGravity

theorem normalizable_hardy_flux (Δ H : ℝ) (u : ℝ→ℝ) {z : ℝ} (Z : 0<z) :
    hardyFlux Δ H (fun t=>t^Δ*u t) z=
      Δ*(H^2-z^2)*z^(2*Δ-3)*(u z)^2 := by
  have J : z^(2*Δ)=(z^Δ)^2 := by rw [mul_comm (2:ℝ),Real.rpow_mul Z.le,Real.rpow_two]
  unfold hardyFlux
  rw [Real.rpow_sub Z,J,show z^(3:ℝ)=z^3 from Real.rpow_natCast z 3]; ring

theorem above_bf_flux_vanishes {Δ : ℝ} (d : 3/2<Δ) (H : ℝ) {u:ℝ→ℝ} (U : ContinuousAt u 0) :
    Tendsto (hardyFlux Δ H (fun t=>t^Δ*u t)) (𝓝[>] 0) (𝓝 0) := by
  have X : 0<2*Δ-3 := by linarith only [d]
  have C : ContinuousAt (fun z:ℝ=>Δ*(H^2-z^2)*z^(2*Δ-3)*(u z)^2) 0 :=
    (((continuousAt_const.mul (continuousAt_const.sub (continuousAt_id.pow 2))).mul
      (Real.continuous_rpow_const X.le).continuousAt).mul (U.pow 2))
  have V : Tendsto (fun z:ℝ=>Δ*(H^2-z^2)*z^(2*Δ-3)*(u z)^2) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.zero_rpow X.ne'] using (C.continuousWithinAt (s:=Ioi (0:ℝ))).tendsto
  apply V.congr'; filter_upwards [self_mem_nhdsWithin] with z Z; exact (normalizable_hardy_flux Δ H u Z).symm

#print axioms above_bf_flux_vanishes
end AdS4CFT3.BulkBallGravity
