import AdS4CFT3.BulkScalarPacketFractionalMeasure

/-!
# True three-volume and radius-flow realization for alternate bulk data

The improved scalar Hamiltonian converges on the common UV plane;
the limiting integrand need not extend continuously to that plane.
We separately establish absolute integrability in the physical wedge
and compare the two limits using finite-cut Fubini. Only then do we
move the limiting volume to a reference half-ball for shape variations.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.ScalarPacket.Shape
open BulkBallGravity

theorem alternate_density_integrable (U : CauchyData) {d R : ℝ} (D : 1/2<d) (rp : 0<R) (a b : ℝ) :
    IntegrableOn (fun p:Point=>squareDensity U d (capHeight a b R p.1) p.1 p.2) (openWedge a b R) := by
  have I:=power_integrable_on_rectangle (a:=a) (b:=b) (by linarith only [D] : -1<2*d-2) rp
  have C : Continuous (fun p:Point=>bracket U d (capHeight a b R p.1) p.1 p.2) :=
    bracket_cont U d ((height_cont a b R).comp continuous_fst) continuous_fst continuous_snd
  exact (I.mul_continuousOn C.continuousOn (compact_cap a b R)).mono_set (wedge_in_cap rp a b)

theorem alternate_volume_readout (U : CauchyData) {d R L : ℝ} (D : 1/2<d) (rp : 0<R) (lp : 0<L)
    (a b : ℝ) :
    squareEnergy U L R d a b=normalization L R*∫p in openWedge a b R,squareDensity U d (capHeight a b R p.1) p.1 p.2 := by
  let g:=fun p:Point=>squareDensity U d (capHeight a b R p.1) p.1 p.2
  have I:=alternate_density_integrable U D rp a b
  have J : Tendsto (finiteHamiltonian U L R d a b) (𝓝[>] 0) (𝓝 (normalization L R*∫p in openWedge a b R,g p)) := by
    apply ((masked_limit a b R g I).const_mul (normalization L R)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε (ep:0<ε)
    rw [true_finite_hamiltonian U D lp rp ep a b]
    exact congrArg (normalization L R*·) (fubini_cut rp ep g I)
  exact tendsto_nhds_unique (alternate_disk_limit U D lp rp a b) J

theorem alternate_cartesian_readout (U : CauchyData) {L R d : ℝ} (lp : 0<L) (rp : 0<R) (D : 1/2<d) (a b : ℝ) :
    squareEnergy U L R d a b=π*L^2/2*cartesianEnergy (kinetic3 U) (amp3 U) (2*d-2) d a b R := by
  let g:=fun p:Point=>squareDensity U d (capHeight a b R p.1) p.1 p.2
  rw [alternate_volume_readout U D rp lp a b,←chart_setIntegral a b R g]
  unfold cartesianEnergy; rw [←integral_const_mul,←integral_const_mul]
  apply setIntegral_congr_fun (capRegion_meas a b R); intro P hp
  change normalization L R*g (chartPoint P)=π*L^2/2*cartesianSquare (kinetic3 U) (amp3 U) (2*d-2) d a b R P
  have W:=(equivalent_domains a b R P).mp hp
  have gap:=sqrt_pos.mp (W.1.trans W.2)
  have S : (capHeight a b R (chartPoint P).1)^2=baseGap a b R (chartPoint P).1 := sq_sqrt gap.le
  unfold g squareDensity cartesianSquare kinetic3 spatial amp3 normalization
  rw [S]; simp only [chartPoint,Prod.fst,Prod.snd,originSq,baseGap]
  field_simp [rp.ne'] <;> ring

theorem alternate_flow_readout (U : CauchyData) {L d : ℝ} (lp : 0<L) (D : 1/2<d) (a b vx vy t : ℝ) :
    squareEnergy U L (exp t) d (a+exp t*vx) (b+exp t*vy)=
      π*L^2/2*flowEnergy (kinetic3 U) (amp3 U) (2*d-2) d a b vx vy t := by
  rw [alternate_cartesian_readout U lp (exp_pos _) D,move_to_unit]

#print axioms alternate_volume_readout
#print axioms alternate_flow_readout
end AdS4CFT3.ScalarPacket.Shape
