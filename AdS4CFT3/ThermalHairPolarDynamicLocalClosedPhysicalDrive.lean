import AdS4CFT3.ThermalHairPolarDynamicActualClosedAxisPair
import AdS4CFT3.ThermalHairPolarDynamicLocalClosedSourceInverse

/-!
# Physical arbitrary-source inversion of a local closed-frequency pair

The local Cramer values are realized by the very same two
actual regular advanced waves, with normalized combined tip
amplitudes exactly the two inverse coefficients. In the
growing half-plane the same superposition is a genuine
decaying canonical incoming wave. On the real-frequency
axis the original TracedMode and its conserved absorption
flux remain valid even though the optical phase no longer
decays. All metric/BF readouts are inherited by exact
physical superposition, not by analytic continuation alone.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Set Filter Complex Frequency
open scoped Topology
namespace LocalFullRegularAdvancedFamily
variable {P:PhysicalWeylProblem} {τ:ℝ→ℝ} {z₀:ℂ} (L:LocalFullRegularAdvancedFamily P τ z₀)

theorem actual_axis_source_det_nonzero {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (B:WeylBackground P) (iz:z₀.re=0) (zn:z₀≠0):
    L.localSourceDet L.α z₀≠0 ∧ ∀κ:ℝ,L.localSourceDet (L.localRobinRow κ) z₀≠0:=by
  obtain ⟨H,m,a,b,h,j⟩:=L.physical.self_of_nhds (le_of_eq iz.symm) zn
  obtain ⟨D,R⟩:=actual_closed_pair_no_nonzero_real_axis_det_zeros T B iz zn H
  refine ⟨?_,?_⟩
  · simpa only [FullRegularAdvancedPair.axisSources,Sources.dirichletDet,m,a,
      localSourceDet] using D
  · intro κ
    simpa only [FullRegularAdvancedPair.axisSources,Sources.robinDet,m,a,b,
      localSourceDet,localRobinRow] using R κ

theorem actual_local_regular_driven_wave (B:WeylBackground P)
    {z:ℂ} (row:Fin 2→ℂ→ℂ) (m j:ℂ) (D:L.localSourceDet row z≠0)
    (H:FullRegularAdvancedPair P τ z)
    (hm:∀i,H.m i=L.m i z) (ha:∀i,H.α i=L.α i z) (hb:∀i,H.β i=L.β i z)
    (hh:∀i,H.h i=L.h i z) (hj:∀i,H.j i=L.j i z):
    ∃(w:ℝ→Cell)(a:ℝ→Advanced)(t:Advanced),
      t.size=L.localFirst row m j z∧t.matter=L.localSecond row m j z∧
      TracedMode P.R P.g P.lam P.d P.s P.Z P.p P.b P.M
        (fun r=>Real.log (r/P.mu)) (fun r=>r*Real.sqrt r)
        (fun r=>Complex.exp (z*(τ r:ℂ))) z m
        (L.localDriven row L.h m j z) (L.localDriven row L.j m j z)
        (L.localDriven row L.α m j z) (L.localDriven row L.β m j z) w a t:=by
  let c:=L.localFirst row m j z
  let v:=L.localSecond row m j z
  have W:=((H.columns 0).toTracedMode B.mupos).combine ((H.columns 1).toTracedMode B.mupos) c v
  have M:= (L.local_drive_exact_sources row m j D).1
  have e:c*H.m 0+v*H.m 1=m:=by
    rw [hm 0,hm 1]
    exact M
  rw [e,ha 0,ha 1,hb 0,hb 1,hh 0,hh 1,hj 0,hj 1] at W
  refine ⟨Flux.combine c v (H.w 0) (H.w 1),fun r=>advCombo c v (H.a 0 r) (H.a 1 r),
    advCombo c v (H.tip 0) (H.tip 1),?_,?_,?_⟩
  · simp [advCombo,H.firstSize,H.secondSize,c]
  · simp [advCombo,H.firstMatter,H.secondMatter,v]
  · exact W

theorem actual_local_growing_driven_wave (B:WeylBackground P)
    (T:ReducedPhysicalTip P) {z:ℂ} (zp:0<z.re)
    (decay:Tendsto (fun r=>Complex.exp (z*(τ r:ℂ))) (𝓝[>]P.R) (𝓝 0))
    (row:Fin 2→ℂ→ℂ) (m j:ℂ) (D:L.localSourceDet row z≠0)
    (H:FullRegularAdvancedPair P τ z)
    (hm:∀i,H.m i=L.m i z) (ha:∀i,H.α i=L.α i z) (hb:∀i,H.β i=L.β i z)
    (hh:∀i,H.h i=L.h i z) (hj:∀i,H.j i=L.j i z):
    ∃w:ℝ→Cell,IncomingPacket P z m
      (L.localDriven row L.α m j z) (L.localDriven row L.β m j z) w∧
      MetricTrace z w m (L.localDriven row L.h m j z) (L.localDriven row L.j m j z):=by
  have zn:z≠0:=by intro e;rw [e,Complex.zero_re] at zp;exact lt_irrefl _ zp
  let N:=H.toFullNormalizedPair T zn decay
  let c:=L.localFirst row m j z
  let v:=L.localSecond row m j z
  have W:IncomingPacket P z (c*H.m 0+v*H.m 1) (c*H.α 0+v*H.α 1)
      (c*H.β 0+v*H.β 1) (waveCombine c v (H.w 0) (H.w 1)):=
    (N.packet 0).linear (N.packet 1) c v
  have M: c*H.m 0+v*H.m 1=m:=by
    rw [hm 0,hm 1]
    exact (L.local_drive_exact_sources row m j D).1
  rw [M,ha 0,ha 1,hb 0,hb 1] at W
  have MT:=metric_trace_linear (H.columns 0).metricTrace (H.columns 1).metricTrace c v
  rw [M,hh 0,hh 1,hj 0,hj 1] at MT
  exact ⟨waveCombine c v (H.w 0) (H.w 1),W,MT⟩

theorem actual_axis_dirichlet_wave (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (iz:z₀.re=0) (zn:z₀≠0) (m α:ℂ):
    ∃(w:ℝ→Cell)(a:ℝ→Advanced)(tip:Advanced),
      tip.size=L.localFirst L.α m α z₀∧tip.matter=L.localSecond L.α m α z₀∧
      TracedMode P.R P.g P.lam P.d P.s P.Z P.p P.b P.M
        (fun r=>Real.log (r/P.mu)) (fun r=>r*Real.sqrt r)
        (fun r=>Complex.exp (z₀*(τ r:ℂ))) z₀ m
        (L.localDriven L.α L.h m α z₀) (L.localDriven L.α L.j m α z₀)
        α (L.localDriven L.α L.β m α z₀) w a tip:=by
  have D:=(L.actual_axis_source_det_nonzero T B iz zn).1
  obtain ⟨H,hm,ha,hb,hh,hj⟩:=L.physical.self_of_nhds (le_of_eq iz.symm) zn
  obtain ⟨w,a,t,c,v,W⟩:=L.actual_local_regular_driven_wave B L.α m α D H hm ha hb hh hj
  rw [(L.local_drive_exact_sources L.α m α D).2] at W
  exact ⟨w,a,t,c,v,W⟩

theorem actual_axis_robin_wave (B:WeylBackground P)
    {k d₀ p₀ p₁ l₀ B₀ U₀:ℝ}
    (T:HorizonLimits P.R k d₀ p₀ p₁ l₀ B₀ U₀ P.d P.s P.p P.b P.M)
    (iz:z₀.re=0) (zn:z₀≠0) (κ:ℝ) (m j:ℂ):
    ∃(w:ℝ→Cell)(a:ℝ→Advanced)(tip:Advanced),
      tip.size=L.localFirst (L.localRobinRow κ) m j z₀∧tip.matter=L.localSecond (L.localRobinRow κ) m j z₀∧
      TracedMode P.R P.g P.lam P.d P.s P.Z P.p P.b P.M
        (fun r=>Real.log (r/P.mu)) (fun r=>r*Real.sqrt r)
        (fun r=>Complex.exp (z₀*(τ r:ℂ))) z₀ m
        (L.localDriven (L.localRobinRow κ) L.h m j z₀)
        (L.localDriven (L.localRobinRow κ) L.j m j z₀)
        (L.localDriven (L.localRobinRow κ) L.α m j z₀)
        (L.localDriven (L.localRobinRow κ) L.β m j z₀) w a tip∧
      (κ:ℂ)*L.localDriven (L.localRobinRow κ) L.α m j z₀-
        L.localDriven (L.localRobinRow κ) L.β m j z₀=j:=by
  have D:=(L.actual_axis_source_det_nonzero T B iz zn).2 κ
  obtain ⟨H,hm,ha,hb,hh,hj⟩:=L.physical.self_of_nhds (le_of_eq iz.symm) zn
  obtain ⟨w,a,t,c,v,W⟩:=L.actual_local_regular_driven_wave B (L.localRobinRow κ) m j D H hm ha hb hh hj
  exact ⟨w,a,t,c,v,W,(L.local_robin_drive_exact κ m j D).2⟩

end LocalFullRegularAdvancedFamily
#print axioms LocalFullRegularAdvancedFamily.actual_axis_source_det_nonzero
#print axioms LocalFullRegularAdvancedFamily.actual_axis_dirichlet_wave
#print axioms LocalFullRegularAdvancedFamily.actual_axis_robin_wave
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
