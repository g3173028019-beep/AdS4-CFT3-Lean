import AdS4CFT3.ThermalHairPolarDynamicPhysicalWeylPackets
import AdS4CFT3.ThermalHairPolarDynamicIncomingLagrangianPlane
import AdS4CFT3.ThermalHairPolarDynamicOriginalIVPUnique

/-!
# General two-source incoming packets of the original physical equation

Unlike the scalar Weyl packet, the metric source here is
arbitrary. Two independent true incoming columns are
specified by their complete metric and BF traces. The
bilinear Lagrangian plane and original IVP uniqueness
then supply completeness for the actual decaying canonical
phase class, beyond a guessed two-column ansatz.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
open Filter Set Complex
open scoped Topology

structure IncomingPacket (P:PhysicalWeylProblem) (z m α β:ℂ) (w:ℝ→Cell):Prop where
  onShell : OnShell P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b)
      (realLift P.M) P.g P.lam z w
  incoming : ∀i,Tendsto (fun r=>reducedCanonicalCurve (realLift P.d) (realLift P.s) (realLift P.Z)
    (realLift P.p) (realLift P.b) P.g P.lam z w r i) (𝓝[>]P.R) (𝓝 0)
  metric : ∃h j:ℂ,MetricTrace z w m h j
  BF : BFPacket (dynBFLog P.mu) dynBFWeight (realLift P.s) w α β

theorem IncomingPacket.linear {P:PhysicalWeylProblem} {z m₁ m₂ α₁ β₁ α₂ β₂:ℂ} {w v:ℝ→Cell}
    (W:IncomingPacket P z m₁ α₁ β₁ w) (V:IncomingPacket P z m₂ α₂ β₂ v) (a b:ℂ):
    IncomingPacket P z (a*m₁+b*m₂) (a*α₁+b*α₂) (a*β₁+b*β₂) (waveCombine a b w v):=by
  obtain ⟨h₁,j₁,M₁⟩:=W.metric
  obtain ⟨h₂,j₂,M₂⟩:=V.metric
  exact ⟨original_OnShell_linear W.onShell V.onShell a b,incoming_curve_linear W.incoming V.incoming a b,
    ⟨a*h₁+b*h₂,a*j₁+b*j₂,metric_trace_linear M₁ M₂ a b⟩,BF_packet_linear W.BF V.BF a b⟩

theorem WeylPacket.toIncoming {P:PhysicalWeylProblem} {z α β:ℂ} {w:ℝ→Cell}
    (W:WeylPacket P z α β w):IncomingPacket P z 0 α β w:=
  ⟨W.onShell,W.incoming,W.metric,W.BF⟩

theorem IncomingPacket.toWeyl {P:PhysicalWeylProblem} {z α β:ℂ} {w:ℝ→Cell}
    (W:IncomingPacket P z 0 α β w):WeylPacket P z α β w:=
  ⟨W.onShell,W.incoming,W.metric,W.BF⟩

theorem incoming_packets_same_trace {P:PhysicalWeylProblem} {z m₁ m₂ α₁ β₁ α₂ β₂:ℂ} {w v:ℝ→Cell}
    (mp:0<P.mu) (W:IncomingPacket P z m₁ α₁ β₁ w) (V:IncomingPacket P z m₂ α₂ β₂ v)
    (E:∀r>P.R,w r=v r):m₁=m₂ ∧ α₁=α₂ ∧ β₁=β₂:=by
  obtain ⟨h₁,j₁,M₁⟩:=W.metric
  obtain ⟨h₂,j₂,M₂⟩:=V.metric
  have em:Tendsto (fun r=>v r 2) atTop (𝓝 m₁):=M₁.angular.congr'
    (by filter_upwards [eventually_gt_atTop P.R] with r hr;rw [E r hr])
  have m:=tendsto_nhds_unique em M₂.angular
  have a₁:=BF_weighted_value_over_log mp W.BF.response
  have a₂:=BF_weighted_value_over_log mp V.BF.response
  have ea:Tendsto (fun r=>dynBFWeight r*v r 3/(Real.log (r/P.mu):ℂ)) atTop (𝓝 α₁):=
    a₁.congr' (by filter_upwards [eventually_gt_atTop P.R] with r hr;rw [E r hr])
  have a:=tendsto_nhds_unique ea a₂
  have eb:Tendsto (fun r=>dynBFWeight r*v r 3-dynBFLog P.mu r*α₂) atTop (𝓝 β₁):=
    W.BF.response.congr' (by filter_upwards [eventually_gt_atTop P.R] with r hr;rw [E r hr,a])
  exact ⟨m,a,tendsto_nhds_unique eb V.BF.response⟩

theorem actual_stateCell_is_reduced (P:PhysicalWeylProblem) (z:ℂ) (w:ℝ→Cell) (r:ℝ):
    stateCell (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z w r)=
      reducedCanonicalCurve (realLift P.d) (realLift P.s) (realLift P.Z)
        (realLift P.p) (realLift P.b) P.g P.lam z w r:=by
  funext i;fin_cases i <;> rfl

theorem original_state_eq_at_radius {P:PhysicalWeylProblem} (B:WeylBackground P)
    {z:ℂ} (zn:z≠0) {w v:ℝ→Cell}
    (W:OnShell P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b)
      (realLift P.M) P.g P.lam z w)
    (V:OnShell P.R (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) (realLift P.b)
      (realLift P.M) P.g P.lam z v)
    {r:ℝ} (hr:P.R<r)
    (eq:stateCell (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z w r)=
      stateCell (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z v r)):
    w r=v r:=by
  rw [actual_stateCell_is_reduced,actual_stateCell_is_reduced] at eq
  have g0:(P.g:ℂ)≠0:=Complex.ofReal_ne_zero.mpr B.gpos.ne'
  have l0:(P.lam:ℂ)≠0:=Complex.ofReal_ne_zero.mpr B.lampos.ne'
  have l2:(P.lam:ℂ)+2≠0:=by exact_mod_cast (show P.lam+2≠0 by linarith [B.lampos])
  have dt:=determinant_nonzero (b:=(P.b r:ℂ)) (Complex.ofReal_ne_zero.mpr (B.lapse r hr))
    g0 l0 l2 (B.jets.chartTotal r hr)
  have E:=congrArg (decode r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) P.g P.lam 0) eq
  change decode r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) P.g P.lam 0
      (encode r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) P.g P.lam 0
        (reducedCurve (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) P.lam z w r))=
    decode r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) P.g P.lam 0
      (encode r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) P.g P.lam 0
        (reducedCurve (realLift P.d) (realLift P.s) (realLift P.Z) (realLift P.p) P.lam z v r)) at E
  change determinant r (P.d r) (P.s r) (P.Z r) (P.p r) (P.b r) P.g P.lam≠0 at dt
  rw [decode_encode _ _ _ _ _ _ _ _ _ dt,decode_encode _ _ _ _ _ _ _ _ _ dt] at E
  have X:=reduced_curve_restore B.jets W zn hr
  have Y:=reduced_curve_restore B.jets V zn hr
  rw [←X,←Y,E]

structure PhysicalIncomingBasis (P:PhysicalWeylProblem) (z:ℂ) where
  r₀ : ℝ
  ordinary : P.R<r₀
  w : Fin 2→ℝ→Cell
  m : Fin 2→ℂ
  α : Fin 2→ℂ
  β : Fin 2→ℂ
  packet : ∀i,IncomingPacket P z (m i) (α i) (β i) (w i)
  independent : LinearIndependent ℂ (fun i=>stateCell
    (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z (w i) r₀))

theorem incoming_packet_pencil {P:PhysicalWeylProblem} (B:WeylBackground P)
    {z m α β:ℂ} (zn:z≠0) {w:ℝ→Cell} (W:IncomingPacket P z m α β w):
    PencilPath P.R (fun r=>compactReference (physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r) r)
      (fun r=>compactWeight (physicalPath P.d P.s P.Z P.p P.b P.M P.g P.lam r) r)
      (z^2) (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z w):=
  actual_compact_pencil_path B.jets B.geom B.smooth W.onShell B.gpos.ne' B.lampos.ne'
    (show P.lam+2≠0 by linarith [B.lampos]) zn B.lapse B.ell

theorem incoming_packet_canonical_decay {P:PhysicalWeylProblem} {z m α β:ℂ} {w:ℝ→Cell}
    (W:IncomingPacket P z m α β w):
    CanonicalIncoming P.R (actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z w):=
  ⟨W.incoming 0,W.incoming 1,W.incoming 2,W.incoming 3⟩

theorem PhysicalIncomingBasis.spans_original {P:PhysicalWeylProblem} (B:WeylBackground P)
    {z:ℂ} (zn:z≠0) (C:PhysicalIncomingBasis P z)
    {m α β:ℂ} {w:ℝ→Cell} (W:IncomingPacket P z m α β w):
    ∃a b:ℂ,∀r>P.R,w r=waveCombine a b (C.w 0) (C.w 1) r:=by
  let u:=actualReducedPhase P.d P.s P.Z P.p P.b P.g P.lam z
  have ind:LinearIndependent ℂ ![stateCell (u (C.w 0) C.r₀),stateCell (u (C.w 1) C.r₀)]:=by
    have e:(![stateCell (u (C.w 0) C.r₀),stateCell (u (C.w 1) C.r₀)]:Fin 2→PhaseCell)=
      fun i=>stateCell (u (C.w i) C.r₀):=by
      funext i;fin_cases i <;> rfl
    rw [e];exact C.independent
  obtain ⟨a,b,h⟩:=incoming_column_span_at_radius (incoming_packet_pencil B zn W)
    (incoming_packet_pencil B zn (C.packet 0)) (incoming_packet_pencil B zn (C.packet 1))
    (incoming_packet_canonical_decay W) (incoming_packet_canonical_decay (C.packet 0))
    (incoming_packet_canonical_decay (C.packet 1)) C.ordinary ind
  let y:=waveCombine a b (C.w 0) (C.w 1)
  have Y:=IncomingPacket.linear (C.packet 0) (C.packet 1) a b
  have e:stateCell (u y C.r₀)=stateCell (u w C.r₀):=by
    rw [actual_stateCell_is_reduced]
    rw [←h,actual_stateCell_is_reduced,actual_stateCell_is_reduced]
    funext i
    exact reduced_canonical_linear _ _ _ _ _ _ _ _ _ _ _ _ C.r₀ i
  have eq:w C.r₀=y C.r₀:=original_state_eq_at_radius B zn W.onShell Y.onShell C.ordinary e.symm
  exact ⟨a,b,actual_original_mode_IVP_unique B.exterior zn W.onShell Y.onShell C.ordinary eq⟩

#print axioms PhysicalIncomingBasis.spans_original
end AdS4CFT3.Scalar.Thermal.Polar.Flux.DynamicChart.UVScale
