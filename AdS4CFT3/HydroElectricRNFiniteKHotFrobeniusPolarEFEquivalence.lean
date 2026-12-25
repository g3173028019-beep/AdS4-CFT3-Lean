import AdS4CFT3.HydroElectricRNFiniteKHotFrobeniusPolarEFC2
/-!
# True EF coordinate/gauge representative of the continued original profiles
The actual original Schwarzschild quadrature has its true derivative
and invariants. Its actual gauge-equivalent EF fields agree with the
same regular physical readout on the open interval, beyond Re s≥0.
-/
noncomputable section
set_option maxHeartbeats 190000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
open ComponentCompat

theorem continued_actual_ef_rephased_jet (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ}
    (R:PhysicalFourth F s ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalQuadInput F s ψ ψd v vd
    rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.spatialWave
      (inversePhase F.a s u)=physicalEFJet F s ψ ψd v vd u:=by
  have L:=R.second.pair
  let A:=physicalQuadInput F s ψ ψd v vd
  let P2:=invariantPhiSecond F.a F.K s ψ ψd v vd u
  have O:=actual_quad_input_ok F L
  have V:=R.second
  obtain ⟨_,_,Yd,_,_,_,_,_⟩:=L.pairEquation u U
  have HD:HasDerivAt A.Φd
      (phase F.a s u*(P2-2*s/(f F.a u:ℂ)*ψd u+
        ((s^2+s*(fp F.a u:ℂ))/(f F.a u:ℂ)^2)*ψ u)/(F.K:ℂ)) u:=
    (schwarz_second_from_EF F.apos.le F.hot U Yd (V.phiSecondD u U)).div_const _
  have HA:HasDerivAt A.Φd ((quadProfile A z).d u).Φd u:=quadrature_phi_second O z U
  have E:((quadProfile A z).d u).Φd=
      phase F.a s u*(P2-2*s/(f F.a u:ℂ)*ψd u+
        ((s^2+s*(fp F.a u:ℂ))/(f F.a u:ℂ)^2)*ψ u)/(F.K:ℂ):=
    HA.deriv.symm.trans HD.deriv
  have eS:=physical_ef_frequency F s ψ ψd v vd u
  have eP:((A.b u).fp)=(fp F.a u:ℂ):=(quad_background_coeffs F s ψ ψd v vd U).1
  have N:f F.a u≠0:=(exterior_positive F.apos.le F.hot ⟨U.1.le,U.2⟩).ne'
  change rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.spatialWave
    (inversePhase F.a s u)=⟨ψ u/(F.K:ℂ),ψd u/(F.K:ℂ),P2/(F.K:ℂ),v u/(F.K:ℂ),vd u/(F.K:ℂ)⟩
  exact rephase_jet_data (A.b u) ((quadProfile A z).p u) F.spatialWave
    rfl eS eP rfl rfl rfl rfl E N F.Kpos.ne'

theorem continued_physical_EF_gauge_equivalence (F:PhysicalFamily) {s:ℂ} 
    {ψ ψd v vd:ℝ→ℂ} (R:PhysicalFourth F s ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=physicalQuadInput F s ψ ψd v vd
    let P:=quadProfile A z
    let E:=(physicalEFInput F s ψ ψd v vd).output u
    (∀i j:Fin 4,invariantMetricMatrix E i j=
      inversePhase F.a s u*metricAfterGauge (A.b u) (P.p u) F.spatialWave i j) ∧
    (∀i:Fin 4,invariantMaxwellVector E i=
      inversePhase F.a s u*maxwellAfterGauge (A.b u) (P.p u) F.spatialWave i):=by
  have L:=R.second.pair
  let A:=physicalQuadInput F s ψ ψd v vd
  let P:=quadProfile A z
  have O:=actual_quad_input_ok F L
  have C:=quad_compatible O z U
  have K:=physical_ef_wave_square F s ψ ψd v vd u
  have e:=continued_actual_ef_rephased_jet F R z U
  have E:(physicalEFInput F s ψ ψd v vd).output u=
      efReadout (A.b u) F.spatialWave (physicalEFJet F s ψ ψd v vd u):=rfl
  dsimp only
  rw [E,←e]
  exact ⟨rephased_metric_matrix_all _ (O.nonzero U) _ _ _ K C.1 C.2,
    rephased_maxwell_vector_all _ (O.nonzero U) _ _ _ K C.1 C.2⟩


end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar
