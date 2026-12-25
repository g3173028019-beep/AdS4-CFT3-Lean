import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticOriginalComponents
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEFDirect
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalEFActualLie
/-!
# Static genuine original-to-EF physical gauge equivalence

The static decaying exterior solution of the original
metric and Maxwell quadratures has real radial invariant
derivatives, including the required second derivative.
Its exact inverse optical reweighting at s=0 is the
same true regular EF local readout. All tensor and
one-form coordinates and the actual gauge-vector/scalar
radial derivatives are included. The original and EF
equations refer to the same actual source solution.
-/
noncomputable section
set_option maxHeartbeats 400000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
open ComponentCompat

theorem static_ef_rephased_jet (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeQuadInput F 0 ψ ψd v vd
    rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.k
      (inversePhase 3 0 u)=extremeEFJet F 0 ψ ψd v vd u:=by
  let A:=extremeQuadInput F 0 ψ ψd v vd
  let P2:=invariantPhiSecond 3 F.K 0 ψ ψd v vd u
  have O:=static_quad_input_ok F L
  have V:=actual_static_invariant_higher_on F.Kpos L
  obtain ⟨_,_,Yd,_,_,_,_,_⟩:=L.pairEquation u U
  have HD:HasDerivAt A.Φd
      (phase 3 0 u*(P2-2*(0:ℂ)/(f 3 u:ℂ)*ψd u+
        (((0:ℂ)^2+(0:ℂ)*(fp 3 u:ℂ))/(f 3 u:ℂ)^2)*ψ u)/(F.K:ℂ)) u:=
    (ext_schwarz_second_from_EF (s:=0) U Yd (V.phiSecond u U)).div_const _
  have HA:HasDerivAt A.Φd ((quadProfile A z).d u).Φd u:=quadrature_phi_second O z U
  have E:((quadProfile A z).d u).Φd=
      phase 3 0 u*(P2-2*(0:ℂ)/(f 3 u:ℂ)*ψd u+
        (((0:ℂ)^2+(0:ℂ)*(fp 3 u:ℂ))/(f 3 u:ℂ)^2)*ψ u)/(F.K:ℂ):=HA.unique HD
  have eS:=extreme_ef_s F 0 ψ ψd v vd
  have eP:((A.b u).fp)=(fp 3 u:ℂ):=(extreme_background_coeffs F 0 ψ ψd v vd U).1
  have N:f 3 u≠0:=(ext_f_pos ⟨U.1.le,U.2⟩).ne'
  change rephasedInvariantJet (A.b u) ((quadProfile A z).p u) F.k
    (inversePhase 3 0 u)=⟨ψ u/(F.K:ℂ),ψd u/(F.K:ℂ),P2/(F.K:ℂ),v u/(F.K:ℂ),vd u/(F.K:ℂ)⟩
  exact rephase_jet_data (A.b u) ((quadProfile A z).p u) F.k
    rfl eS eP rfl rfl rfl rfl E N F.Kpos.ne'

theorem static_EF_gauge_equivalence (F:ExtremePhysicalFamily) {ψ ψd v vd:ℝ→ℂ}
    (L:StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd)
    (z:FreeData) {u:ℝ} (U:u∈Ioo 0 1):
    let A:=extremeQuadInput F 0 ψ ψd v vd
    let P:=quadProfile A z
    let E:=(extremeEFInput F 0 ψ ψd v vd).output u
    (∀i j:Fin 4,invariantMetricMatrix E i j=
      inversePhase 3 0 u*metricAfterGauge (A.b u) (P.p u) F.k i j)∧
    (∀i:Fin 4,invariantMaxwellVector E i=
      inversePhase 3 0 u*maxwellAfterGauge (A.b u) (P.p u) F.k i)∧
    (∀i:Fin 4,HasDerivAt (fun x=>inversePhase 3 (P.waveS F.k) x*gaugeVector (P.b x) (P.p x) F.k i)
      (inversePhase 3 (P.waveS F.k) u*gaugeVectorRadialD (P.b u) (P.p u) F.k i) u)∧
    HasDerivAt (fun x=>inversePhase 3 (P.waveS F.k) x*maxwellGaugeScalar (P.b x) (P.p x) F.k)
      (inversePhase 3 (P.waveS F.k) u*maxwellGaugeScalarD (P.b u) (P.p u) F.k) u:=by
  let A:=extremeQuadInput F 0 ψ ψd v vd
  let P:=quadProfile A z
  have O:=static_quad_input_ok F L
  have C:=quad_compatible O z U
  have K:=show (F.k)^2= -(A.b u).K from by
    have k0:(A.b u).K=(F.K:ℂ):=extreme_ef_k F 0 ψ ψd v vd
    rw [k0];exact F.k_sq
  have e:=static_ef_rephased_jet F L z U
  have E:(extremeEFInput F 0 ψ ψd v vd).output u=
      efReadout (A.b u) F.k (extremeEFJet F 0 ψ ψd v vd u):=rfl
  have J:=quadrature_actual_jet O z U
  refine ⟨?_,?_,?_,?_⟩
  · rw [E,←e]
    exact rephased_metric_matrix_all _ (O.nonzero U) _ _ _ K C.1 C.2
  · rw [E,←e]
    exact rephased_maxwell_vector_all _ (O.nonzero U) _ _ _ K C.1 C.2
  · intro i
    exact ext_physical_gauge_vector_D ⟨U.1.le,U.2⟩ rfl J F.k i
  · exact ext_physical_gauge_scalar_D ⟨U.1.le,U.2⟩ rfl J F.k

theorem ExtremePhysicalFamily.actual_extremal_static_EF_FullCovariant (F:ExtremePhysicalFamily)
    (M:MetricSources) (G:ElectricSources):
    ∃ψ ψd v vd:ℝ→ℂ,
      StaticInvariantPair F.K (rootP 3 F.K) (rootM 3 F.K) ψ ψd v vd∧
      CoupledUV 3 F.K F.μ 0 (F.h 0 M) (F.z 0 G) M (F.normalFromPair 0 M G ψ v) ψ ψd v vd∧
      UVWard 3 F.q (F.w 0) M G (F.normalFromPair 0 M G ψ v)∧
      let A:=extremeQuadInput F 0 ψ ψd v vd
      let z:=boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F G)
      let p:=quadProfile A z
      FullScaledComponentSolution p (Ioo (0:ℝ) 1)∧
      p.S 0=M.xx+M.yy∧p.Y 0=M.yy∧p.T 0=M.tt∧p.X 0=M.tx∧
      p.t 0=(F.μ:ℂ)*G.atSource∧p.l 0=(F.μ:ℂ)*G.axSource∧
      ExtremeEFDirectOn F 0 ψ ψd v vd∧
      ∀u∈Ioo (0:ℝ) 1,
        let E:=(extremeEFInput F 0 ψ ψd v vd).output u
        (∀i j:Fin 4,invariantMetricMatrix E i j=
          inversePhase 3 0 u*metricAfterGauge (A.b u) (p.p u) F.k i j)∧
        (∀i:Fin 4,invariantMaxwellVector E i=
          inversePhase 3 0 u*maxwellAfterGauge (A.b u) (p.p u) F.k i)∧
        (∀i:Fin 4,HasDerivAt
          (fun x=>inversePhase 3 (p.waveS F.k) x*gaugeVector (p.b x) (p.p x) F.k i)
          (inversePhase 3 (p.waveS F.k) u*gaugeVectorRadialD (p.b u) (p.p u) F.k i) u)∧
        HasDerivAt (fun x=>inversePhase 3 (p.waveS F.k) x*maxwellGaugeScalar (p.b x) (p.p x) F.k)
          (inversePhase 3 (p.waveS F.k) u*maxwellGaugeScalarD (p.b u) (p.p u) F.k) u:=by
  obtain ⟨ψ,ψd,v,vd,L,B,W,S,pS,pY,pT,pX,pt,pl⟩:=F.actual_static_original_components M G
  exact ⟨ψ,ψd,v,vd,L,B,W,S,pS,pY,pT,pX,pt,pl,actual_static_ef_direct_on F L,
    fun u U=>static_EF_gauge_equivalence F L (boundaryFree (originalBoundaryMetric M) (extremeBoundaryGauge F G)) U⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.Extremal
