import AdS4CFT3.HydroElectricRNFiniteKHotDyonicCombinedMaxwell
import AdS4CFT3.HydroElectricRNFiniteKDyonicGeneralCombinedEinstein
/-!
# Complete actual hot dyonic Einstein–Maxwell exterior and future tip

For any 0<a=μ²<3, k≠0, and closed-causal frequency s
(including zero), combine the actual longitudinal and
transverse EF profiles in their common covariant scaling.
Hodge rotate the real physical field/displacement and retain
the same metric. All sixteen direct covariant Einstein
rows and every Maxwell/Bianchi row hold on the actual
exterior and through the future horizon with true radial
C² metric and C¹ two-form jet values.
-/
noncomputable section
set_option maxHeartbeats 600000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant ExtremalAxial DyonicBulk

/-- General closed-tip conclusion from the genuine common jets
and the verified direct covariant open-exterior equations. -/
theorem full_closed_dyonic_of_open {O:EFReadoutInput} {s k c b:ℂ} (angle:c^2+b^2=1)
    {d dd:ℝ→EFComponents} {t e ee:ℝ→AxialEFComponents}
    (PC:ClosedPolarJets O.output d dd) (TC:ClosedAxialJets t e ee)
    (fC:RadialC1 O.f) (hC:ContinuousOn O.H TipDomain)
    {QD:ℝ→Pair}
    (M:ActualMaxwellBianchiOn s k (fun u=>rotate c b (combinedPair O.a (O.f u) s k (O.output u) (d u) (t u) (e u))) QD)
    (E:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
      let Q:=rotate c b (combinedPair O.a (O.f u) s k (O.output u) (d u) (t u) (e u))
      let G:=efPhysicalMetricJet (O.b u)
      let H:=variationPlus (efPhysicalVariationJet (u:ℂ) s k (O.output u) (d u) (dd u))
        (axialOddVariation (u:ℂ) s k (t u) (e u) (ee u))
      EinsteinVar O.a G H (entry (chargeTwo (c*O.a) (b*O.a))) (entry Q.F) i j=0):
    ActualFullClosedDyonic O s k c b t d dd e ee:=by
  let Q:=fun u=>rotate c b (combinedPair O.a (O.f u) s k (O.output u) (d u) (t u) (e u))
  have QC:PairC1 Q:=(combined_closed_pair_C1 fC PC TC O.a s k).rotate c b
  obtain ⟨D,FH,JH,A,MH,BH⟩:=actual_closed_horizon_maxwell_rows M QC (fun _ _=>rfl)
  let G:=fun u=>efPhysicalMetricJet (O.b u)
  let H:=fun u:ℝ=>variationPlus (efPhysicalVariationJet (u:ℂ) s k (O.output u) (d u) (dd u))
    (axialOddVariation (u:ℂ) s k (t u) (e u) (ee u))
  have GC:MetricJetC G TipDomain:=ef_physical_metric_jet_C fC.horizon.choose_spec.1 hC
  have HC:VariationJetC H TipDomain:=(closed_polar_variation_C PC s k).plus (closed_axial_variation_C TC s k)
  have EC:∀i j:Fin 4,ContinuousOn (fun u=>EinsteinVar O.a (G u) (H u)
      (entry (chargeTwo (c*O.a) (b*O.a))) (entry (Q u).F) i j) TipDomain:=
    fun i j=>EinsteinVar_continuous GC HC (TensorC.const _) QC.F.continuous.entry O.a i j
  refine ⟨PC,TC,D,QC,FH,JH,A,MH,BH,?_⟩
  intro u U
  refine ⟨combined_density_dual_actual O.a (O.f u) s k c b angle _ _ _ _,?_⟩
  intro i j
  change EinsteinVar O.a (G u) (H u) (entry (chargeTwo (c*O.a) (b*O.a))) (entry (Q u).F) i j=0
  rcases U.2.lt_or_eq with h|h
  · exact E u ⟨U.1,h⟩ i j
  · subst u
    let R:=fun x:ℝ=>EinsteinVar O.a (G x) (H x) (entry (chargeTwo (c*O.a) (b*O.a))) (entry (Q x).F) i j
    have Z:R 1=0:=horizon_zero_of_interior (F:=R) (EC i j) (fun x X=>E x X i j)
    exact Z

structure ActualHotDyonicProfile (F:PhysicalFamily) (s c b:ℂ) (ψ ψd v vd Y DY A:ℝ→ℂ) (n:ℝ)
    (d dd:ℝ→EFComponents) (e ee:ℝ→AxialEFComponents):Prop where
  full:ActualFullClosedDyonic (physicalEFInput F s ψ ψd v vd) s F.spatialWave c b
    (hotAxialPhysicalEF F.a (F.μ*F.q) n s Y DY A) d dd e ee
  potential:let C:=fun u=>rotate c b (hotCombinedPair F s ψ ψd v vd d n Y DY A e u)
    let CD:=fun u=>rotate c b (hotCombinedPairD F s ψ ψd v vd d dd n Y DY A e ee u)
    ActualMaxwellBianchiOn s F.spatialWave C CD∧∀u∈Ioo (0:ℝ) 1,
      ActualPotentialDeriv (fun x=>potentialOfTwo F.spatialWave (C x).F)
        (fun x=>potentialOfTwo F.spatialWave (CD x).F) u∧
      fieldOfModePotential s F.spatialWave (potentialOfTwo F.spatialWave (C u).F)
        (potentialOfTwo F.spatialWave (CD u).F)=(C u).F

theorem actual_hot_dyonic_profile (F:PhysicalFamily) {s:ℂ} (S:s∈closedRight) {c b:ℂ} (angle:c^2+b^2=1)
    {ψ ψd v vd Y DY A DA:ℝ→ℂ} {n:ℝ} (charge:n^2=4*F.a)
    (L:InvariantPair F.a F.K (rootP F.a F.K) (rootM F.a F.K) s ψ ψd v vd)
    (B:MixedEF F.a ((F.μ*F.q)^2) ((F.μ*F.q)*n) s Y DY A DA):
    ∃d dd:ℝ→EFComponents,∃e ee:ℝ→AxialEFComponents,
      ActualHotDyonicProfile F s c b ψ ψd v vd Y DY A n d dd e ee:=by
  let O:=physicalEFInput F s ψ ψd v vd
  let t:=hotAxialPhysicalEF F.a (F.μ*F.q) n s Y DY A
  have P:=actual_ef_direct_on F S L
  obtain ⟨D,DD,J,PE⟩:=P.einstein
  obtain ⟨d,dd,PC,dE,ddE⟩:=actual_polar_closed_jet_pack (physical_ef_input_c2_ok F S L) J
  have hk:F.μ*F.q≠0:=mul_ne_zero F.μpos.ne' F.q0
  obtain ⟨e,ee,TC⟩:=hot_axial_closed_jet_pack F.apos F.hot hk charge S B
  have M:=actual_hot_combined_maxwell_bianchi F s charge PC P.maxwell TC B
  have MR:=actual_bulk_Maxwell_rotate M c b
  have E:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,
      let Q:=rotate c b (hotCombinedPair F s ψ ψd v vd d n Y DY A e u)
      let G:=efPhysicalMetricJet (O.b u)
      let H:=variationPlus (efPhysicalVariationJet (u:ℂ) s F.spatialWave (O.output u) (d u) (dd u))
        (axialOddVariation (u:ℂ) s F.spatialWave (t u) (e u) (ee u))
      EinsteinVar O.a G H (entry (chargeTwo (c*O.a) (b*O.a))) (entry Q.F) i j=0:=by
    intro u U
    have TE:∀i j:Fin 4,axialOddEinstein (O.b u) s F.spatialWave (t u) (e u) (ee u) i j=0:=by
      rw [physical_hot_wave]
      exact actual_hot_axial_Einstein F.apos hk B TC U rfl rfl rfl (quad_background_coeffs F s ψ ψd v vd U).1
    have PL:∀i j:Fin 4,efEinsteinResidual (O.b u) s F.spatialWave (O.output u) (d u) (dd u) i j=0:=by
      rw [dE U,ddE U]
      exact PE u U
    exact actual_general_combined_rotated_Einstein (O.b u) (ofReal_ne_zero.mpr U.1.ne') _ _ _ _ _ _ c b angle PL TE
  have fC:RadialC1 O.f:=RadialC1.of_C2 (physical_f_c2 F.a)
  have hC:ContinuousOn O.H TipDomain:=(RadialC1.of_C2 (invariantDen_c2 F.a F.K)).horizon.choose_spec.1
  have C:ActualFullClosedDyonic O s F.spatialWave c b t d dd e ee:=full_closed_dyonic_of_open angle PC TC fC hC MR E
  have G:=actual_rotated_local_potential (physical_hot_wave_ne F) M c b
  exact ⟨d,dd,e,ee,C,MR,fun u U=>⟨(G u U).1,(G u U).2.2⟩⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotAxial
