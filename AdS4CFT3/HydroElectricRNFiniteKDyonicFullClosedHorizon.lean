import AdS4CFT3.HydroElectricRNFiniteKDyonicEFJetContinuity
/-!
# Genuine full extremal dyonic Einstein–Maxwell future horizon

Select continuous first and second jets from the true physical
polar and axial EF tensor and one-form readouts, with exactly
the same open-exterior jets. Construct the rotated F and J
from those same actual values. Maxwell and Bianchi have true
left derivatives, and every direct Einstein row vanishes
also at the physical future horizon by continuity of the
complete covariant kernel. No division by f occurs.
-/
noncomputable section
set_option maxHeartbeats 600000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.Extremal Polar.EFCovariant ExtremalAxial

lemma ClosedScalarJet.C1 {p d dd:ℝ→ℂ} (C:ClosedScalarJet p d dd):RadialC1 p:=
  ⟨d,C.valueC,C.slopeC,C.slope⟩
lemma ClosedScalarJet.slope_C1 {p d dd:ℝ→ℂ} (C:ClosedScalarJet p d dd):RadialC1 d:=
  ⟨dd,C.slopeC,C.secondC,C.second⟩
lemma combined_closed_pair_C1 {f:ℝ→ℂ} (F:RadialC1 f) {p d dd:ℝ→EFComponents}
    {t e ee:ℝ→AxialEFComponents} (P:ClosedPolarJets p d dd) (T:ClosedAxialJets t e ee)
    (a s k:ℂ):PairC1 (fun u=>combinedPair a (f u) s k (p u) (d u) (t u) (e u)):=
  combined_pair_C1 ⟨F,(P.all 1).C1,(P.all 2).C1,(P.all 3).C1,(P.all 4).C1,
    (P.all 5).C1,(P.all 4).slope_C1,(T.all 0).C1,(T.all 1).C1,(T.all 2).C1,
    (T.all 2).slope_C1⟩ a s k
lemma TwoC1.continuous {T:ℝ→Two} (C:TwoC1 T):TwoContinuous T:=by
  obtain ⟨_,A,_,_⟩:=C.vu
  obtain ⟨_,B,_,_⟩:=C.vx
  obtain ⟨_,D,_,_⟩:=C.vy
  obtain ⟨_,E,_,_⟩:=C.xy
  obtain ⟨_,F,_,_⟩:=C.yu
  obtain ⟨_,G,_,_⟩:=C.ux
  exact ⟨A,B,D,E,F,G⟩

/-- The actual rotated density is tied to the simultaneous metric
and lower Maxwell field also at zero blackening. -/
lemma combined_density_dual_actual (a f s k c b:ℂ) (angle:c^2+b^2=1)
    (p d:EFComponents) (t e:AxialEFComponents):
    let Q:=rotate c b (combinedPair a f s k p d t e)
    Q.J=actualDensityTangent f (c*a) (b*a) (combinedH p t) Q.F:=by
  let Q:=combinedPair a f s k p d t e
  have E:actualFieldTangentPair f a 0 (combinedH p t) Q.F=Q:=by
    unfold actualFieldTangentPair
    rw [←combined_density_actual a f s k p d t e]
  have H:=actual_density_tangent_rotate f a c b (combinedH p t) Q.F
  change (rotate c b (actualFieldTangentPair f a 0 (combinedH p t) Q.F)).J=
    actualDensityTangent f (c*a) (b*a) (combinedH p t)
      (rotate c b (actualFieldTangentPair f a 0 (combinedH p t) Q.F)).F at H
  rw [E] at H
  exact H

structure ActualFullClosedDyonic (A:EFReadoutInput) (s k c b:ℂ) (t:ℝ→AxialEFComponents)
    (d dd:ℝ→EFComponents) (e ee:ℝ→AxialEFComponents):Prop where
  polar:ClosedPolarJets A.output d dd
  axial:ClosedAxialJets t e ee
  eqs:let Q:=fun u=>rotate c b (combinedPair A.a (A.f u) s k (A.output u) (d u) (t u) (e u))
    ∃QD:ℝ→Pair,PairC1 Q∧
      ActualTwoHorizonDerivative (fun u=>(Q u).F) (fun u=>(QD u).F)∧
      ActualTwoHorizonDerivative (fun u=>(Q u).J) (fun u=>(QD u).J)∧
      ActualMaxwellBianchiOn s k Q QD∧
      (∀i:Fin 4,divMode s k (Q 1).J (QD 1).J i=0)∧BianchiMode s k (Q 1).F (QD 1).F∧
      ∀u∈Ioc (0:ℝ) 1,
        let G:=efPhysicalMetricJet (A.b u)
        let H:=variationPlus (efPhysicalVariationJet (u:ℂ) s k (A.output u) (d u) (dd u))
          (axialOddVariation (u:ℂ) s k (t u) (e u) (ee u))
        (Q u).J=actualDensityTangent (A.f u) (c*A.a) (b*A.a) (combinedH (A.output u) (t u)) (Q u).F∧
        ∀i j:Fin 4,EinsteinVar A.a G H (entry (chargeTwo (c*A.a) (b*A.a))) (entry (Q u).F) i j=0

theorem actual_full_closed_dyonic_extremal (F:ExtremePhysicalFamily) {s:ℂ}
    (S:0≤s.re) (s0:s≠0) {c b:ℂ} (angle:c^2+b^2=1) {ψ ψd v vd Y DY A:ℝ→ℂ} {n:ℝ}
    {D DD:ℝ→EFComponents} {E EE:ℝ→AxialEFComponents}
    (L:InvariantPair 3 F.K (rootP 3 F.K) (rootM 3 F.K) s ψ ψd v vd)
    (T:ActualAxialEFCovariant (F.μ*F.q) n s Y DY A)
    (P:ActualDyonicExteriorProfile F s c b ψ ψd v vd Y DY A n D DD E EE):
    ∃d dd:ℝ→EFComponents,∃e ee:ℝ→AxialEFComponents,
      EqOn d D (Ioo 0 1)∧EqOn dd DD (Ioo 0 1)∧EqOn e E (Ioo 0 1)∧EqOn ee EE (Ioo 0 1)∧
      ActualFullClosedDyonic (extremeEFInput F s ψ ψd v vd) s F.k c b
        (axialPhysicalEF (F.μ*F.q) n s Y DY A) d dd e ee:=by
  let O:=extremeEFInput F s ψ ψd v vd
  let t:=axialPhysicalEF (F.μ*F.q) n s Y DY A
  have V:=extreme_ef_input_c2_ok F S s0 L
  obtain ⟨d,dd,PC,dE,ddE⟩:=actual_polar_closed_jet_pack V P.1
  obtain ⟨e,ee,TC,eE,eeE⟩:=actual_axial_closed_jet_pack T P.2.1
  let Q:=fun u=>rotate c b (combinedPair O.a (O.f u) s F.k (O.output u) (d u) (t u) (e u))
  let C:=fun u=>rotate c b (combinedPhysicalPair F s ψ ψd v vd D n Y DY A E u)
  have QC:PairC1 Q:=(combined_closed_pair_C1 (RadialC1.of_C2 (physical_f_c2 3)) PC TC 3 s F.k).rotate c b
  have EQ:EqOn Q C (Ioo 0 1):=by
    intro u U
    unfold Q C combinedPhysicalPair
    rw [dE U,eE U]
    rfl
  obtain ⟨QD,FH,JH,M,MH,BH⟩:=actual_closed_horizon_maxwell_rows P.2.2.1 QC EQ
  have fc:ContinuousOn O.f TipDomain:=(RadialC1.of_C2 (physical_f_c2 3)).horizon.choose_spec.1
  have hc:ContinuousOn O.H TipDomain:=(RadialC1.of_C2 (invariantDen_c2 3 F.K)).horizon.choose_spec.1
  let G:=fun u=>efPhysicalMetricJet (O.b u)
  let H:=fun u:ℝ=>variationPlus (efPhysicalVariationJet (u:ℂ) s F.k (O.output u) (d u) (dd u))
    (axialOddVariation (u:ℂ) s F.k (t u) (e u) (ee u))
  have GC:MetricJetC G TipDomain:=ef_physical_metric_jet_C fc hc
  have HC:VariationJetC H TipDomain:=(closed_polar_variation_C PC s F.k).plus (closed_axial_variation_C TC s F.k)
  have EC:∀i j:Fin 4,ContinuousOn (fun u=>EinsteinVar O.a (G u) (H u)
      (entry (chargeTwo (c*O.a) (b*O.a))) (entry (Q u).F) i j) TipDomain:=
    fun i j=>EinsteinVar_continuous GC HC (TensorC.const _) QC.F.continuous.entry O.a i j
  have EZ:∀u∈Ioo (0:ℝ) 1,∀i j:Fin 4,EinsteinVar O.a (G u) (H u)
      (entry (chargeTwo (c*O.a) (b*O.a))) (entry (Q u).F) i j=0:=by
    intro u U i j
    unfold H
    rw [dE U,ddE U,eE U,eeE U,EQ U]
    exact (P.2.2.2 u U).2.2.2 i j
  refine ⟨d,dd,e,ee,dE,ddE,eE,eeE,PC,TC,QD,QC,FH,JH,M,MH,BH,?_⟩
  intro u U
  refine ⟨combined_density_dual_actual O.a (O.f u) s F.k c b angle _ _ _ _,?_⟩
  intro i j
  change EinsteinVar O.a (G u) (H u) (entry (chargeTwo (c*O.a) (b*O.a))) (entry (Q u).F) i j=0
  rcases U.2.lt_or_eq with h|h
  · exact EZ u ⟨U.1,h⟩ i j
  · subst u
    let R:=fun x:ℝ=>EinsteinVar O.a (G x) (H x) (entry (chargeTwo (c*O.a) (b*O.a))) (entry (Q x).F) i j
    have Z:R 1=0:=horizon_zero_of_interior (F:=R) (EC i j) (fun x X=>EZ x X i j)
    exact Z

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
