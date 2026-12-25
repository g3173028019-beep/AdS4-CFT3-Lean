import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicClosedCore
/-!
# True closed-horizon homogeneous dyonic optical profile

The same two genuine optical wave and metric quadratures
construct continuous physical metric C² and actual Maxwell
pair C¹ jets at both simple and double horizon zeros. All
sixteen direct Einstein rows and all four Maxwell/Bianchi
rows extend to the real future tip. The local potential is
regular and obtained without a momentum inverse.
-/
noncomputable section
set_option maxHeartbeats 600000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat Polar.EFCovariant Polar.ComponentCompat.Homogeneous ExtremalAxial HotAxial DyonicBulk

structure ActualHomogeneousDyonicClosed (a:ℝ) (s c b Bx By:ℂ) (Lx Dx Ly Dy:ℝ→ℂ):Prop where
  xJet:ClosedAxialJets (homogeneousV Lx Bx) (homogeneousVD Lx Dx) (homogeneousVDD a s Lx Dx)
  yJet:ClosedAxialJets (homogeneousV Ly By) (homogeneousVD Ly Dy) (homogeneousVDD a s Ly Dy)
  field:let Q:=fun u=>rotate c b (homogeneousOpticalPair a s Bx By Lx Dx Ly Dy u)
    let QD:=fun u=>rotate c b (homogeneousOpticalPairD a s Bx By Lx Dx Ly Dy u)
    PairC1 Q∧ActualMaxwellBianchiOn s 0 Q QD∧
    (∀u∈Ioo (0:ℝ) 1,ActualPotentialDeriv (fun v=>homogeneousModePotential s (Q v).F)
      (fun v=>homogeneousModePotential s (QD v).F) u∧
      fieldOfModePotential s 0 (homogeneousModePotential s (Q u).F) (homogeneousModePotential s (QD u).F)=(Q u).F)∧
    (∃D:ℝ→Pair,ActualTwoHorizonDerivative (fun u=>(Q u).F) (fun u=>(D u).F)∧
      ActualTwoHorizonDerivative (fun u=>(Q u).J) (fun u=>(D u).J)∧
      (∀i:Fin 4,divMode s 0 (Q 1).J (D 1).J i=0)∧BianchiMode s 0 (Q 1).F (D 1).F)∧
    ∀u∈Ioc (0:ℝ) 1,
      let G:=efPhysicalMetricJet (homogeneousBackground a u)
      let H:=homogeneousXYVariation (u:ℂ) s (homogeneousV Lx Bx u) (homogeneousVD Lx Dx u) (homogeneousVDD a s Lx Dx u)
        (homogeneousV Ly By u) (homogeneousVD Ly Dy u) (homogeneousVDD a s Ly Dy u)
      (Q u).J=actualDensityTangent (f a u:ℂ) (c*(a:ℂ)) (b*(a:ℂ))
        (homogeneousXYMetric (homogeneousV Lx Bx u) (homogeneousV Ly By u)) (Q u).F∧
      ∀i j:Fin 4,EinsteinVar (a:ℂ) G H (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry (Q u).F) i j=0

theorem actual_homogeneous_dyonic_closed {a:ℝ} (ha:0<a) (h3:a≤3) {s:ℂ} (S:0≤s.re) (s0:s≠0)
    {c b:ℂ} (angle:c^2+b^2=1) {Lx Dx Ly Dy:ℝ→ℂ} (X:RegularEF a 0 0 s Lx Dx) (Y:RegularEF a 0 0 s Ly Dy)
    (Bx By:ℂ):ActualHomogeneousDyonicClosed a s c b Bx By Lx Dx Ly Dy:=by
  have PX:=actual_homogeneous_optical_closed_jet ha.le h3 S s0 X Bx
  have PY:=actual_homogeneous_optical_closed_jet ha.le h3 S s0 Y By
  have M:=actual_homogeneous_pair_maxwell ha.le h3 S s0 X Y Bx By
  let P:=homogeneousOpticalPair a s Bx By Lx Dx Ly Dy
  let Q:=fun u=>rotate c b (P u)
  have QC:PairC1 Q:=(homogeneous_pair_C1 ha.le h3 S s0 X Y Bx By).rotate c b
  obtain ⟨MM,A⟩:=actual_homogeneous_rotated_potential s0 M c b
  obtain ⟨D,FH,JH,_,MH,BH⟩:=actual_closed_horizon_maxwell_rows MM QC (fun _ _=>rfl)
  let G:=fun u=>efPhysicalMetricJet (homogeneousBackground a u)
  let H:=fun u:ℝ=>homogeneousXYVariation (u:ℂ) s (homogeneousV Lx Bx u) (homogeneousVD Lx Dx u)
    (homogeneousVDD a s Lx Dx u) (homogeneousV Ly By u) (homogeneousVD Ly Dy u) (homogeneousVDD a s Ly Dy u)
  have GC:MetricJetC G TipDomain:=homogeneous_background_C a
  have HC:VariationJetC H TipDomain:=(variationC_perm (closed_axial_variation_C PX s 0) xyExchange).plus
    (closed_axial_variation_C PY s 0)
  have EC:∀i j:Fin 4,ContinuousOn (fun u=>EinsteinVar (a:ℂ) (G u) (H u)
      (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry (Q u).F) i j) TipDomain:=
    fun i j=>EinsteinVar_continuous GC HC (TensorC.const _) QC.F.continuous.entry (a:ℂ) i j
  refine ⟨PX,PY,QC,MM,A,⟨D,FH,JH,MH,BH⟩,?_⟩
  intro u U
  have J:(P u).J=actualDensityTangent (f a u:ℂ) (a:ℂ) 0
      (homogeneousXYMetric (homogeneousV Lx Bx u) (homogeneousV Ly By u)) (P u).F:=
    homogeneous_density_exact (a:ℂ) (f a u:ℂ) s _ _ _ _
  have R:actualFieldTangentPair (f a u:ℂ) (a:ℂ) 0
      (homogeneousXYMetric (homogeneousV Lx Bx u) (homogeneousV Ly By u)) (P u).F=P u:=by
    unfold actualFieldTangentPair
    rw [←J]
  have T:=actual_density_tangent_rotate (f a u:ℂ) (a:ℂ) c b
      (homogeneousXYMetric (homogeneousV Lx Bx u) (homogeneousV Ly By u)) (P u).F
  let h:=homogeneousXYMetric (homogeneousV Lx Bx u) (homogeneousV Ly By u)
  let C:=actualFieldTangentPair (f a u:ℂ) (a:ℂ) 0 h (P u).F
  change (rotate c b C).J=actualDensityTangent (f a u:ℂ) (c*(a:ℂ)) (b*(a:ℂ)) h (rotate c b C).F at T
  have CE:C=P u:=R
  rw [CE] at T
  refine ⟨T,?_⟩
  intro i j
  change EinsteinVar (a:ℂ) (G u) (H u) (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry (Q u).F) i j=0
  rcases U.2.lt_or_eq with h|h
  · exact actual_homogeneous_rotated_Einstein ha s c b Bx By angle Lx Dx Ly Dy ⟨U.1,h⟩ i j
  · subst u
    let R:=fun v:ℝ=>EinsteinVar (a:ℂ) (G v) (H v) (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry (Q v).F) i j
    have E:R 1=0:=horizon_zero_of_interior (F:=R) (EC i j) (fun v V=>actual_homogeneous_rotated_Einstein ha s c b Bx By angle Lx Dx Ly Dy V i j)
    exact E

end AdS4CFT3.Planar.Hydro.FiniteKStability.HomogeneousOptical
