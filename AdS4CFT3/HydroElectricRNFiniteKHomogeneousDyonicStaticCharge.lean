import AdS4CFT3.HydroElectricRNFiniteKHomogeneousScalarCovariant
import AdS4CFT3.HydroElectricRNFiniteKHomogeneousDyonicEinstein
/-!
# Genuine static homogeneous mass, parallel charge and angle variations

A constant transverse magnetic two-form is allowed at zero
frequency and zero momentum, but it is not recoverable from
a homogeneous Fourier potential. Its local potential is
linear in one Cartesian coordinate. The perpendicular charge
direction has vanishing first-order stress on the electric
background, so it can be joined to the exact mass and radial
charge modes and then rotated to the actual dyonic background.
-/
noncomputable section
set_option maxHeartbeats 500000
open Real Complex Set BigOperators
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar
open AdS4CFT3.Planar.Dyon
open EFCovariant DyonicBulk

def scalarPhysicalMetric (e:ScalarFields):EFMetricTangent:=⟨e.A,e.B,0,0,0,0,0,0,0,0⟩
def scalarChargePair (a B Q P:ℂ):Pair:=⟨chargeTwo (-a*B-Q) P,chargeTwo Q P⟩

lemma scalar_charge_pair_density (a f B M Q P E0:ℂ):
    (scalarChargePair a B Q P).J=actualDensityTangent f a 0 (scalarPhysicalMetric ⟨M,B,E0⟩)
      (scalarChargePair a B Q P).F:=by
  unfold scalarChargePair actualDensityTangent
  dsimp only
  rw [actual_charge_density_metric,Hodge_coeffs]
  simp [scalarPhysicalMetric,electricMetricDensity,magneticMetricDensity,chargeMetricFactor,chargeTwo,lin] <;>ring

lemma perpendicular_cross_zero (a P:ℂ) (i j:Fin 4):
    densityCross (chargeTwo 0 P) (chargeTwo a 0) i j=0 ∧
      densityCross (chargeTwo (-a) 0) (chargeTwo 0 P) i j=0:=by
  fin_cases i <;>fin_cases j <;> simp [densityCross,chargeTwo,entry,Fin.sum_univ_four]

lemma scalar_charge_actual_stress {u:ℂ} (u0:u≠0) (f a B M Q P E0:ℂ):
    ∀i j:Fin 4,
    stressVar (actualPhysicalStressJet u f) (actualPhysicalTangentJet u (scalarPhysicalMetric ⟨M,B,E0⟩))
      (entry (chargeTwo a 0)) (entry (scalarChargePair a B Q P).F) i j =
    stressVar (actualPhysicalStressJet u f) (actualPhysicalTangentJet u (scalarPhysicalMetric ⟨M,B,E0⟩))
      (entry (chargeTwo a 0)) (entry (scalarChargePair a B Q 0).F) i j:=by
  let h:=scalarPhysicalMetric ⟨M,B,E0⟩
  let R:=scalarChargePair a B Q P
  let T:=scalarChargePair a B Q 0
  have RX:actualFieldTangentPair f a 0 h R.F=R:=by
    unfold actualFieldTangentPair
    rw [←scalar_charge_pair_density a f B M Q P E0]
  have TX:actualFieldTangentPair f a 0 h T.F=T:=by
    unfold actualFieldTangentPair
    rw [←scalar_charge_pair_density a f B M Q 0 E0]
  have E:actualBackgroundPair f a 0=⟨chargeTwo a 0,chargeTwo (-a) 0⟩:=by
    unfold actualBackgroundPair metricPair
    rw [Hodge_coeffs]
    simp [chargeTwo]
  have D:∀i j:Fin 4,densityStressTangent (actualBackgroundPair f a 0) R i j=
      densityStressTangent (actualBackgroundPair f a 0) T i j:=by
    intro i j
    rw [E]
    fin_cases i <;>fin_cases j <;>simp [densityStressTangent,densityCross,R,T,scalarChargePair,chargeTwo,entry,Fin.sum_univ_four] <;>ring
  intro i j
  change stressVar _ _ _ (entry R.F) i j=stressVar _ _ _ (entry T.F) i j
  rw [physical_density_stress_scale u0,physical_density_stress_scale u0]
  have L:=actual_covariant_density_bridge_all f a 0 h R.F i j
  have R':=actual_covariant_density_bridge_all f a 0 h T.F i j
  unfold actualCovariantDensityBridge at L R'
  rw [L,R',RX,TX]
  apply congrArg (fun x:ℂ=>u^2*x)
  unfold covariantDensityTangent
  simp_rw [D]

lemma scalar_metric_value (u:ℂ) (e d dd:ScalarFields):
    (efPhysicalVariationJet u 0 0 (pack e) (pack d) (pack dd)).h=
      (actualPhysicalTangentJet u (scalarPhysicalMetric e)).h:=by
  funext i j
  fin_cases i <;>fin_cases j <;>rfl

lemma scalar_charge_field_zero (a B Q E0 A E F:ℂ):
    entry (scalarChargePair a B Q 0).F=
      efFieldPert 0 0 (pack ⟨A,B,E0⟩) (pack ⟨E,F,a*B+Q⟩):=by
  funext i j
  fin_cases i <;>fin_cases j <;>
    simp [scalarChargePair,chargeTwo,entry,efFieldPert,efGaugePartialJet,invariantMaxwellVector,pack] <;>ring

theorem actual_static_dyonic_charge_Einstein {a:ℝ} (apos:0<a) (c b B M Q P E0:ℂ)
    (angle:c^2+b^2=1) {u:ℝ} (U:u∈Ioo 0 1):
    let G:=efPhysicalMetricJet (homogeneousBackground a u)
    let H:=efPhysicalVariationJet (u:ℂ) 0 0 (pack (scalarField a B M Q E0 u))
      (pack (scalarSlope a B M Q u)) (pack (scalarSecond a B M Q u))
    let R:=rotate c b (scalarChargePair (a:ℂ) B Q P)
    ∀i j:Fin 4,EinsteinVar (a:ℂ) G H (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry R.F) i j=0:=by
  let G:=efPhysicalMetricJet (homogeneousBackground a u)
  let e:=scalarField a B M Q E0 u
  let d:=scalarSlope a B M Q u
  let dd:=scalarSecond a B M Q u
  let H:=efPhysicalVariationJet (u:ℂ) 0 0 (pack e) (pack d) (pack dd)
  let h:=scalarPhysicalMetric e
  let R:=scalarChargePair (a:ℂ) B Q P
  let T:=scalarChargePair (a:ℂ) B Q 0
  let Z:=rotate c b R
  have a0:(u:ℂ)≠0:=ofReal_ne_zero.mpr U.1.ne'
  have RC:actualFieldTangentPair (f a u:ℂ) (a:ℂ) 0 h R.F=R:=by
    unfold actualFieldTangentPair
    rw [←scalar_charge_pair_density (a:ℂ) (f a u:ℂ) B e.A Q P e.E]
  obtain ⟨g,w⟩:=polar_background_value (homogeneousBackground a u)
  have V:H.h=(actualPhysicalTangentJet (u:ℂ) h).h:=scalar_metric_value (u:ℂ) e d dd
  have E0':entry (chargeTwo (a:ℂ) 0)=efFieldBackground (a:ℂ):=by
    funext i j;fin_cases i <;>fin_cases j <;>simp [entry,chargeTwo,efFieldBackground]
  have E1:entry T.F=efFieldPert 0 0 (pack e) (pack d):=scalar_charge_field_zero (a:ℂ) B Q e.E e.A d.A d.B
  obtain ⟨_,_,_,_,_,_,Ein,_⟩:=actual_homogeneous_scalar_full_covariant a apos 0 B M Q E0 (zero_mul M) (zero_mul Q)
  change ∀i j:Fin 4,EinsteinVar (a:ℂ) G H (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry Z.F) i j=0
  intro i j
  have E:EinsteinVar (a:ℂ) G H (entry (chargeTwo (a:ℂ) 0)) (entry T.F) i j=0:=by
    rw [E0',E1]
    exact Ein u U i j
  have A:=actual_covariant_stress_duality a0 (f a u:ℂ) (a:ℂ) c b h R.F angle i j
  rw [RC] at A
  have B':=scalar_charge_actual_stress a0 (f a u:ℂ) (a:ℂ) B e.A Q P e.E i j
  have S:stressVar G H (entry (chargeTwo (c*(a:ℂ)) (b*(a:ℂ)))) (entry Z.F) i j=
      stressVar G H (entry (chargeTwo (a:ℂ) 0)) (entry T.F) i j:=by
    rw [stress_value_jet_congr g w V,stress_value_jet_congr g w V]
    exact A.trans B'
  unfold EinsteinVar at E ⊢
  rw [S]
  exact E

theorem actual_static_dyonic_charge_maxwell (a B Q P c b:ℂ):
    let Z:=rotate c b (scalarChargePair a B Q P)
    let D:Two:=⟨0,0,0,0,0,0⟩
    (∀u:ℝ,ActualPairDeriv (fun _=>Z) (fun _=>⟨D,D⟩) u)∧
      (∀i:Fin 4,divMode 0 0 Z.J D i=0)∧BianchiMode 0 0 Z.F D:=by
  dsimp only
  refine ⟨fun u=>⟨⟨hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _⟩,
    ⟨hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _,hasDerivAt_const u _⟩⟩,?_,?_⟩
  · intro i;fin_cases i <;> simp [divMode,entry]
  · constructor <;>simp

/-- A true local Cartesian potential for the independent constant
magnetic source: A_y=p x, and A_v=−q u+e₀. -/
theorem static_charge_local_potential (q p e0:ℂ) (u x:ℝ):
    HasDerivAt (fun v:ℝ=>e0-q*(v:ℂ)) (-q) u ∧
    HasDerivAt (fun y:ℝ=>p*(y:ℂ)) p x:=by
  have U:HasDerivAt (fun v:ℝ=>(v:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt
  have X:HasDerivAt (fun y:ℝ=>(y:ℂ)) 1 x:=Complex.ofRealCLM.hasDerivAt
  exact ⟨by simpa using (hasDerivAt_const u e0).fun_sub (U.const_mul q),by simpa using X.const_mul p⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat.Homogeneous.Scalar
