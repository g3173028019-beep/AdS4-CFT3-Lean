import AdS4CFT3.HydroElectricRNFiniteKDyonicBulkMaxwellHodge
import AdS4CFT3.HydroElectricRNFiniteKExtremalTransverseEFCovariant
import AdS4CFT3.HydroElectricRNFiniteKPolarExtremalStaticEFDirect
/-!
# Common physical scaled EF electric representative

The true polar six-component and axial three-component
readouts use the same F_vu=3 electric background and
the same Fourier momentum k in the physical metric.
Assemble their metric and one-form tangents in a single
true pair of F and densitized raised F. Explicit radial
slopes of all six components include the metric
variations, so Maxwell/Bianchi can later be rotated
before rather than after imposing a boundary readout.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open AdS4CFT3.Planar.Dyon
open Polar Polar.ComponentCompat ExtremalAxial

def combinedH (p:EFComponents) (t:AxialEFComponents):EFMetricTangent:=
  ⟨p.vv,p.vu,p.vz,t.vy,p.uu,0,t.uy,0,0,0⟩

def combinedPotential (p:EFComponents) (t:AxialEFComponents):ModePotential:=
  ⟨p.gaugeV,p.gaugeU,0,t.gaugeY⟩

lemma combined_h_components (p:EFComponents) (t:AxialEFComponents) (i j:Fin 4):
    (combinedH p t).entry i j=invariantMetricMatrix p i j+axialOddMetric t i j:=by
  fin_cases i <;>fin_cases j <;>simp [combinedH,EFMetricTangent.entry,invariantMetricMatrix,axialOddMetric]

def combinedDensity (a f s k:ℂ) (p d:EFComponents) (t e:AxialEFComponents):Two:=
  ⟨d.gaugeV-s*p.gaugeU-a*p.vu+a*f*p.uu/2,k*p.gaugeU,
    -e.gaugeY+a*t.uy,k*t.gaugeY,
    s*t.gaugeY+a*t.vy-f*e.gaugeY,-a*p.vz+k*p.gaugeV-k*f*p.gaugeU⟩

def combinedDensityD (a f fp s k:ℂ) (p d dd:EFComponents) (t e ee:AxialEFComponents):Two:=
  ⟨dd.gaugeV-s*d.gaugeU-a*d.vu+a*fp*p.uu/2+a*f*d.uu/2,k*d.gaugeU,
    -ee.gaugeY+a*e.uy,k*e.gaugeY,
    s*e.gaugeY+a*e.vy-fp*e.gaugeY-f*ee.gaugeY,
    -a*d.vz+k*d.gaugeV-k*fp*p.gaugeU-k*f*d.gaugeU⟩

def combinedPair (a f s k:ℂ) (p d:EFComponents) (t e:AxialEFComponents):Pair:=
  ⟨fieldOfModePotential s k (combinedPotential p t) (combinedPotential d e),
    combinedDensity a f s k p d t e⟩

def combinedPairD (a f fp s k:ℂ) (p d dd:EFComponents) (t e ee:AxialEFComponents):Pair:=
  ⟨fieldOfModePotential s k (combinedPotential d e) (combinedPotential dd ee),
    combinedDensityD a f fp s k p d dd t e ee⟩

theorem combined_density_actual (a f s k:ℂ) (p d:EFComponents) (t e:AxialEFComponents):
    (combinedPair a f s k p d t e).J=
      actualDensityTangent f a 0 (combinedH p t) (combinedPair a f s k p d t e).F:=by
  unfold combinedPair actualDensityTangent
  rw [actual_charge_density_metric,Hodge_coeffs]
  simp only [combinedDensity,fieldOfModePotential,combinedH,combinedPotential,
    electricMetricDensity,magneticMetricDensity,chargeMetricFactor,lin]
  congr 1 <;>ring

theorem combined_field_matrix (s k:ℂ) (p d:EFComponents) (t e:AxialEFComponents) (i j:Fin 4):
    entry (combinedPair 3 0 s k p d t e).F i j=
      efFieldPert s k p d i j+axialOddField s k t e i j:=by
  fin_cases i <;>fin_cases j <;>simp [combinedPair,combinedPotential,fieldOfModePotential,entry,
    efFieldPert,efGaugePartialJet,invariantMaxwellVector,axialOddField,axialOddPartial,axialOddGauge,efWave]
    <;>ring

lemma combined_density_matrix (a f s k:ℂ) (p d:EFComponents) (t e:AxialEFComponents) (i j:Fin 4):
    entry (combinedPair a f s k p d t e).J i j=
      efDensityPert a f s k p d i j+axialOddDensity a f s k t e i j:=by
  rw [ef_density_components,axial_odd_density_components]
  fin_cases i <;>fin_cases j <;>simp [combinedPair,combinedDensity,entry,efDensityMatrix,
    efDensVU,efDensVZ,efDensUZ,axialOddDensityMatrix] <;>ring

structure CombinedJetAt (p d dd:ℝ→EFComponents) (t e ee:ℝ→AxialEFComponents) (u:ℝ):Prop where
  vv:HasDerivAt (fun x=>(p x).vv) (d u).vv u
  vu:HasDerivAt (fun x=>(p x).vu) (d u).vu u
  uu:HasDerivAt (fun x=>(p x).uu) (d u).uu u
  vz:HasDerivAt (fun x=>(p x).vz) (d u).vz u
  gv:HasDerivAt (fun x=>(p x).gaugeV) (d u).gaugeV u
  gu:HasDerivAt (fun x=>(p x).gaugeU) (d u).gaugeU u
  gv2:HasDerivAt (fun x=>(d x).gaugeV) (dd u).gaugeV u
  gu2:HasDerivAt (fun x=>(d x).gaugeU) (dd u).gaugeU u
  vy:HasDerivAt (fun x=>(t x).vy) (e u).vy u
  uy:HasDerivAt (fun x=>(t x).uy) (e u).uy u
  gy:HasDerivAt (fun x=>(t x).gaugeY) (e u).gaugeY u
  gy2:HasDerivAt (fun x=>(e x).gaugeY) (ee u).gaugeY u

theorem combined_true_pair_deriv {a s k:ℂ} {p d dd:ℝ→EFComponents} {t e ee:ℝ→AxialEFComponents}
    {f df:ℝ→ℂ} {u:ℝ} (F:HasDerivAt f (df u) u) (A:CombinedJetAt p d dd t e ee u):
    ActualPairDeriv (fun x=>combinedPair a (f x) s k (p x) (d x) (t x) (e x))
      (fun x=>combinedPairD a (f x) (df x) s k (p x) (d x) (dd x) (t x) (e x) (ee x)) u:=by
  constructor
  · constructor
    · exact (A.gu.const_mul s).sub A.gv2
    · simpa [combinedPair,combinedPairD,fieldOfModePotential,combinedPotential] using A.gv.const_mul (-k)
    · exact A.gy.const_mul s
    · exact A.gy.const_mul k
    · exact A.gy2.neg
    · simpa [combinedPair,combinedPairD,fieldOfModePotential,combinedPotential] using A.gu.const_mul (-k)
  · constructor
    · apply ((((A.gv2.sub (A.gu.const_mul s)).sub (A.vu.const_mul a))).add
        (((F.const_mul a).fun_mul A.uu).div_const 2)).congr_deriv
      simp [combinedPairD,combinedDensityD]
      ring
    · exact A.gu.const_mul k
    · exact A.gy2.neg.add (A.uy.const_mul a)
    · exact A.gy.const_mul k
    · apply (((A.gy.const_mul s).add (A.vy.const_mul a)).sub (F.fun_mul A.gy2)).congr_deriv
      simp [combinedPairD,combinedDensityD] <;>ring
    · apply (((A.vz.const_mul (-a)).add (A.gv.const_mul k)).sub
        ((F.const_mul k).fun_mul A.gu)).congr_deriv
      simp [combinedPairD,combinedDensityD]
      ring

lemma combined_bianchi (a f fp s k:ℂ) (p d dd:EFComponents) (t e ee:AxialEFComponents):
    BianchiMode s k (combinedPair a f s k p d t e).F (combinedPairD a f fp s k p d dd t e ee).F:=by
  constructor <;>simp [combinedPair,combinedPairD,fieldOfModePotential,combinedPotential] <;>ring

lemma ActualTwoDeriv.entryD {T D:ℝ→Two} {u:ℝ} (A:ActualTwoDeriv T D u) (i j:Fin 4):
    HasDerivAt (fun v=>entry (T v) i j) (entry (D u) i j) u:=by
  fin_cases i <;>fin_cases j <;>simp [entry]
  all_goals first | exact A.vu | exact A.vx | exact A.vy | exact A.xy | exact A.yu | exact A.ux |
    exact A.vu.neg | exact A.vx.neg | exact A.vy.neg | exact A.xy.neg | exact A.yu.neg | exact A.ux.neg |
    exact hasDerivAt_const u (0:ℂ)

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
