import AdS4CFT3.HydroElectricRNFiniteKDyonicClosedJetPack
import AdS4CFT3.HydroElectricRNFiniteKDyonicEinsteinContinuous
/-!
# Complete continuous physical EF metric jets at the closed tip

All lowered metric and inverse entries and actual radial
first/second coordinate jet entries of the unscaled metric
are continuous at the horizon. The only denominators are
powers of the radius, nonzero on (0,1]. All first and second
Fourier partials follow from the same selected physical jet
slots. These statements apply equally at a=3 and a<3.
-/
noncomputable section
set_option maxHeartbeats 400000
open Set Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
open Polar Polar.ComponentCompat Polar.EFCovariant ExtremalAxial
abbrev TipDomain:=Ioc (0:ℝ) 1

def PolarC (p:ℝ→EFComponents):Prop:=∀i,ContinuousOn (fun u=>polarSlot (p u) i) TipDomain
def AxialC (t:ℝ→AxialEFComponents):Prop:=∀i,ContinuousOn (fun u=>axialSlot (t u) i) TipDomain
lemma PolarC.metric {p:ℝ→EFComponents} (C:PolarC p):TensorC (fun u=>efMetricPert (p u)) TipDomain:=by
  intro i j
  unfold efMetricPert invariantMetricMatrix
  dsimp only
  split_ifs
  · exact C 0
  · exact C 1
  · exact C 2
  · exact C 3
  · exact continuousOn_const
lemma AxialC.metric {p:ℝ→AxialEFComponents} (C:AxialC p):TensorC (fun u=>axialOddMetric (p u)) TipDomain:=by
  intro i j
  unfold axialOddMetric
  dsimp only
  split_ifs
  · exact C 0
  · exact C 1
  · exact continuousOn_const
lemma closed_polar_C {p d dd:ℝ→EFComponents} (C:ClosedPolarJets p d dd):PolarC p∧PolarC d∧PolarC dd:=
  ⟨fun i=>(C.all i).valueC,fun i=>(C.all i).slopeC,fun i=>(C.all i).secondC⟩
lemma closed_axial_C {p d dd:ℝ→AxialEFComponents} (C:ClosedAxialJets p d dd):AxialC p∧AxialC d∧AxialC dd:=
  ⟨fun i=>(C.all i).valueC,fun i=>(C.all i).slopeC,fun i=>(C.all i).secondC⟩

lemma radius_power_C (n:ℕ):ContinuousOn (fun u:ℝ=>(u:ℂ)^n) TipDomain:=
  Complex.continuous_ofReal.continuousOn.pow n
lemma radius_power_ne (n:ℕ) (u:ℝ) (U:u∈TipDomain):(u:ℂ)^n≠0:=pow_ne_zero n (ofReal_ne_zero.mpr U.1.ne')
lemma radial_div_C {p:ℝ→ℂ} (C:ContinuousOn p TipDomain) (n:ℕ):
    ContinuousOn (fun u=>p u/(u:ℂ)^n) TipDomain:=C.div (radius_power_C n) (radius_power_ne n)

lemma background_bar_C {A:EFReadoutInput} (F:ContinuousOn A.f TipDomain) (i j:Fin 4):
    ContinuousOn (fun u=>barEF (A.b u) i j) TipDomain:=by
  unfold barEF EFReadoutInput.b
  split_ifs
  · exact F.neg
  all_goals exact continuousOn_const
lemma background_barD_C {A:EFReadoutInput} (H:ContinuousOn A.H TipDomain) (i j:Fin 4):
    ContinuousOn (fun u=>barEFD (A.b u) i j) TipDomain:=by
  unfold barEFD Background.fp Background.K EFReadoutInput.b
  split_ifs
  · have X:ContinuousOn (fun u:ℝ=>(u:ℂ)) TipDomain:=Complex.continuous_ofReal.continuousOn
    have K:ContinuousOn (fun _:ℝ=>A.a*A.q^2) TipDomain:=continuousOn_const
    exact (X.mul (K.sub H)).neg
  · exact continuousOn_const
lemma background_barDD_C {A:EFReadoutInput} (H:ContinuousOn A.H TipDomain) (i j:Fin 4):
    ContinuousOn (fun u=>barEFDD (A.b u) i j) TipDomain:=by
  unfold barEFDD Background.fpp Background.K EFReadoutInput.b
  split_ifs
  · have K:ContinuousOn (fun _:ℝ=>A.a*A.q^2) TipDomain:=continuousOn_const
    exact (((K.sub H).const_mul 2).add ((radius_power_C 2).const_mul (4*A.a))).neg
  · exact continuousOn_const
lemma background_inverse_C {A:EFReadoutInput} (F:ContinuousOn A.f TipDomain) (i j:Fin 4):
    ContinuousOn (fun u=>barredEFInverse (A.b u).f i j) TipDomain:=by
  unfold barredEFInverse EFReadoutInput.b
  split_ifs
  all_goals first | exact F | exact continuousOn_const

theorem ef_physical_metric_jet_C {A:EFReadoutInput} (F:ContinuousOn A.f TipDomain) (H:ContinuousOn A.H TipDomain):
    MetricJetC (fun u=>efPhysicalMetricJet (A.b u)) TipDomain:=by
  constructor
  · intro i j;exact radial_div_C (background_bar_C F i j) 2
  · intro i j;exact (radius_power_C 2).mul (background_inverse_C F i j)
  · intro a i j
    unfold efPhysicalMetricJet
    dsimp only
    split_ifs
    · exact (radial_div_C (background_barD_C H i j) 2).sub
        (radial_div_C ((background_bar_C F i j).const_mul 2) 3)
    · exact continuousOn_const
  · intro a b i j
    unfold efPhysicalMetricJet
    dsimp only
    split_ifs
    · exact ((radial_div_C (background_barDD_C H i j) 2).sub
        (radial_div_C ((background_barD_C H i j).const_mul 4) 3)).add
        (radial_div_C ((background_bar_C F i j).const_mul 6) 4)
    · exact continuousOn_const

/-- A supplied regular tensor readout (barred) and its two genuine
    continuous radial jets generate a continuous physical variation.
    The wave multipliers remain fixed and the conformal derivative
    factors are included explicitly. -/
def variationFromBarred (x s k:ℂ) (p d dd:Tensor):VariationJet:=
  let h:=fun i j=>p i j/x^2
  let hd:=fun i j=>d i j/x^2-2*p i j/x^3
  let hdd:=fun i j=>dd i j/x^2-4*d i j/x^3+6*p i j/x^4
  ⟨h,fun a i j=>if a=1 then hd i j else efWave s k a*h i j,
    fun a b i j=>if a=1∧b=1 then hdd i j else if a=1 then efWave s k b*hd i j else
      if b=1 then efWave s k a*hd i j else efWave s k a*efWave s k b*h i j⟩

theorem variation_from_barred_C {p d dd:ℝ→Tensor} (P:TensorC p TipDomain) (D:TensorC d TipDomain)
    (DD:TensorC dd TipDomain) (s k:ℂ):
    VariationJetC (fun u=>variationFromBarred (u:ℂ) s k (p u) (d u) (dd u)) TipDomain:=by
  have h:=fun i j=>radial_div_C (P i j) 2
  have hd:=fun i j=>(radial_div_C (D i j) 2).sub (radial_div_C ((P i j).const_mul 2) 3)
  have hdd:=fun i j=>((radial_div_C (DD i j) 2).sub (radial_div_C ((D i j).const_mul 4) 3)).add
    (radial_div_C ((P i j).const_mul 6) 4)
  refine ⟨h,?_,?_⟩
  · intro a i j
    unfold variationFromBarred
    dsimp only
    split_ifs
    · exact hd i j
    · exact (h i j).const_mul _
  · intro a b i j
    unfold variationFromBarred
    dsimp only
    split_ifs
    · exact hdd i j
    · exact (hd i j).const_mul _
    · exact (hd i j).const_mul _
    · exact (h i j).const_mul _

theorem closed_polar_variation_C {p d dd:ℝ→EFComponents} (C:ClosedPolarJets p d dd) (s k:ℂ):
    VariationJetC (fun u=>efPhysicalVariationJet (u:ℂ) s k (p u) (d u) (dd u)) TipDomain:=
  variation_from_barred_C (closed_polar_C C).1.metric (closed_polar_C C).2.1.metric (closed_polar_C C).2.2.metric s k

theorem closed_axial_variation_C {p d dd:ℝ→AxialEFComponents} (C:ClosedAxialJets p d dd) (s k:ℂ):
    VariationJetC (fun u=>axialOddVariation (u:ℂ) s k (p u) (d u) (dd u)) TipDomain:=
  variation_from_barred_C (closed_axial_C C).1.metric (closed_axial_C C).2.1.metric (closed_axial_C C).2.2.metric s k

end AdS4CFT3.Planar.Hydro.FiniteKStability.DyonicBulk
