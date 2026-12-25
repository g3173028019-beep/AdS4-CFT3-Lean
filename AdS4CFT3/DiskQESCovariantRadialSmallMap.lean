import AdS4CFT3.DiskQESCovariantRadialIntegralMaps

/-! # Actual coupled radial response map on a complete physical chart box

The two unknowns are the true spatial log-height and normalized
spatial radial current. Temporal normalized current is supplied
by its own independent state-tail law. Each map uses the exact
Lorentzian inverse determinant, not a perturbative replacement.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic AnnularRT AnnularHRT

abbrev CovariantRadialPair := RadialClosedHeight × RadialClosedHeight
abbrev CovariantRadialBox := {v : CovariantRadialPair // ‖v‖≤1/16}

theorem radial_small_box_complete : CompleteSpace CovariantRadialBox := by
  have C:IsClosed {v:CovariantRadialPair | ‖v‖≤1/16}:=isClosed_le continuous_norm continuous_const
  exact C.isComplete.completeSpace_coe

theorem radial_small_box_bounds (v : CovariantRadialBox) (t : RadialClosedChart):
    |v.1.1 t|≤1/16 ∧ |v.1.2 t|≤1/16 := by
  constructor
  · exact ((v.1.1.norm_coe_le_norm t).trans (norm_fst_le v.1)).trans v.2
  · exact ((v.1.2.norm_coe_le_norm t).trans (norm_snd_le v.1)).trans v.2

theorem radial_small_box_difference (v w : CovariantRadialBox) (t : RadialClosedChart):
    |v.1.1 t-w.1.1 t|≤‖v.1-w.1‖ ∧ |v.1.2 t-w.1.2 t|≤‖v.1-w.1‖ := by
  have F:=norm_fst_le (v.1-w.1)
  have G:=norm_snd_le (v.1-w.1)
  exact ⟨((v.1.1-w.1.1).norm_coe_le_norm t).trans F,((v.1.2-w.1.2).norm_coe_le_norm t).trans G⟩

def radialSmallGapMap (v : CovariantRadialBox) (k : RadialClosedHeight):RadialClosedHeight :=
  ⟨fun t=>radialNormalizedGap t (v.1.1 t) (v.1.2 t) (k t),by
    have H:=v.1.1.continuous
    have Y:=v.1.2.continuous
    have K:=k.continuous
    have V:Continuous (fun t:RadialClosedChart=>radialGapWeight t):=by
      unfold radialGapWeight
      apply ((continuous_subtype_val.pow 4).mul (continuous_const.sub continuous_subtype_val)).div
        (continuous_const.add continuous_subtype_val)
      intro t
      have T:=t.2.1
      change (1:ℝ)+(t:ℝ)≠0
      linarith only [T]
    unfold radialNormalizedGap radialInverseRedshift
    fun_prop⟩

theorem radial_small_gap_map_pos (v : CovariantRadialBox) (k : RadialClosedHeight) (t : RadialClosedChart):
    0<radialSmallGapMap v k t := by
  exact lt_of_lt_of_le (by norm_num : (0:ℝ)<3/4)
    (radial_normalized_gap_spatial_bound t.2 ((radial_small_box_bounds v t).2.trans (by norm_num)))

def radialClosedSlopeWeight : RadialClosedHeight :=
  ⟨fun t=>radialSlopeWeight t,by
    unfold radialSlopeWeight
    apply (continuous_subtype_val.pow 2).div (continuous_const.add continuous_subtype_val)
    intro t
    have T:=t.2.1
    change (1:ℝ)+(t:ℝ)≠0
    linarith only [T]⟩

def radialSmallSpatialMap (v : CovariantRadialBox) (k : RadialClosedHeight):RadialClosedHeight :=
  ⟨fun t=>radialNormalizedSpatial t (v.1.1 t) (v.1.2 t) (k t),by
    change Continuous (fun t=>radialClosedSlopeWeight t*v.1.2 t/sqrt (radialSmallGapMap v k t))
    have A:=radialClosedSlopeWeight.continuous
    have Y:=v.1.2.continuous
    apply (A.mul Y).div ((radialSmallGapMap v k).continuous.sqrt)
    exact fun t=>(sqrt_pos.mpr (radial_small_gap_map_pos v k t)).ne'⟩

def radialSmallTemporalMap (v : CovariantRadialBox) (k : RadialClosedHeight):RadialClosedHeight :=
  ⟨fun t=>radialNormalizedTemporal t (v.1.1 t) (v.1.2 t) (k t),by
    change Continuous (fun t=>radialClosedSlopeWeight t*radialInverseRedshift (v.1.1 t)*k t/sqrt (radialSmallGapMap v k t))
    have A:=radialClosedSlopeWeight.continuous
    have H:=v.1.1.continuous
    have R:Continuous (fun t=>radialInverseRedshift (v.1.1 t)):=by unfold radialInverseRedshift;fun_prop
    apply ((A.mul R).mul k.continuous).div ((radialSmallGapMap v k).continuous.sqrt)
    exact fun t=>(sqrt_pos.mpr (radial_small_gap_map_pos v k t)).ne'⟩

def radialClosedAxisWeight : RadialClosedHeight :=
  ⟨fun t=>1-(t:ℝ),continuous_const.sub continuous_subtype_val⟩

def radialSmallBackreaction (v : CovariantRadialBox) (k : RadialClosedHeight):RadialClosedHeight :=
  radialSmallTemporalMap v k*(radialClosedAxisWeight*k)

theorem radial_small_axis_bound (k : RadialClosedHeight) (K : ‖k‖≤1/16) (t : RadialClosedChart):
    |(radialClosedAxisWeight*k) t|≤1/16 := by
  have T:=t.2
  have B:|k t|≤1/16:=(k.norm_coe_le_norm t).trans K
  change |(1-(t:ℝ))*k t|≤1/16
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr T.2)]
  nlinarith only [mul_le_mul (show 1-(t:ℝ)≤1 by linarith only [T.1]) B (abs_nonneg _) zero_le_one]

theorem radial_small_backreaction_bound (v : CovariantRadialBox) (k : RadialClosedHeight) (K : ‖k‖≤1/16):
    ‖radialSmallBackreaction v k‖≤1/64 := by
  apply (ContinuousMap.norm_le _ (by norm_num)).mpr
  intro t
  obtain ⟨H,Y⟩:=radial_small_box_bounds v t
  have K0:|k t|≤1/16:=(k.norm_coe_le_norm t).trans K
  have E:|radialSmallTemporalMap v k t|≤(t:ℝ)^2/4:=(radial_small_slope_bounds t.2 H Y K0).2
  have T0:(t:ℝ)^2≤1:=by simpa using pow_le_pow_left₀ t.2.1 t.2.2 2
  have E0:|radialSmallTemporalMap v k t|≤1/4:=by linarith only [E,T0]
  have J:=radial_small_axis_bound k K t
  change |radialSmallTemporalMap v k t*(radialClosedAxisWeight*k) t|≤1/64
  rw [abs_mul]
  nlinarith only [mul_le_mul E0 J (abs_nonneg _) (by norm_num : 0≤(1/4:ℝ))]

def radialSmallResponse (v : CovariantRadialBox) (k Fs : RadialClosedHeight):CovariantRadialPair :=
  (radialClosedPrefix (radialSmallSpatialMap v k),-radialClosedTailAverage (radialSmallBackreaction v k+Fs))

theorem radial_small_response_in_box (v : CovariantRadialBox) (k Fs : RadialClosedHeight)
    (K : ‖k‖≤1/16) (S : ‖Fs‖≤1/32):
    ‖radialSmallResponse v k Fs‖≤1/16 := by
  have H:‖radialClosedPrefix (radialSmallSpatialMap v k)‖≤(1/8:ℝ)/3:=by
    apply radial_closed_prefix_weight_bound _ (by norm_num)
    intro t
    obtain ⟨A,B⟩:=radial_small_box_bounds v t
    have C:|k t|≤1/16:=(k.norm_coe_le_norm t).trans K
    have E:|radialSmallSpatialMap v k t|≤(t:ℝ)^2/8:=(radial_small_slope_bounds t.2 A B C).1
    linarith only [E]
  have Y:‖-radialClosedTailAverage (radialSmallBackreaction v k+Fs)‖≤1/16:=by
    rw [norm_neg]
    have E:=radial_closed_tail_norm_le (radialSmallBackreaction v k+Fs)
    have E0:=norm_add_le (radialSmallBackreaction v k) Fs
    have J:=radial_small_backreaction_bound v k K
    linarith only [E,E0,J,S]
  unfold radialSmallResponse
  rw [Prod.norm_mk]
  exact max_le (H.trans (by norm_num)) Y

def radialSmallResponseBox (k Fs : RadialClosedHeight) (K : ‖k‖≤1/16) (S : ‖Fs‖≤1/32)
    (v : CovariantRadialBox):CovariantRadialBox :=
  ⟨radialSmallResponse v k Fs,radial_small_response_in_box v k Fs K S⟩

#print axioms radial_small_response_in_box
end AdS4CFT3.DiskQES.Covariant
