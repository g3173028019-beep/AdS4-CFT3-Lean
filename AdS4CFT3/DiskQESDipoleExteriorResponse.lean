import AdS4CFT3.DiskQESDipoleWeightedInversion
import AdS4CFT3.DiskQESWeightedEndpointAnalysis
import Mathlib.Analysis.Calculus.LHopital

/-!
# Actual compact-interior dipole response at the two physical endpoints

For a genuine leading compact-interior source, the true exceptional
dipole Green response is exactly a multiple of the rim-normalized
mode near the boundary, and of the regular square-root mode near
the axis. The rim seed satisfies seed/t³→1/3 and the actual rim
slope/t²→1 from reduction of order, giving the physical UV trace
of the dipole solution without inserting n=1 into a singular
Wronskian formula.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Dipole
open AnnularRT

def rimAmplitude (j : ℝ→ℝ) := -toAxis j 0
def axisAmplitude (j : ℝ→ℝ) := -fromRim j 1

theorem dipole_rim_exterior {j : ℝ→ℝ} (S : Angular.InteriorSource j):
    ∀ᶠ t in 𝓝[>] (0:ℝ),response j t=rimAmplitude j*rimMode t ∧
      responseSlope j t=rimAmplitude j*rimSlope t := by
  have Z0: (0:ℝ)∉tsupport j:=fun X=>(lt_irrefl _) (S.support X).1
  have R:=Angular.tail_integral_zero Z0 rimMode
  have A:=Angular.tail_integral_zero Z0 axisMode
  have H:∀ᶠ t in 𝓝[>] (0:ℝ),toAxis j t=toAxis j 0:=by
    have C:Continuous (fun x=>axisMode x*j x):=(compact_dipole_products S).2
    filter_upwards [A.filter_mono nhdsWithin_le_nhds] with t T
    have E:=intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (μ:=volume) 0 t)
      (C.intervalIntegrable (μ:=volume) t 1)
    unfold toAxis
    rw [intervalIntegral.integral_symm (a:=t) (b:=0),T,neg_zero,zero_add] at E
    exact E
  filter_upwards [R.filter_mono nhdsWithin_le_nhds,H] with t E F
  unfold response responseSlope rimAmplitude fromRim
  rw [intervalIntegral.integral_symm (a:=t) (b:=0),E,neg_zero,F]
  constructor <;>ring

theorem dipole_axis_exterior {j : ℝ→ℝ} (S : Angular.InteriorSource j):
    ∀ᶠ t in 𝓝[<] (1:ℝ),response j t=axisAmplitude j*axisMode t ∧
      responseSlope j t=axisAmplitude j*axisSlope t := by
  have Z1:(1:ℝ)∉tsupport j:=fun X=>(lt_irrefl _) (S.support X).2
  have H:=Angular.tail_integral_zero Z1 rimMode
  have K:=Angular.tail_integral_zero Z1 axisMode
  have C:Continuous (fun x=>rimMode x*j x):=(compact_dipole_products S).1
  filter_upwards [H.filter_mono nhdsWithin_le_nhds,K.filter_mono nhdsWithin_le_nhds] with t E F
  have Z:fromRim j t=fromRim j 1:=by
    have L:=intervalIntegral.integral_add_adjacent_intervals (C.intervalIntegrable (μ:=volume) 0 t)
      (C.intervalIntegrable (μ:=volume) t 1)
    unfold fromRim;rwa [E,add_zero] at L
  unfold response responseSlope axisAmplitude toAxis
  rw [Z,F]
  constructor <;>ring

theorem dipole_seed_rim_zero : Tendsto seed (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H:ContinuousAt seed 0:=(seed_derivative (show (0:ℝ)∈Ico 0 1 by norm_num)).continuousAt
  have E:seed 0=0:=by simp [seed]
  simpa [E] using H.continuousWithinAt.tendsto (s:=Ioi (0:ℝ))

theorem dipole_seed_rim_cubic :
    Tendsto (fun t=>seed t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (1/3)) := by
  have C:ContinuousAt (fun t:ℝ=>1/(3*(1-t^2)^2)) 0:=by fun_prop (disch:=norm_num)
  have H:=C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ));norm_num at H
  have G:ContinuousAt (fun t:ℝ=>t^3) 0:=by fun_prop
  have L:=G.continuousWithinAt.tendsto (s:=Ioi (0:ℝ));norm_num at L
  have V:Tendsto (fun t=>seedSlope t/(3*t^2)) (𝓝[>] (0:ℝ)) (𝓝 (1/3)):=by
    apply H.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold seedSlope
    field_simp [T.1.ne',(gap_positive ⟨T.1.le,T.2⟩).ne'] <;>ring
  apply HasDerivAt.lhopital_zero_right_on_Ioo (b:=1) (by norm_num)
    (fun t T=>seed_derivative ⟨T.1.le,T.2⟩) _ _
    dipole_seed_rim_zero L V
  · intro t T;convert (hasDerivAt_id' t).fun_pow 3 using 1 <;>norm_num
  · intro t T;exact mul_ne_zero (by norm_num) (pow_ne_zero _ T.1.ne')

theorem dipole_axis_mode_rim_one :
    Tendsto axisMode (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have C:Continuous axisMode:=by unfold axisMode;fun_prop
  have H:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  simpa [axisMode] using H

theorem dipole_rim_mode_cubic :
    Tendsto (fun t=>rimMode t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (1/3)) := by
  have H:=dipole_axis_mode_rim_one.mul dipole_seed_rim_cubic
  rw [one_mul] at H
  apply H.congr;intro t;unfold rimMode;ring

theorem dipole_rim_slope_quadratic :
    Tendsto (fun t=>rimSlope t/t^2) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have C:ContinuousAt (fun t:ℝ=>1/(1-t^2)^2) 0:=by fun_prop (disch:=norm_num)
  have U:=C.continuousWithinAt.tendsto (s:=Ioi (0:ℝ));norm_num at U
  have A:=(X.pow 2).mul dipole_seed_rim_cubic
  rw [zero_pow (by decide),zero_mul] at A
  have B:=A.div dipole_axis_mode_rim_one one_ne_zero
  rw [zero_div] at B
  have H:=(B.neg).add (dipole_axis_mode_rim_one.mul U)
  norm_num at H
  apply H.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  have V:axisMode t≠0:=(axis_positive ⟨T.1.le,T.2⟩).ne'
  unfold rimSlope axisSlope seedSlope
  field_simp [V,T.1.ne',(gap_positive ⟨T.1.le,T.2⟩).ne'] <;>ring

theorem actual_dipole_leading_rim_jet {j : ℝ→ℝ} (J : Angular.InteriorSource j):
    Tendsto (fun t=>response j t/t^3) (𝓝[>] (0:ℝ)) (𝓝 (rimAmplitude j/3)) ∧
      Tendsto (fun t=>responseSlope j t/t^2) (𝓝[>] (0:ℝ)) (𝓝 (rimAmplitude j)) := by
  constructor
  · have H:=dipole_rim_mode_cubic.const_mul (rimAmplitude j)
    rw [mul_one_div] at H
    apply H.congr'
    filter_upwards [dipole_rim_exterior J] with t E
    rw [E.1];ring
  · have H:=dipole_rim_slope_quadratic.const_mul (rimAmplitude j)
    rw [mul_one] at H
    apply H.congr'
    filter_upwards [dipole_rim_exterior J] with t E
    rw [E.2];ring

#print axioms actual_dipole_leading_rim_jet
end AdS4CFT3.DiskQES.Dipole
