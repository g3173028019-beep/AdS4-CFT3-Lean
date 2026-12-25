import AdS4CFT3.DiskQESCovariantJacobi
import AdS4CFT3.DiskQESAngularSusceptibility

/-!
# Covariant QES normal doublet and saddle value for a polarized entropy ring

An extremal Lorentzian surface is not a joint minimum in its two
normal components. The actual signed area Hessian and the sharp
spatial ring response give a lower bound in the spatial direction
and an upper bound in the temporal direction. The response involves
J_space²−J_time² and is invariant under a boost of the normal frame.
This is the shape-induced term on a vacuum disk, not a calculation of
the bulk state entropy or a global dynamical QES theorem.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.Covariant
open Angular Harmonic

theorem measured_normal_modes {n : ℕ} (hn : 0<n) (t c s dc ds C S dC dS : ℝ) :
    (∫φ in (0:ℝ)..2*π,signedDensity t (wave n dc ds φ) (waveFlux n c s φ) (wave n dC dS φ) (waveFlux n C S φ))=
      pairHessian n t c s dc ds-pairHessian n t C S dC dS := by
  have W (x y a b : ℝ) : Continuous (fun φ=>quadratic t (wave n a b φ) (waveFlux n x y φ)) := by
    have A:=wave_cont n a b; have B:=wave_cont n (n*y) (-n*x)
    unfold quadratic waveFlux; fun_prop
  unfold signedDensity; rw [intervalIntegral.integral_sub ((W c s dc ds).intervalIntegrable _ _) ((W C S dC dS).intervalIntegrable _ _),
    actual_hessian hn,actual_hessian hn]

def saddleBest (n s js jt : ℝ) := normalizedBest n s js-normalizedBest n s (-jt)
def saddleScore (n s js jt : ℝ) (x dx y dy : ℝ→ℝ) := ringScore n s js x dx-ringScore n s (-jt) y dy

theorem saddle_norm (n s js jt : ℝ) : saddleBest n s js jt=π*green n s s*(js^2-jt^2)/2 := by
  unfold saddleBest normalizedBest; ring

theorem spatial_direction {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) {x dx : ℝ→ℝ} (H : Continuous x) (V : Continuous dx)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt x (dx t) t) (anchor : x 0=0)
    (I : IntervalIntegrable (modeNormDensity n x dx) volume 0 1) (js jt : ℝ) :
    saddleBest n s js jt≤ringScore n s js x dx-normalizedBest n s (-jt) :=
  sub_le_sub_right (ring_score_lower hn hs H V D anchor I js) _

theorem temporal_direction {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) {y dy : ℝ→ℝ} (H : Continuous y) (V : Continuous dy)
    (D : ∀t∈Ioo (0:ℝ) 1,HasDerivAt y (dy t) t) (anchor : y 0=0)
    (I : IntervalIntegrable (modeNormDensity n y dy) volume 0 1) (js jt : ℝ) :
    normalizedBest n s js-ringScore n s (-jt) y dy ≤ saddleBest n s js jt :=
  sub_le_sub_left (ring_score_lower hn hs H V D anchor I (-jt)) _

theorem physical_saddle_readout {n s : ℝ} (hn : 1<n) (hs : s∈Ioo (0:ℝ) 1) (js jt : ℝ) :
    Tendsto (fun z:ℝ×ℝ=>π*((js^2-jt^2)*cutoffEnergy n s z.1 z.2/2+
      js*(js*green n s s)+jt*(-jt*green n s s))) ((𝓝[>] 0) ×ˢ (𝓝[<] 1)) (𝓝 (saddleBest n s js jt)) := by
  apply ((response_attains hn hs js).sub (response_attains hn hs (-jt))).congr
  intro z; ring

def spaceBoost (χ x y : ℝ) := cosh χ*x+sinh χ*y
def timeBoost (χ x y : ℝ) := sinh χ*x+cosh χ*y

theorem boost_invariant (n s χ x y : ℝ) :
    saddleBest n s (spaceBoost χ x y) (timeBoost χ x y)=saddleBest n s x y := by
  rw [saddle_norm,saddle_norm]; unfold spaceBoost timeBoost
  have B:=cosh_sq_sub_sinh_sq χ
  linear_combination (π*green n s s*(x^2-y^2)/2)*B

theorem null_entropy_source (n s j σ : ℝ) (unit : σ^2=1) : saddleBest n s j (σ*j)=0 := by
  rw [saddle_norm,mul_pow,unit]; ring

theorem quadrupole_covariant (js jt L G : ℝ) :
    (4*G/L^2)*saddleBest 2 (1/2) js jt= -2*π*G*(js^2-jt^2)/(27*L^2) := by
  rw [saddle_norm,measured_half_depth]; ring

#print axioms measured_normal_modes
#print axioms physical_saddle_readout
#print axioms boost_invariant
end AdS4CFT3.DiskQES.Covariant
