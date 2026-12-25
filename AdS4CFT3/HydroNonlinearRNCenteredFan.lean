import AdS4CFT3.HydroNonlinearRNSimpleWaves
import AdS4CFT3.HydroNonlinearRNCharacteristicMap

/-!
# A finite centered rarefaction, from one homogeneous RN state to another

Inside the sound cone the local lab signal speed equals x/t. Outside
the fan the incoming and outgoing homogeneous plateaus are joined
continuously, not by an entropy-producing shock. The pressure and
charge are lifted from one constant horizon tag, while the radius and
the fluid rapidity may both change by a finite factor.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 520000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

theorem inverse_rapidity {c : ℝ} (b : |c|<1) (y : ℝ) : signalRapidity c (velocity c y)=y := by
  have a:=sound_velocity_as_rapidity (Real.artanh c) y
  rw [Real.tanh_artanh (abs_lt.mp b)] at a; unfold signalRapidity; rw [a,Real.artanh_tanh]; ring

theorem velocities_increase {c : ℝ} (b : |c|<1) : StrictMono (velocity c) := by
  apply strictMono_of_deriv_pos; intro x; rw [(velocity_gradient b x).deriv]
  exact sound_genuinely_nonlinear b x

def fanRapidity (c : ℝ) : Field := fun t x=>signalRapidity c (x/t)
def clampSpeed (l h x : ℝ) := max l (min x h)
def joinedFan (c yL yR : ℝ) : Field := fun t x=>signalRapidity c (clampSpeed (velocity c yL) (velocity c yR) (x/t))

theorem fan_edges {c yL yR : ℝ} (b : |c|<1) (ys : yL≤yR) (t x : ℝ) :
    (x/t≤velocity c yL → joinedFan c yL yR t x=yL) ∧
    (velocity c yL≤x/t → x/t≤velocity c yR → joinedFan c yL yR t x=fanRapidity c t x) ∧
    (velocity c yR≤x/t → joinedFan c yL yR t x=yR) := by
  have ord:velocity c yL≤velocity c yR := (velocities_increase b).monotone ys
  unfold joinedFan clampSpeed fanRapidity
  refine ⟨?_,?_,?_⟩
  · intro l; rw [max_eq_left ((min_le_left ..).trans l),inverse_rapidity b]
  · intro l h; rw [min_eq_left h,max_eq_right l]
  · intro h; rw [min_eq_right h,max_eq_right ord,inverse_rapidity b]

theorem fan_spatial_continuity {c yL yR : ℝ} (b : |c|<1) (ys : yL≤yR) (t : ℝ) :
    Continuous (joinedFan c yL yR t) := by
  have ord:velocity c yL≤velocity c yR := (velocities_increase b).monotone ys
  have v:Continuous (fun x:ℝ=>clampSpeed (velocity c yL) (velocity c yR) (x/t)) := by
    unfold clampSpeed; fun_prop
  apply continuous_iff_continuousAt.mpr; intro x
  have q:=causal_velocity b yL; have r:=causal_velocity b yR
  have n:|clampSpeed (velocity c yL) (velocity c yR) (x/t)|<1 := by
    apply abs_lt.mpr; unfold clampSpeed
    exact ⟨(abs_lt.mp q).1.trans_le (le_max_left ..),
      (max_le ord (min_le_right ..)).trans_lt (abs_lt.mp r).2⟩
  have c0:= ContinuousAt.comp (f:=fun ξ:ℝ=>clampSpeed (velocity c yL) (velocity c yR) (ξ/t)) (x:=x)
    (artanh_gradient n).continuousAt v.continuousAt
  exact c0.sub (continuousAt_const (y:=Real.artanh c))

theorem interior_gradient {c t x : ℝ} (tp : 0<t) (b : |x/t|<1) :
    let a:=1/(1-(x/t)^2)/t
    HasGradient (fanRapidity c) t x (-(x/t)*a,a) := by
  have Z:=hasDerivAt_id' t; have X:=hasDerivAt_id' x
  have L:HasDerivAt (fun τ:ℝ=>x/τ) (-x/t^2) t := by
    simpa using (hasDerivAt_const t x).fun_div Z tp.ne'
  have R:HasDerivAt (fun ξ:ℝ=>ξ/t) (1/t) x := X.div_const t
  have A:=(artanh_gradient b).sub_const (Real.artanh c)
  have l:=A.comp t L; have r:=A.comp x R
  dsimp only; refine ⟨l.congr_deriv ?_,r.congr_deriv ?_⟩ <;> field_simp [tp.ne'] <;> ring

theorem interior_fan_Ward {r c t x : ℝ} (rp : 0<r) (cs : c^2=1/2) (Q y₀ : ℝ)
    (tp : 0<t) (b : |x/t|<1) :
    let Y:=fanRapidity c
    let P:=applyField (wavePressure Q r y₀ c) Y
    let N:=applyField (waveDensity Q r y₀ c) Y
    let S:=applyField (waveArea r y₀ c) Y
    divergence (lift2 energyLab P Y) (lift2 momentumLab P Y) t x=0 ∧
    divergence (lift2 momentumLab P Y) (lift2 stressLab P Y) t x=0 ∧
    divergence (lift2 densityLab N Y) (lift2 currentLab N Y) t x=0 ∧
    divergence (lift2 densityLab S Y) (lift2 currentLab S Y) t x=0 := by
  have sc:|c|<1 := by apply abs_lt.mpr; constructor <;> nlinarith [cs]
  have A:=interior_gradient (c:=c) tp b
  have E:=inverse_signal_speed sc b
  let α:=1/(1-(x/t)^2)/t
  have h: -(x/t)*α+velocity c (fanRapidity c t x)*α=0 := by unfold fanRapidity; rw [E]; ring
  obtain ⟨e,m,n⟩:=(simple_wave_ward_iff rp cs Q y₀ A).mpr h
  exact ⟨e,m,n,simple_wave_area cs y₀ A h⟩

theorem pressure_of_fan (Q r y c Y : ℝ) :
    wavePressure Q r y c Y=RN.pressure Q r*Real.exp (3*c*(Y-y)) := by
  unfold wavePressure waveRadius RN.pressure; rw [mul_pow]
  rw [show 3*c*(Y-y)=(3:ℕ)*(c*(Y-y)) by ring,Real.exp_natCast_mul]; ring

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
