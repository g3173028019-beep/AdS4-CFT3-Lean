import AdS4CFT3.HydroNonlinearRNFanAntiderivative
import AdS4CFT3.HydroNonlinearRNRiemannPhaseDiagram

/-!
# Conserved channels and a one-sided finite-volume budget

Outside a centered fan the homogeneous cells have constant densities.
Across a shock they jump at a single ray. The left half of a
Riemann solution is truncated at the left light cone and the material
contact. The integral computed from the actual piecewise solution
has an exact endpoint expression; entropy is the sole channel with
an interior positive jump source.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 610000
open Real Set Filter MeasureTheory
open scoped Interval Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

inductive Channel where
  | energy | momentum | carrier | entropy
  deriving DecidableEq
namespace Channel

def dens : Channel → ℝ → ℝ → ℝ → ℝ
  | .energy => fun Q r y=>energyLab (RN.pressure Q r) y
  | .momentum => fun Q r y=>momentumLab (RN.pressure Q r) y
  | .carrier => fun Q r y=>densityLab (RN.numberDensity Q r) y
  | .entropy => fun _ r y=>densityLab (RN.entropyDensity r) y

def flux : Channel → ℝ → ℝ → ℝ → ℝ
  | .energy => fun Q r y=>momentumLab (RN.pressure Q r) y
  | .momentum => fun Q r y=>stressLab (RN.pressure Q r) y
  | .carrier => fun Q r y=>currentLab (RN.numberDensity Q r) y
  | .entropy => fun _ r y=>currentLab (RN.entropyDensity r) y

def normal (k : Channel) (s Q r y : ℝ) := k.flux Q r y-s*k.dens Q r y
def rayD (k : Channel) (Q r v c ξ : ℝ) :=
  k.dens Q (waveRadius r v c (signalRapidity c ξ)) (signalRapidity c ξ)
def rayF (k : Channel) (Q r v c ξ : ℝ) :=
  k.flux Q (waveRadius r v c (signalRapidity c ξ)) (signalRapidity c ξ)

theorem resolved_ray {r c a b : ℝ} (rp : 0<r) (cs : c^2=1/2) (Q y : ℝ)
    (ab : a≤b) (lo : -1<a) (hi : b<1) (k : Channel) :
    (∫ξ in a..b,rayD k Q r y c ξ)=normalPrimitive (rayD k Q r y c) (rayF k Q r y c) a-
      normalPrimitive (rayD k Q r y c) (rayF k Q r y c) b := by
  obtain ⟨e,p,n,s⟩:=fan_integrated_balance rp cs Q y ab lo hi
  cases k with
  | energy => exact e
  | momentum => exact p
  | carrier => exact n
  | entropy => exact s

theorem integrated_fan {r c v w : ℝ} (rp : 0<r) (cs : c^2=1/2) (Q : ℝ) (ord : v≤w) (k : Channel) :
    let a:=velocity c v; let b:=velocity c w
    (∫ξ in a..b,rayD k Q r v c ξ)=k.normal a Q r v-k.normal b Q (waveRadius r v c w) w := by
  dsimp only
  have bound:|c|<1 := by apply abs_lt.mpr; constructor <;> nlinarith [cs]
  rw [resolved_ray rp cs Q v ((velocities_increase bound).monotone ord)
    (abs_lt.mp (causal_velocity bound v)).1 (abs_lt.mp (causal_velocity bound w)).2 k]
  unfold normalPrimitive rayD rayF normal
  rw [inverse_rapidity bound v,inverse_rapidity bound w,(wave_state Q r v c).1]

/-- In laboratory coordinates even a strongly compressed wave is
slower than the rightward material tag in this oriented half. -/
def leftFrontSpeed (z w : ℝ) := Real.tanh (w-rapidity (rightStrain z))
def leftAtom (Q r v P R w : ℝ) :=
  let z:=RN.pressure P R/RN.pressure Q r
  let s:=leftFrontSpeed z w
  Channel.entropy.normal s P R w-Channel.entropy.normal s Q r v

def possibleAtom (Q r v P R w : ℝ) :=
  if RN.pressure Q r<RN.pressure P R then leftAtom Q r v P R w else 0

def leftMass (k : Channel) (Q r v P R w : ℝ) :=
  let p:=RN.pressure Q r; let p':=RN.pressure P R; let ξ:=Real.tanh w
  if p<p' then
    let s:=leftFrontSpeed (p'/p) w
    (s+1)*k.dens Q r v+(ξ-s)*k.dens P R w
  else
    let a:=velocity (-restSound) v; let b:=velocity (-restSound) w
    (a+1)*k.dens Q r v+(∫x in a..b,k.rayD Q r v (-restSound) x)+(ξ-b)*k.dens P R w

theorem front_source {s Q r v P R w : ℝ} (H : ReservoirFront s Q r v P R w) (k : Channel) :
    k.normal s P R w-k.normal s Q r v=
      if k=.entropy then Channel.entropy.normal s P R w-Channel.entropy.normal s Q r v else 0 := by
  cases k with
  | energy => exact sub_eq_zero.mpr H.energy.symm
  | momentum => exact sub_eq_zero.mpr H.momentum.symm
  | carrier => exact sub_eq_zero.mpr H.carrier.symm
  | entropy => rfl

theorem left_budget {Q r v P R w : ℝ} (rp : 0<r) (H : WaveLink Q r v P R w) (k : Channel) :
    k.leftMass Q r v P R w=k.normal (-1) Q r v-k.normal (Real.tanh w) P R w+
      (if k=.entropy then possibleAtom Q r v P R w else 0) := by
  have pos:0<RN.pressure Q r := by unfold RN.pressure; positivity
  cases H with
  | shock z zp J ratio F =>
    have growth:RN.pressure Q r<RN.pressure P R := J.pressure_ratio ▸ lt_mul_of_one_lt_left pos zp
    have d:RN.pressure P R/RN.pressure Q r=z := by rw [J.pressure_ratio,mul_div_cancel_right₀ _ pos.ne']
    unfold leftMass possibleAtom leftAtom
    simp only [dif_pos growth,if_pos growth,d]
    have n:=front_source F k
    change k.normal (leftFrontSpeed z w) P R w-k.normal (leftFrontSpeed z w) Q r v=
      (if k=.entropy then Channel.entropy.normal (leftFrontSpeed z w) P R w-Channel.entropy.normal (leftFrontSpeed z w) Q r v else 0) at n
    rw [←n]; unfold normal; ring
  | smooth tag ord lift =>
    have p:=wave_implies_law rp (.smooth tag ord lift)
    have down:¬ RN.pressure Q r<RN.pressure P R := by
      intro g; have e:=wave_curve_strict (Real.log_pos ((one_lt_div pos).mpr g))
      rw [wave_curve_zero,←p] at e; linarith only [e,ord]
    unfold leftMass possibleAtom
    simp only [if_neg down,ite_self,add_zero]
    rw [tag,lift,integrated_fan rp (c:=-restSound) (by rw [neg_sq,rest_sound.2.1]) Q ord k]
    unfold normal; ring

theorem source_nonnegative {Q r v P R w : ℝ} (rp : 0<r) (H : WaveLink Q r v P R w) :
    0≤possibleAtom Q r v P R w ∧ (0<possibleAtom Q r v P R w ↔ RN.pressure Q r<RN.pressure P R) := by
  have p:0<RN.pressure Q r := by unfold RN.pressure; positivity
  by_cases g:RN.pressure Q r<RN.pressure P R
  · have F:0<leftAtom Q r v P R w := by
      cases H with
      | shock z zp J h F =>
        have d:RN.pressure P R/RN.pressure Q r=z := by rw [J.pressure_ratio,mul_div_cancel_right₀ _ p.ne']
        unfold leftAtom; rw [d]; exact sub_pos.mpr F.entropy
      | smooth tag ord lift =>
        have law:=wave_implies_law rp (.smooth tag ord lift)
        have e:=wave_curve_strict (Real.log_pos ((one_lt_div p).mpr g)); rw [wave_curve_zero,←law] at e
        linarith
    simp [possibleAtom,g,F,F.le]
  · simp [possibleAtom,g]

end Channel
end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
