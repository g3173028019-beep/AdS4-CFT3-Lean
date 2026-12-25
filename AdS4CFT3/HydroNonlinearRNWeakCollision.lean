import AdS4CFT3.HydroNonlinearRNWeakFan
import AdS4CFT3.HydroNonlinearRNTwoShockCollision

/-!
# Distributional CFT conservation and localized horizon entropy production

The four-state head-on RN collision solves the ideal conservation
laws weakly, including the fronts. In each finite box and against any
smooth spatial weight supported away from its ends, all conserved
currents satisfy the weak-time identity. Entropy production is exactly
two positive point masses transported by the outer shocks; the middle
composition discontinuity contributes no entropy atom. The right
initial trace is the prescribed pair of incoming homogeneous states.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open Real MeasureTheory Filter Set
open scoped Interval Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

structure FourBranes where
  q : ℝ
  r : ℝ
  x : ℝ
  s : ℝ
  u : ℝ
  p : ℝ
  R : ℝ
  y : ℝ
  S : ℝ

namespace FourBranes

def admissible (C : FourBranes) := Collision C.q C.r C.x C.s C.u C.p C.R C.y C.S
def speed (C : FourBranes) := outwardSpeed (collisionContrast C.u)
def values (C : FourBranes) (f : ℝ → ℝ → ℝ → ℝ) : Four :=
  ⟨f C.q C.r C.u,f C.p C.R 0,f C.y C.S 0,f C.x C.s (-C.u)⟩

def E (C : FourBranes) := C.values (fun q r y=>energyLab (RN.pressure q r) y)
def M (C : FourBranes) := C.values (fun q r y=>momentumLab (RN.pressure q r) y)
def Txx (C : FourBranes) := C.values (fun q r y=>stressLab (RN.pressure q r) y)
def N (C : FourBranes) := C.values (fun q r y=>densityLab (RN.numberDensity q r) y)
def J (C : FourBranes) := C.values (fun q r y=>currentLab (RN.numberDensity q r) y)
def area (C : FourBranes) := C.values (fun _ r y=>densityLab (RN.entropyDensity r) y)
def areaFlux (C : FourBranes) := C.values (fun _ r y=>currentLab (RN.entropyDensity r) y)

theorem shock_measure_data {C : FourBranes} (H : C.admissible) :
    currentsMatch C.speed C.E C.M ∧ currentsMatch C.speed C.M C.Txx ∧
    currentsMatch C.speed C.N C.J ∧ 0<productionL C.speed C.area C.areaFlux ∧
    0<productionR C.speed C.area C.areaFlux ∧ C.areaFlux.midLeft=C.areaFlux.midRight := by
  obtain ⟨e,m,n,a⟩:=center_contact H
  have L:=H.left_front
  have R:=H.right_front
  exact ⟨⟨L.energy,e,R.energy⟩,⟨L.momentum,m,R.momentum⟩,⟨L.carrier,n,R.carrier⟩,
    sub_pos.mpr L.entropy,sub_pos.mpr R.entropy,a⟩

/-- U's are actual lab densities; F's are their fluxes. test'=g,
test(±A)=0. A physical four-cell slice has 0<t and speed*t<A. -/
theorem conserved_distribution {C : FourBranes} (H : C.admissible) {A t : ℝ} {f g : ℝ → ℝ}
    (G : ∀x,HasDerivAt f (g x) x) (gc : Continuous g) (L : f (-A)=0) (R : f A=0) :
    deriv (fun τ=>pairing C.E C.speed A τ f) t=pairing C.M C.speed A t g ∧
    deriv (fun τ=>pairing C.M C.speed A τ f) t=pairing C.Txx C.speed A t g ∧
    deriv (fun τ=>pairing C.N C.speed A τ f) t=pairing C.J C.speed A t g := by
  obtain ⟨e,m,n,_⟩:=shock_measure_data H
  exact ⟨weak_conservation e A t G gc L R,weak_conservation m A t G gc L R,weak_conservation n A t G gc L R⟩

theorem entropy_two_atoms {C : FourBranes} (H : C.admissible) {A t : ℝ} {f g : ℝ → ℝ}
    (G : ∀x,HasDerivAt f (g x) x) (gc : Continuous g) (L : f (-A)=0) (R : f A=0) :
    deriv (fun τ=>pairing C.area C.speed A τ f) t-pairing C.areaFlux C.speed A t g=
      productionL C.speed C.area C.areaFlux*f (-C.speed*t)+productionR C.speed C.area C.areaFlux*f (C.speed*t) := by
  have ⟨_,_,_,_,_,m⟩:=shock_measure_data H
  rw [distributional_identity C.area C.areaFlux C.speed A t G gc L R,m,sub_self,zero_mul,add_zero]

theorem entropy_empty_iff {C : FourBranes} (H : C.admissible) {A t : ℝ} {f g : ℝ → ℝ}
    (G : ∀x,HasDerivAt f (g x) x) (gc : Continuous g) (L : f (-A)=0) (R : f A=0)
    (nonneg : ∀x,0≤f x) :
    deriv (fun τ=>pairing C.area C.speed A τ f) t=pairing C.areaFlux C.speed A t g ↔
      f (-C.speed*t)=0 ∧ f (C.speed*t)=0 := by
  obtain ⟨_,_,_,p,q,_⟩:=shock_measure_data H
  rw [←sub_eq_zero,entropy_two_atoms H G gc L R]
  constructor
  · intro e
    have u:=mul_nonneg p.le (nonneg (-C.speed*t))
    have v:=mul_nonneg q.le (nonneg (C.speed*t))
    exact ⟨(mul_eq_zero.mp (by linarith only [e,u,v] : productionL C.speed C.area C.areaFlux*f (-C.speed*t)=0)).resolve_left p.ne',
      (mul_eq_zero.mp (by linarith only [e,u,v] : productionR C.speed C.area C.areaFlux*f (C.speed*t)=0)).resolve_left q.ne'⟩
  · rintro ⟨a,b⟩; rw [a,b,mul_zero,mul_zero,zero_add]

theorem collision_initial_data (C : FourBranes) (A : ℝ) (obs : ℝ → ℝ → ℝ → ℝ) {f : ℝ → ℝ} (fc : Continuous f) :
    Tendsto (fun t=>pairing (C.values obs) C.speed A t f) (𝓝[>] 0)
      (𝓝 (obs C.q C.r C.u*(∫x in -A..0,f x)+obs C.x C.s (-C.u)*(∫x in 0..A,f x))) :=
  right_trace _ _ _ fc

end FourBranes
end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
