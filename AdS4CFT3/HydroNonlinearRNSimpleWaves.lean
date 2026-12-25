import AdS4CFT3.HydroNonlinearRNCharacteristics

/-!
# Finite-amplitude RN simple waves and the actual lab Ward identities

Take a genuinely charged homogeneous brane, hold its dimensionless
charge tag fixed, and vary the horizon radius exponentially with the
fluid rapidity. One invariant is then constant. The *actual* three
boundary current divergences (rather than a linearized sound equation)
vanish exactly when a scalar nonlinear characteristic equation holds.
Both sound orientations are covered by c²=1/2.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open Real Filter Set
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal

def waveRadius (r y₀ c y : ℝ) := r*Real.exp (c*(y-y₀))
def wavePressure (Q r y₀ c y : ℝ) := RN.pressure Q (waveRadius r y₀ c y)
def waveDensity (Q r y₀ c y : ℝ) := RN.numberDensity Q (waveRadius r y₀ c y)
def waveArea (r y₀ c y : ℝ) := RN.entropyDensity (waveRadius r y₀ c y)

theorem wave_state (Q r y₀ c : ℝ) :
    waveRadius r y₀ c y₀=r ∧ wavePressure Q r y₀ c y₀=RN.pressure Q r ∧
    waveDensity Q r y₀ c y₀=RN.numberDensity Q r := by
  simp [waveRadius,wavePressure,waveDensity]

theorem wave_radius_deriv (r y₀ c y : ℝ) : HasDerivAt (waveRadius r y₀ c) (c*waveRadius r y₀ c y) y := by
  apply (((((hasDerivAt_id' y).sub_const y₀).const_mul c).exp).const_mul r).congr_deriv
  simp [waveRadius]; ring

theorem wave_eos_derivatives (Q r y₀ c y : ℝ) :
    HasDerivAt (wavePressure Q r y₀ c) (3*c*wavePressure Q r y₀ c y) y ∧
    HasDerivAt (waveDensity Q r y₀ c) (2*c*waveDensity Q r y₀ c y) y ∧
    HasDerivAt (waveArea r y₀ c) (2*c*waveArea r y₀ c y) y := by
  obtain ⟨p,n,s⟩:=horizon_gradients (hasDerivAt_const y Q) (wave_radius_deriv r y₀ c y)
  refine ⟨p.congr_deriv ?_,n.congr_deriv ?_,s.congr_deriv ?_⟩ <;>
    simp [wavePressure,waveDensity,waveArea,RN.pressure,RN.numberDensity,RN.entropyDensity] <;> ring

def scaleJet (k : ℝ) (v : Covector) : Covector := (k*v.1,k*v.2)

theorem scale_transport (y k : ℝ) (v : Covector) :
    along y (scaleJet k v)=k*along y v ∧ across y (scaleJet k v)=k*across y v := by
  unfold along across scaleJet; dsimp; constructor <;> ring

theorem wave_projection {c : ℝ} (cs : c^2=1/2) (p n y : ℝ) (v : Covector) :
    2*along y (scaleJet (3*c*p) v)+3*p*across y v=6*c*p*characteristic c y v ∧
    across y (scaleJet (3*c*p) v)+3*p*along y v=3*p*characteristic c y v ∧
    along y (scaleJet (2*c*n) v)+n*across y v=2*c*n*characteristic c y v := by
  rw [(scale_transport ..).1,(scale_transport ..).2,(scale_transport ..).1]
  unfold characteristic; refine ⟨?_,by ring,?_⟩
  · linear_combination (norm:=ring) (-6*p*across y v)*cs
  · linear_combination (norm:=ring) (-2*n*across y v)*cs

def applyField (f : ℝ → ℝ) (Y : Field) : Field := fun t x=>f (Y t x)

theorem composed_gradient {Y : Field} {t x : ℝ} {v : Covector} {f : ℝ → ℝ} {k : ℝ}
    (A : HasDerivAt f k (Y t x)) (B : HasGradient Y t x v) :
    HasGradient (applyField f Y) t x (scaleJet k v) := ⟨A.comp t B.1,A.comp x B.2⟩

/-- Conservation of the actual equilibrium-energy, momentum and charge
fluxes at every regular point. The horizon is not perturbatively close
to the reference radius; the rapidity amplitude is unrestricted. -/
theorem simple_wave_ward_iff {r c t x : ℝ} (rp : 0<r) (cs : c^2=1/2) (Q y₀ : ℝ)
    {Y : Field} {v : Covector} (g : HasGradient Y t x v) :
    let P:=applyField (wavePressure Q r y₀ c) Y
    let N:=applyField (waveDensity Q r y₀ c) Y
    (divergence (lift2 energyLab P Y) (lift2 momentumLab P Y) t x=0 ∧
     divergence (lift2 momentumLab P Y) (lift2 stressLab P Y) t x=0 ∧
     divergence (lift2 densityLab N Y) (lift2 currentLab N Y) t x=0) ↔
      v.1+velocity c (Y t x)*v.2=0 := by
  dsimp only
  obtain ⟨p,n,_⟩:=wave_eos_derivatives Q r y₀ c (Y t x)
  have A:=composed_gradient p g; have B:=composed_gradient n g
  have pp:0<wavePressure Q r y₀ c (Y t x) := by unfold wavePressure RN.pressure waveRadius; positivity
  have bound:|c|<1 := by apply abs_lt.mpr; constructor <;> nlinarith [cs]
  rw [covariant_ward_iff A B g,←lab_transport bound]
  dsimp only [applyField]
  obtain ⟨e,m,d⟩:=wave_projection cs (wavePressure Q r y₀ c (Y t x)) (waveDensity Q r y₀ c (Y t x)) (Y t x) v
  rw [e,m,d]; constructor
  · exact fun h=>(mul_eq_zero.mp h.2.1).resolve_left (by positivity)
  · intro h; simp [h]

theorem simple_wave_area {r c t x : ℝ} (cs : c^2=1/2) (y₀ : ℝ) {Y : Field} {v : Covector}
    (g : HasGradient Y t x v) (h : v.1+velocity c (Y t x)*v.2=0) :
    let S:=applyField (waveArea r y₀ c) Y
    divergence (lift2 densityLab S Y) (lift2 currentLab S Y) t x=0 := by
  dsimp only
  have a:=(wave_eos_derivatives 0 r y₀ c (Y t x)).2.2
  have A:=composed_gradient a g
  have T:=(ward_derivatives A A g).2.2
  change _=along _ _+_*across _ _ at T
  rw [T]; dsimp only [applyField]
  rw [(wave_projection cs 0 (waveArea r y₀ c (Y t x)) (Y t x) v).2.2]
  have bound:|c|<1 := by apply abs_lt.mpr; constructor <;> nlinarith [cs]
  rw [(lab_transport bound _ _).mpr h,mul_zero]

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Ideal
