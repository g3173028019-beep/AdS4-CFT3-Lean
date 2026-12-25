import AdS4CFT3.ThermalHairPolarFluxUVScalar
import AdS4CFT3.ThermalHairPolarFluxRegularTip
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# A single real-frequency ingoing mode and its reflected partner

The opposite-frequency field is constructed by conjugating the original
solution. No second scattering problem or independent normalization at
minus frequency is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter Complex
open scoped Topology ComplexConjugate

def reField (f : ℝ→ℝ) (r : ℝ) : ℂ := f r
def cc (x : Cell) : Cell := fun i=>conj (x i)
def conjugateWave (w : ℝ→Cell) (r : ℝ) := cc (w r)
def advCC (a : Advanced) : Advanced := ⟨conj a.size,conj a.matter,conj a.shift,conj a.normal,conj a.lapse,conj a.volumeJet⟩

theorem pure_imaginary_conj {z : ℂ} (iz : z.re=0) : conj z= -z := by
  apply Complex.ext <;> simp [iz]

theorem conjugate_off (r d s Z p γ lam : ℝ) (z : ℂ) (w : Cell) :
    conj (offSlope r d s Z p γ lam z w)=offSlope r d s Z p γ lam (conj z) (cc w) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  have four:conj (4:ℂ)=4:=by simpa using Complex.conj_ofReal (4:ℝ)
  simp [offSlope,cc,two,four]

theorem conjugate_hamilton (r d s Z p b γ lam : ℝ) (z : ℂ) (w : Cell) :
    conj (diagonal r d s Z p b γ lam z w)=diagonal r d s Z p b γ lam (conj z) (cc w) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  have four:conj (4:ℂ)=4:=by simpa using Complex.conj_ofReal (4:ℝ)
  simp [diagonal,conjugate_off,hamiltonLoad,cc,two,four]

theorem conjugate_velocity (r d s Z p b U γ lam : ℝ) (z : ℂ) (w : Cell) :
    cc (velocity r d s Z p b U γ lam z w)=velocity r d s Z p b U γ lam (conj z) (cc w) := by
  have two:conj (2:ℂ)=2:=by simpa using Complex.conj_ofReal (2:ℝ)
  have four:conj (4:ℂ)=4:=by simpa using Complex.conj_ofReal (4:ℝ)
  funext i;fin_cases i <;> simp [cc,velocity,pack,two,four,conjugate_off]

theorem OnShell.reflected {R γ lam : ℝ} {d s Z p b mass : ℝ→ℝ} {z : ℂ} {w : ℝ→Cell}
    (W : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField b) (reField mass) γ lam z w)
    (iz : z.re=0) : OnShell R (reField d) (reField s) (reField Z) (reField p) (reField b) (reField mass) γ lam (-z) (conjugateWave w) := by
  have q:=pure_imaginary_conj iz
  constructor
  · intro r e i
    have a:=congrFun (conjugate_velocity r (d r) (s r) (Z r) (p r) (b r) (mass r) γ lam z (w r)) i
    rw [q] at a;exact (W.wave r e i).star.congr_deriv a
  · intro r e
    have a:=conjugate_hamilton r (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)
    rw [q,show diagonal (r:ℂ) (d r) (s r) (Z r) (p r) (b r) γ lam z (w r)=0 from W.hamiltonian r e,map_zero] at a
    exact a.symm

theorem conjugate_stationary (r s : ℝ) (z h : ℂ) (a : Advanced) :
    cc (stationary r s z h a)=stationary r s (conj z) (conj h) (advCC a) := by
  funext i;fin_cases i <;> simp [cc,stationary,pack,advCC]

theorem conjugate_size (s : ℝ) (z h : ℂ) (a : Advanced) :
    conj (sizeNormal s z h a)=sizeNormal s (conj z) (conj h) (advCC a) := by
  simp [sizeNormal,advCC]

theorem advCC_regular {R : ℝ} {a : ℝ→Advanced} {t : Advanced}
    (A : Tendsto (fun r=>asFields (a r)) (𝓝[>]R) (𝓝 (asFields t))) :
    Tendsto (fun r=>asFields (advCC (a r))) (𝓝[>]R) (𝓝 (asFields (advCC t))) := by
  apply tendsto_pi_nhds.mpr;intro i
  have f:=Complex.continuous_conj.continuousAt.tendsto.comp (tendsto_pi_nhds.mp A i)
  fin_cases i <;> exact f

theorem Ingoing.reflected {R γ lam : ℝ} {d s Z p : ℝ→ℝ} {z : ℂ} {w : ℝ→Cell} {phase : ℝ→ℂ}
    {a : ℝ→Advanced} {t : Advanced}
    (I : Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam z w phase a t)
    (iz : z.re=0) : Ingoing R (reField d) (reField s) (reField Z) (reField p) γ lam (-z) (conjugateWave w)
      (fun r=>conj (phase r)) (fun r=>advCC (a r)) (advCC t) := by
  have q:=pure_imaginary_conj iz
  refine ⟨advCC_regular I.regular,?_,?_,?_⟩
  · filter_upwards [I.nonzero] with r e;simpa only [map_ne_zero] using e
  · filter_upwards [I.state] with r e;dsimp only [conjugateWave]
    rw [e];simpa only [reField,q] using conjugate_stationary r (s r) z (phase r) (a r)
  · filter_upwards [I.slope] with r e
    have f:=congrArg (fun x : ℂ=>conj x) e
    simpa only [reField,conjugate_off,conjugate_size,q,conjugateWave] using f

#print axioms OnShell.reflected
#print axioms Ingoing.reflected
end AdS4CFT3.Scalar.Thermal.Polar.Flux
