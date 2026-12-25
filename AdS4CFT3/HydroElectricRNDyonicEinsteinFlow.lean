import AdS4CFT3.HydroElectricRNDyonicDCMatter
import AdS4CFT3.HydroElectricRNDyonicRadialBudget
/-!
# Equivalence of the driven vector Einstein equations and radial flux evolution

At every exterior point the two mixed Ricci variations are subtracted
from the actual Maxwell contractions at the same point. The homogeneous
cosmological and trace terms vanish in these mixed spatial slots. Keeping
both components, rather than just a longitudinal drive, exhibits the entire
magnetic constraint and its independent Killing-momentum equation.
-/
noncomputable section
set_option maxHeartbeats 390000
open Real
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCEinstein
open DCGeometry DCMatter Flow Stationary Ricci AdS4CFT3.Graviton AdS4CFT3.Renyi.Shape.Tensor

def momentum (h n b r:ℝ) (H H₂ J E Z:ℂ):ℂ:=
  (r:ℂ)^2*((black h n b r:ℂ)*H₂-(U2 h n b r:ℂ)*H)-
  ((n:ℂ)*J+(b:ℂ)*rot (E-(potential h n r:ℂ)*Z))
def constraint (h n b r:ℝ) (J E Z:ℂ):ℂ:=
  (n:ℂ)*E+(stokes h n b r:ℂ)*Z+(b:ℂ)*rot J

/-- The source and geometry are raised with the *same* flattened metric.
The component rescalings are positive for r>h, so they do not lose an
equation. The bookkeeping amplitude is differentiated only at zero. -/
def residual (h n b r:ℝ) (H H₁ H₂ L X E Z:ℂ) (a i:I) (e:ℝ):ℝ:=
  let U:=black h n b r;let P:=U1 h n b r
  let g:=Base.metric r U P (U2 h n b r)
  let q:=jet r U P H H₁ H₂ Z
  let T:=temporalFlat r b (potential h n r) H E Z;let R:=radialFlat r b L X
  (if a=1 then 2*U*r^2 else 2*r^2)*(inv g a*Off.ricci g q e a i)-
  (if a=1 then 2*U*r^2 else 2*r^2)*mixed r U n b e R T a i

theorem xy_linear (a:ℝ) (v w:ℂ) (i:I) (hi:i=2 ∨ i=3):
    xy (v+w) i=xy v i+xy w i ∧ xy (v-w) i=xy v i-xy w i ∧
    xy ((a:ℂ)*v) i=a*xy v i ∧ xy (-v) i= -xy v i:=by
  rcases hi with rfl|rfl <;>simp [xy,Complex.mul_re,Complex.mul_im]

theorem mixed_equations {h n b r:ℝ} (rp:0<r) (up:0<black h n b r)
    (H H₁ H₂ L X E Z:ℂ) (i:I) (hi:i=2 ∨ i=3):
    let J:=flux r (black h n b r) n b H L X
    HasDerivAt (residual h n b r H H₁ H₂ L X E Z 1 i) (xy (momentum h n b r H H₂ J E Z) i) 0 ∧
    HasDerivAt (residual h n b r H H₁ H₂ L X E Z 0 i) (xy (constraint h n b r J E Z) i) 0:=by
  let U:=black h n b r;let J:=flux r U n b H L X
  obtain ⟨t,s⟩:=finite_coordinate_response rp up (U1 h n b r) (U2 h n b r) H H₁ H₂ Z i hi
  obtain ⟨m,k⟩:=physical_flux_source rp up n b (potential h n r) H L X E Z i hi
  have cc:=metric_cancellation rp h n b
  have et:=((t.const_mul (2*U*r^2)).fun_sub m)
  have er:=((s.const_mul (2*r^2)).fun_sub k)
  dsimp only
  constructor
  · apply et.congr_deriv
    change 2*U*r^2*((xy H₂ i-2*xy H i/r^2)/2)-
      xy ((n:ℂ)*J+(b:ℂ)*rot (E-(potential h n r:ℂ)*Z)+((n^2+b^2)/r^2:ℝ)*H) i=_
    rw [(xy_linear 0 _ _ i hi).1,(xy_linear _ _ 0 i hi).2.2.1]
    unfold momentum
    rw [(xy_linear 0 _ _ i hi).2.1,←Complex.ofReal_pow,(xy_linear _ _ 0 i hi).2.2.1,
      (xy_linear 0 _ _ i hi).2.1,(xy_linear _ _ 0 i hi).2.2.1,(xy_linear _ _ 0 i hi).2.2.1]
    rw [←cc];dsimp only [U];field_simp [rp.ne'] <;>ring
  · apply er.congr_deriv
    change 2*r^2*((U1 h n b r-2*U/r)*xy Z i/2)-
      xy (-((n:ℂ)*(E-(potential h n r:ℂ)*Z)+(b:ℂ)*rot J)) i=_
    unfold constraint stokes
    rcases hi with rfl|rfl <;>
      simp [J,U,xy,rot,Complex.mul_re,Complex.mul_im] <;>simp only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im] <;>field_simp [rp.ne'] <;>ring

def solves (h n b r:ℝ) (H H₁ H₂ L X E Z:ℂ):Prop:=
  ∀i:I,i=2 ∨ i=3 →
    deriv (residual h n b r H H₁ H₂ L X E Z 1 i) 0=0 ∧
    deriv (residual h n b r H H₁ H₂ L X E Z 0 i) 0=0

theorem true_einstein_iff {h n b r:ℝ} (rp:0<r) (up:0<black h n b r)
    (H H₁ H₂ L X E Z:ℂ):
    let J:=flux r (black h n b r) n b H L X
    solves h n b r H H₁ H₂ L X E Z ↔ momentum h n b r H H₂ J E Z=0 ∧ constraint h n b r J E Z=0:=by
  dsimp only
  let J:=flux r (black h n b r) n b H L X
  have lift (v:ℂ) (x:xy v 2=0) (y:xy v 3=0):v=0:=by
    apply Complex.ext
    · simpa [xy] using x
    · simpa [xy] using y
  constructor
  · intro eq
    have x:=eq 2 (Or.inl rfl);have y:=eq 3 (Or.inr rfl)
    have a:=mixed_equations rp up H H₁ H₂ L X E Z 2 (Or.inl rfl)
    have c:=mixed_equations rp up H H₁ H₂ L X E Z 3 (Or.inr rfl)
    exact ⟨lift _ (a.1.deriv.symm.trans x.1) (c.1.deriv.symm.trans y.1),
      lift _ (a.2.deriv.symm.trans x.2) (c.2.deriv.symm.trans y.2)⟩
  · rintro ⟨one,two⟩ i hi
    have z:=mixed_equations rp up H H₁ H₂ L X E Z i hi
    rw [z.1.deriv,z.2.deriv,one,two];rcases hi with rfl|rfl <;>simp [xy]

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.DCEinstein
