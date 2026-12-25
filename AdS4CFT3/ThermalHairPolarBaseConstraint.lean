import AdS4CFT3.ThermalHairPolarArealConstraints
import AdS4CFT3.ThermalHairPolarOrbitGauss

/-!
# The off-diagonal and diagonal trace-free orbit Einstein equations

Two-dimensional Gauss removes the intrinsic curvature *variation* from
these two base projections: only K_o−L survives. Keeping the true radial
Christoffels gives the finite-harmonic shift constraint and a second
Einstein condition involving C″ and u′. Neither follows from the scalar
KG equation alone; imposing just the pair of wave equations would miss
these constraints.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open AxialGeometry

def gPert (d s : ℝ) (H J : ℂ) : I→I→ℂ :=
  ![![(d:ℂ)*(s:ℂ)*H,(d:ℂ)*J],![(d:ℂ)*J,(d:ℂ)/(s:ℂ)*H]]
def radialPert (d s dp sp : ℝ) (H J Hp Jp : ℂ) : I→I→ℂ :=
  ![![densitySlope d s dp sp H Hp,(dp:ℂ)*J+(d:ℂ)*Jp],
    ![(dp:ℂ)*J+(d:ℂ)*Jp,((dp:ℂ)*(s:ℂ)-(d:ℂ)*(sp:ℂ))/(s:ℂ)^2*H+(d:ℂ)/(s:ℂ)*Hp]]
def partialPert (d s dp sp : ℝ) (z H J Hp Jp : ℂ) (a b c : I) :=
  if a=0 then z*gPert d s H J b c else radialPert d s dp sp H J Hp Jp b c

/-- δΓʳ_ab from the actual two-dimensional coordinate metric. -/
def gammaPertR (d s dp sp : ℝ) (z H J Hp Jp : ℂ) (a b : I) :=
  let h:=partialPert d s dp sp z H J Hp Jp
  ((s:ℂ)/(d:ℂ))/2*(h a b 1+h b a 1-h 1 a b)-
    ((s:ℂ)/(d:ℂ))*∑ c:I,gPert d s H J 1 c*(orbitGamma d s dp sp c a b:ℂ)

def sAlpha (d s dp sp : ℝ) := (dp*s+d*sp)/(2*d)
def orbitAlpha (d s dp sp : ℝ) := (dp*s+d*sp)/(2*d*s)
def orbitBeta (d s dp sp : ℝ) := (dp*s-d*sp)/(2*d*s)

theorem radial_christoffels {d s : ℝ} (dn : d≠0) (sn : s≠0) (dp sp : ℝ) (z H J Hp Jp : ℂ) :
    gammaPertR d s dp sp z H J Hp Jp 0 0 =
      z*(s:ℂ)*J-2*(s:ℂ)*(sAlpha d s dp sp:ℂ)*H-(s:ℂ)^2*Hp/2 ∧
    gammaPertR d s dp sp z H J Hp Jp 0 1=z*H/2-(sAlpha d s dp sp:ℂ)*J ∧
    gammaPertR d s dp sp z H J Hp Jp 1 1=Hp/2 := by
  refine ⟨?_,?_,?_⟩ <;>
    simp [gammaPertR,partialPert,radialPert,gPert,orbitGamma,sAlpha,densitySlope,Fin.sum_univ_two] <;>
    push_cast <;> field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn] <;> ring

def orbitCurvatureShift (d s dp sp r : ℝ) := (sp+dp/d*s)/(r*d)

def offDiagonalRicci (d s dp sp r K L lam γ p : ℝ) (z H J Hp Jp C Cp u : ℂ) :=
  (((K:ℂ)-(L:ℂ)+(lam:ℂ)/(2*(r:ℂ)^2))*(d:ℂ))*J-
    2*(z*Cp-(orbitAlpha d s dp sp:ℂ)*z*C)+
    2/(r:ℂ)*(gammaPertR d s dp sp z H J Hp Jp 0 1-z*C)-2*(γ:ℂ)*(p:ℂ)*z*u

def offDiagonalConstraint (d s dp sp r lam γ p : ℝ) (z H J C Cp u : ℂ) :=
  (lam:ℂ)*(d:ℂ)*J/(2*(r:ℂ)^2)+z*(H/(r:ℂ)-2*Cp+
    (2*(orbitAlpha d s dp sp:ℂ)-2/(r:ℂ))*C-2*(γ:ℂ)*(p:ℂ)*u)

theorem actual_off_diagonal {d s r : ℝ} (dn : d≠0) (sn : s≠0) (rn : r≠0)
    (dp sp K L lam γ p : ℝ) (z H J Hp Jp C Cp u : ℂ)
    (back : K-L=orbitCurvatureShift d s dp sp r) :
    offDiagonalRicci d s dp sp r K L lam γ p z H J Hp Jp C Cp u=
    offDiagonalConstraint d s dp sp r lam γ p z H J C Cp u := by
  unfold offDiagonalRicci offDiagonalConstraint
  rw [(radial_christoffels dn sn dp sp z H J Hp Jp).2.1,←Complex.ofReal_sub,back]
  unfold orbitCurvatureShift sAlpha orbitAlpha
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr sn,Complex.ofReal_ne_zero.mpr rn]; ring

/-- This closure never divides by z. For a genuinely nonconstant
positive scalar eigenvalue, the time-radial metric shift is fixed even
at z=0; in the static sector it is zero. -/
theorem shift_fixed {d r lam : ℝ} (dn : d≠0) (rn : r≠0) (ln : lam≠0) (s dp sp γ p : ℝ)
    (z H J C Cp u : ℂ) :
    offDiagonalConstraint d s dp sp r lam γ p z H J C Cp u=0 ↔
    J=2*(r:ℂ)^2*z/((d:ℂ)*(lam:ℂ))*
      (2*Cp+(2/(r:ℂ)-2*(orbitAlpha d s dp sp:ℂ))*C+2*(γ:ℂ)*(p:ℂ)*u-H/(r:ℂ)) := by
  unfold offDiagonalConstraint
  constructor <;> intro E <;>
    field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr rn,Complex.ofReal_ne_zero.mpr ln] at E ⊢ <;>
    linear_combination E

theorem static_shift_zero {d r lam : ℝ} (dn : d≠0) (rn : r≠0) (ln : lam≠0) (s dp sp γ p : ℝ)
    (H J C Cp u : ℂ) (E : offDiagonalConstraint d s dp sp r lam γ p 0 H J C Cp u=0) : J=0 := by
  simpa using (shift_fixed dn rn ln s dp sp γ p 0 H J C Cp u).mp E

#print axioms actual_off_diagonal
#print axioms shift_fixed
end AdS4CFT3.Scalar.Thermal.Polar
