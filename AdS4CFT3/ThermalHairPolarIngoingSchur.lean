import AdS4CFT3.ThermalHairPolarAdjointCurrent
import AdS4CFT3.ThermalHairPolarAdvancedConstraints

/-!
# A horizon-regular four-variable chart for the even physical equations

Let c,v be the two regular ingoing wave amplitudes, b=c′ and u=v′,
Y the regular shift difference, X the leading advanced metric component.
Combining the *two* Einstein constraints cancels precisely the apparent
1/S terms. A finite two-by-two system determines X and b from c,v,Y,u.
Its determinant is nonzero at a nonextremal horizon for every λ>0 and
Re z≥0; no uniform statement outside this neighborhood is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Hamilton

def xCoef (r d lam z : ℂ) := lam*d/(2*r^2)+z/r
def bCoef (r p γ : ℂ) := (1-γ*r^2*p^2)/r^2

def xDrive (r d s Z p γ lam z c v Y : ℂ) :=
  z*(2*z-Z+2*s/r)*c+2*γ*z*s*p*v-lam*d*s^2*Y/(2*r^2)
def bDrive (r d s p V γ lam z c v Y u : ℂ) :=
  (d*(lam+2)/r^2-2*z/r)*c+s*(lam*d/(2*r^2)-z/r)*Y-
    (2*γ*d*V-4*γ*s*p/r)*v+2*γ*s*p*u

def shift (r d s Z p γ lam z c v Y X b : ℂ) :=
  xCoef r d lam z*X-2*z*s*b-xDrive r d s Z p γ lam z c v Y

def algebraicAngular (r d s Z p V γ lam z c v Y u X b : ℂ) :=
  (Z+2*z)*b-bCoef r p γ*X-bDrive r d s p V γ lam z c v Y u

def staticState (r s z c v Y u X : ℂ) : Vec :=
  ![X/s,X/s+s*Y,c,v,r^2*(s*u+z*v)]

theorem actual_shift {d r : ℝ} (dn : d≠0) (rn : r≠0) (s sp p γ lam : ℝ)
    (z c v Y X b : ℂ) :
    regularShiftRow d s (d*γ*r*p^2) sp r lam γ p z X Y c b v=
      shift r d s (sp+γ*r*p^2*s:ℝ) p γ lam z c v Y X b := by
  unfold regularShiftRow shift xCoef xDrive
  push_cast;field_simp [Complex.ofReal_ne_zero.mpr dn,Complex.ofReal_ne_zero.mpr rn];ring

theorem combine_constraints {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0) (d p V γ lam z c v Y u X b : ℂ) :
    s*Z*(b+z*c/s-transverseSlope r d s Z p V γ lam z (staticState r s z c v Y u X))-
      shift r d s Z p γ lam z c v Y X b=s*algebraicAngular r d s Z p V γ lam z c v Y u X b := by
  dsimp [transverseSlope,staticState,shift,algebraicAngular,xCoef,bCoef,xDrive,bDrive]
  field_simp [rn,sn,en];ring

theorem physical_chart_equations {r s Z : ℂ} (rn : r≠0) (sn : s≠0) (en : Z≠0) (d p V γ lam z c v Y u X b : ℂ) :
    (b+z*c/s=transverseSlope r d s Z p V γ lam z (staticState r s z c v Y u X) ∧
      shift r d s Z p γ lam z c v Y X b=0) ↔
    (shift r d s Z p γ lam z c v Y X b=0 ∧ algebraicAngular r d s Z p V γ lam z c v Y u X b=0) := by
  have E:=combine_constraints rn sn en d p V γ lam z c v Y u X b
  constructor
  · rintro ⟨h,k⟩
    rw [h,sub_self,mul_zero,k,sub_zero] at E
    exact ⟨k,(mul_eq_zero.mp E.symm).resolve_left sn⟩
  · rintro ⟨k,h⟩
    rw [h,mul_zero,k,sub_zero] at E
    exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left (mul_ne_zero sn en)),k⟩

def determinant (r d s Z p γ lam z : ℂ) :=
  xCoef r d lam z*(Z+2*z)-2*z*s*bCoef r p γ

def solvedX (r d s Z p V γ lam z c v Y u : ℂ) :=
  ((Z+2*z)*xDrive r d s Z p γ lam z c v Y+
    2*z*s*bDrive r d s p V γ lam z c v Y u)/determinant r d s Z p γ lam z

def solvedB (r d s Z p V γ lam z c v Y u : ℂ) :=
  (bCoef r p γ*xDrive r d s Z p γ lam z c v Y+
    xCoef r d lam z*bDrive r d s p V γ lam z c v Y u)/determinant r d s Z p γ lam z

theorem chart_iff {r d s Z p γ lam z : ℂ} (nonzero : determinant r d s Z p γ lam z≠0) (V c v Y u X b : ℂ) :
    (shift r d s Z p γ lam z c v Y X b=0 ∧ algebraicAngular r d s Z p V γ lam z c v Y u X b=0) ↔
    X=solvedX r d s Z p V γ lam z c v Y u ∧ b=solvedB r d s Z p V γ lam z c v Y u := by
  unfold shift algebraicAngular solvedX solvedB
  rw [eq_div_iff nonzero,eq_div_iff nonzero]
  constructor
  · rintro ⟨h,j⟩;constructor <;> unfold determinant
    · linear_combination (Z+2*z)*h+2*z*s*j
    · linear_combination bCoef r p γ*h+xCoef r d lam z*j
  · rintro ⟨h,j⟩;constructor
    · apply (mul_eq_zero.mp ?_).resolve_right nonzero
      linear_combination (norm:=unfold determinant <;> ring) xCoef r d lam z*h-2*z*s*j
    · apply (mul_eq_zero.mp ?_).resolve_right nonzero
      linear_combination (norm:=unfold determinant <;> ring) (Z+2*z)*j-bCoef r p γ*h

theorem determinant_tip {R d k lam : ℝ} (rp : 0<R) (dp : 0<d) (kp : 0<k) (lp : 0<lam)
    (p γ : ℝ) {z : ℂ} (hz : 0≤z.re) : determinant R d 0 k p γ lam z≠0 := by
  have a:xCoef R d lam z≠0:=by simpa [xCoef,shiftDen,add_comm] using shift_den_ne rp dp lp hz
  have b:(k:ℂ)+2*z≠0:=by
    intro eq
    have h:=congrArg Complex.re eq
    simp [Complex.add_re,Complex.mul_re] at h;linarith
  simpa [determinant,a,b]

#print axioms physical_chart_equations
#print axioms determinant_tip
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
