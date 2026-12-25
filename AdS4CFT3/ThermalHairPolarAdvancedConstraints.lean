import AdS4CFT3.ThermalHairPolarAdvancedMetric
import AdS4CFT3.ThermalHairPolarOpticalConjugation
import AdS4CFT3.ThermalHairPolarBaseConstraint

/-!
# Horizon-regular constraint jets without division by the frequency

The two momentum constraints in advanced amplitudes become
 (D X)′=D[2z c+S(zY+2c′+4γφ′v)],
 S Y′+(2S′+S D′/D+2z)Y=−2c′−4γφ′v.
Also multiplying the true tr Einstein equation by S before passing to
the horizon gives the nonsingular shift relation. None requires z≠0.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def advanceXSlope (d dp : ℝ) (X Xp : ℂ) := (dp:ℂ)*X+(d:ℂ)*Xp
def advanceYSlope (d s dp sp : ℝ) (z Y Yp : ℂ) :=
  (s:ℂ)*Yp+(2*(sp:ℂ)+(s:ℂ)*(dp:ℂ)/(d:ℂ)+2*z)*Y

theorem advanced_momentum_algebra {d s : ℝ} (dn : d≠0) (sn : s≠0) (dp sp γ p : ℝ)
    (z X Y Xp Yp c cp v : ℂ) :
    ((dp:ℂ)*(X+(s:ℂ)^2*Y)+(d:ℂ)*(Xp+2*(s:ℂ)*(sp:ℂ)*Y+(s:ℂ)^2*Yp)=
       (d:ℂ)*z*(2*c-(s:ℂ)*Y) ∧
     advanceXSlope d dp X Xp=(d:ℂ)*(z*(s:ℂ)*Y+2*(s:ℂ)*cp+2*z*c+4*(γ:ℂ)*(s:ℂ)*(p:ℂ)*v)) ↔
    (advanceXSlope d dp X Xp=(d:ℂ)*(2*z*c+(s:ℂ)*(z*Y+2*cp+4*(γ:ℂ)*(p:ℂ)*v)) ∧
     advanceYSlope d s dp sp z Y Yp= -2*cp-4*(γ:ℂ)*(p:ℂ)*v) := by
  have d0:=Complex.ofReal_ne_zero.mpr dn; have s0:=Complex.ofReal_ne_zero.mpr sn
  unfold advanceXSlope advanceYSlope
  constructor
  · rintro ⟨a,b⟩; constructor
    · linear_combination b
    · linear_combination (norm:=field_simp [d0,s0] <;> ring) (a-b)/((d:ℂ)*(s:ℂ))
  · rintro ⟨a,b⟩; constructor
    · linear_combination (norm:=field_simp [d0,s0] <;> ring) a+((d:ℂ)*(s:ℂ))*b
    · linear_combination a

theorem optical_momentum_pullback {d s : ℝ} {phase : ℂ} (sn : s≠0) (nz : phase≠0)
    (dp sp γ p : ℝ) (z X Y Xp Yp c cp v : ℂ) :
    (let H:=phase*X/(s:ℂ); let J:=phase*(X/(s:ℂ)+(s:ℂ)*Y)
     phase*(z/(s:ℂ)*(d:ℂ)*(X+(s:ℂ)^2*Y)+(dp:ℂ)*(X+(s:ℂ)^2*Y)+
      (d:ℂ)*(Xp+2*(s:ℂ)*(sp:ℂ)*Y+(s:ℂ)^2*Yp))=(d:ℂ)*z*(H+2*phase*c) ∧
     phase*(z/(s:ℂ)*(d:ℂ)*X+advanceXSlope d dp X Xp)=
       (d:ℂ)*(z*J+2*(s:ℂ)*phase*(cp+z*c/(s:ℂ))+4*(γ:ℂ)*(s:ℂ)*(p:ℂ)*phase*v)) ↔
    ((dp:ℂ)*(X+(s:ℂ)^2*Y)+(d:ℂ)*(Xp+2*(s:ℂ)*(sp:ℂ)*Y+(s:ℂ)^2*Yp)=(d:ℂ)*z*(2*c-(s:ℂ)*Y) ∧
     advanceXSlope d dp X Xp=(d:ℂ)*(z*(s:ℂ)*Y+2*(s:ℂ)*cp+2*z*c+4*(γ:ℂ)*(s:ℂ)*(p:ℂ)*v)) := by
  dsimp only
  have s0:=Complex.ofReal_ne_zero.mpr sn
  constructor
  · rintro ⟨a,b⟩;constructor
    · linear_combination (norm:=field_simp [s0,nz] <;> ring) a/phase
    · linear_combination (norm:=field_simp [s0,nz] <;> ring) b/phase
  · rintro ⟨a,b⟩;constructor
    · linear_combination (norm:=field_simp [s0,nz] <;> ring) phase*a
    · linear_combination (norm:=field_simp [s0,nz] <;> ring) phase*b

def regularShiftRow (d s dp sp r lam γ p : ℝ) (z X Y c cp v : ℂ) :=
  (lam:ℂ)*(d:ℂ)*(X+(s:ℂ)^2*Y)/(2*(r:ℂ)^2)+
  z*(X/(r:ℂ)-2*(s:ℂ)*cp+
    ((sp:ℂ)+(s:ℂ)*(dp:ℂ)/(d:ℂ)-2*(s:ℂ)/(r:ℂ)-2*z)*c-2*(γ:ℂ)*(s:ℂ)*(p:ℂ)*v)

theorem regular_shift_identity {d s : ℝ} (dn : d≠0) (sn : s≠0) (dp sp r lam γ p : ℝ)
    (phase z X Y c cp v : ℂ) :
    (s:ℂ)*offDiagonalConstraint d s dp sp r lam γ p z (phase*X/(s:ℂ))
      (phase*(X/(s:ℂ)+(s:ℂ)*Y)) (phase*c) (phase*(cp+z*c/(s:ℂ))) (phase*v)=
    phase*regularShiftRow d s dp sp r lam γ p z X Y c cp v := by
  unfold offDiagonalConstraint regularShiftRow orbitAlpha
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr sn,Complex.ofReal_ne_zero.mpr dn]
  ring

/-- At the horizon z/R+λD_H/(2R²) cannot vanish anywhere in the
retarded half-plane for λ>0. Hence the leading advanced metric component
is fixed by the angular amplitude, including the exactly static case. -/
def shiftDen (R d lam : ℝ) (z : ℂ) := z/(R:ℂ)+(lam:ℂ)*(d:ℂ)/(2*(R:ℂ)^2)
def incomingX (R d lam k : ℝ) (z c : ℂ) := z*(2*z-(k:ℂ))*c/shiftDen R d lam z

lemma shift_den_ne {R d lam : ℝ} (rp : 0<R) (dp : 0<d) (lp : 0<lam) {z : ℂ} (zp : 0≤z.re) :
    shiftDen R d lam z≠0 := by
  have pos:0<(shiftDen R d lam z).re:=by
    have h:(lam:ℂ)*(d:ℂ)/(2*(R:ℂ)^2)=((lam*d/(2*R^2):ℝ):ℂ):=by push_cast; rfl
    rw [shiftDen,h,Complex.add_re,Complex.ofReal_re,Complex.div_ofReal_re]
    positivity
  exact fun h=>by simpa [h] using pos

theorem horizon_shift {R d lam : ℝ} (rp : 0<R) (dp : 0<d) (lp : 0<lam) {z : ℂ} (zp : 0≤z.re)
    (k dp0 γ p : ℝ) (X Y c cp v : ℂ) :
    regularShiftRow d 0 dp0 k R lam γ p z X Y c cp v=0 ↔ X=incomingX R d lam k z c := by
  have n:=shift_den_ne rp dp lp zp
  have eq:regularShiftRow d 0 dp0 k R lam γ p z X Y c cp v=
      shiftDen R d lam z*X-z*(2*z-(k:ℂ))*c:=by
    simp [regularShiftRow,shiftDen]; ring
  rw [eq,sub_eq_zero,incomingX,eq_div_iff n,mul_comm X]

#print axioms horizon_shift
end AdS4CFT3.Scalar.Thermal.Polar
