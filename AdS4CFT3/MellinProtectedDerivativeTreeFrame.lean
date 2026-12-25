import AdS4CFT3.MellinKOneFiniteContactFrame
/-!
# Protected derivative tree amplitudes fixed by independent observables

At order cT^(-19/9), the protected stress-tensor OPE normalization
forbids an exchange renormalization and only two allowed local
directions remain. Two independently vanishing localization
coefficients determine both directions; the eleven-dimensional
absence of D⁴R⁴ is an output here, not an assumed input.

At order cT^(-7/3), a third, degree-seven direction is allowed.
The 11d flat ratio fixes its principal symbol; the protected OPE
and the mixed sphere derivative then determine the curvature-sensitive
M⁴,M⁶ directions left invisible in flat space.
-/
namespace AdS4CFT3.MellinProtectedDerivativeTreeFrame
open MellinKOneFiniteContactFrame (Coeff mass gamma0 gamma2 gamma4 plus0)

def short (a:Coeff):ℚ:=
  256/35*a.b4-59392/693*a.b6-477184/429*a.b7+4022091776/4448925*a.b8

/-- 2107.10274v4 Table 2 and the six-Gamma sphere response give an
invertible physical pair of rows on the two subleading directions. -/
theorem rank_two:
    (256/35:ℚ)*(-448/33/2048)-(-59392/693)*(8/7/2048)= -16/24255 ∧
    (-16/24255:ℚ)≠0:=by decide +kernel

/-- A fixed Airy three-step series has no cT^(-19/9) homogeneous
coefficient: 19/9 is not any integer multiple of 1/3. The physics
input is the localized series with this grading, not the absence
of a generic EFT polynomial. -/
theorem excluded_order (n:ℕ): (n:ℚ)/3≠19/9:=by
  intro H
  have E:3*(n:ℚ)=19:=by linarith
  have N:3*n=19:=by exact_mod_cast E
  omega

theorem no_degree_six (a:Coeff) (h7:a.b7=0) (h8:a.b8=0)
    (localized₁:short a=0) (localized₂:mass a=0):
    a=⟨0,0,0,0⟩:=by
  rcases a with ⟨a,b,c,d⟩
  dsimp at h7 h8
  subst c;subst d
  dsimp [short] at localized₁
  dsimp [mass] at localized₂
  have A:a=0:=by linarith
  have B:b=0:=by linarith
  rw [A,B]

/-- The original single-mass and two-mass rows of 1808.10554v2
(4.21) use the original paper's polynomial and mass conventions.
No identification of the coefficients of a nonzero deformation
between conventions is needed to independently prove their absence. -/
theorem original_two_masses (b4 b6:ℚ)
    (same:3/560*b4-27/616*b6=0)
    (mixed:1/1120*b4-13/1848*b6=0):b4=0 ∧ b6=0:=by
  constructor <;> linarith

/-- Net dictionary coefficient comparing a=7 to a=4 in (2.27):
2³Γ(15/2)/Γ(9/2)=1287. The 11d amplitude ratio between the protected
tree terms is stu/1280. Stripping the two Planck/KK conversion units
leaves a factor 2⁷/9. Use the absolute R⁴ charge-two anchor 1120. -/
def flatReduced (b4R:ℚ):ℚ:=b4R*(2^3*((9/2)*(11/2)*(13/2)))/1280*2^7/9

theorem flat_value : flatReduced 1120=16016 :=by decide +kernel

structure Dsix (a:Coeff):Prop where
  degree : a.b8=0
  leading : a.b7=flatReduced 1120
  localized_short : short a= -131072/9
  mixed_derivative : mass a= -8/9

def solution : Coeff := ⟨-1352960/9,-220528,16016,0⟩
theorem solved : Dsix solution:=by constructor <;> decide +kernel

theorem unique (a:Coeff) (h:Dsix a):a=solution:=by
  rcases h with ⟨degree,flat,protectedOPE,sphere⟩
  rcases a with ⟨b4,b6,b7,b8⟩
  dsimp at degree flat
  rw [flat_value] at flat
  subst b8;subst b7
  dsimp [mass] at sphere
  dsimp [short] at protectedOPE
  have a:b4= -1352960/9:=by linarith
  have b:b6= -220528:=by linarith
  rw [a,b]
  rfl

/-- Additional finite-radius CFT data after solving the action;
the scalar term is not used as a localization equation. -/
theorem predicted_spins (a:Coeff) (h:Dsix a):
    gamma0 a=1433600/3 ∧ gamma2 a=43524096 ∧ gamma4 a=0:=by
  rw [unique a h]
  decide +kernel

#print axioms no_degree_six
#print axioms original_two_masses
#print axioms unique
end AdS4CFT3.MellinProtectedDerivativeTreeFrame
