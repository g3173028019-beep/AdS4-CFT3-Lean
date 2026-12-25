import AdS4CFT3.MellinKOneFiniteContactFrame
/-!
# Orbifold mixed one-loop counterterms from spin and sphere data

At k=2, ACR 2107.10274v4, (3.30), (4.6), (4.10)–(4.13).
In this section strip the *same* (2/3)^(2/3)/π^(14/3) from contact
coefficients and pole components. Unlike the k=1 effective scalar
projection, the finite nonpolynomial integral is separately known at
k=2; the independent sphere susceptibility may genuinely be used to
determine the four reduced polynomial coefficients. Regular terms
from the unmodified correlator are not absorbed into the counterterms.
-/
namespace AdS4CFT3.MellinOrbifoldMixedContactLocalization
open MellinKOneFiniteContactFrame

def polePlus0 : ℚ := -7798563930112/1216215
def poleGamma2 : ℚ := 12875118112768/1365
def poleGamma4 : ℚ := 1806876913664/63
/-- The *non-polynomial* part of the integrated mixed loop, with
the extra 1/2048 fixed by the independent localization Ward identity. -/
def massContinuum : ℚ := -1861955980828672/(2837835*2048)
def orbifoldMass : ℚ := 91/9
def protectedPlus : ℚ := 1507328/9

structure Fits (a : Coeff) : Prop where
  long4 : poleGamma4 + gamma4 a = 2257848479744/63
  long2 : poleGamma2 + gamma2 a = 166203518976/5
  semishort : polePlus0 + plus0 a = -269877248/45
  susceptibility : massContinuum + mass a = orbifoldMass

def resolved : Coeff :=
  ⟨65229926487808/135135,-128720195584/819,775420813312/68445,-655360/3⟩

theorem fits : Fits resolved := by
  constructor <;> decide +kernel

/-- Three non-scalar measurements determine exactly the last three
directions; the fourth susceptibility fixes M⁴. No spin-zero long or
protectedPlus OPE datum has been used as an equation. -/
theorem unique (a : Coeff) (h : Fits a) : a = resolved := by
  rcases h with ⟨a4,a2,ap,am⟩
  rcases a with ⟨b4,b6,b7,b8⟩
  dsimp [poleGamma4,gamma4] at a4
  dsimp [poleGamma2,gamma2] at a2
  dsimp [polePlus0,plus0] at ap
  dsimp [massContinuum,orbifoldMass,mass] at am
  have e8 : b8 = -655360/3 := by linarith
  have e7 : b7 = 775420813312/68445 := by linarith
  have e6 : b6 = -128720195584/819 := by linarith
  have e4 : b4 = 65229926487808/135135 := by linarith
  rw [e4,e6,e7,e8]
  rfl

def polePureScalar (a:Coeff):ℚ := 5112797289066496/45045 + gamma0 a
/-- (3.30) prints just the M⁴ contribution on these two BPS lines.
Table 2 supplies the remaining three previously determined columns.
If omitted, the protected comparison is numerically false. -/
def shortHigh (a:Coeff):ℚ := -59392/693*a.b6-477184/429*a.b7+4022091776/4448925*a.b8
def abbreviated (a:Coeff):ℚ := -59609927581958144/14189175 + halfBPS a
def poleBPlus (a:Coeff):ℚ := abbreviated a + shortHigh a
def poleBTwo (a:Coeff):ℚ := -59609927581958144/2837835+semiBPS a-
  296960/693*a.b6-2385920/429*a.b7+4022091776/889785*a.b8

theorem protected_columns :
    abbreviated resolved≠protectedPlus ∧
    shortHigh resolved=380628818198528/567567 ∧
    abbreviated resolved+shortHigh resolved=protectedPlus:=by decide +kernel
def polePlusTwo (a:Coeff):ℚ := -148820650360832/2786875 + 67108864/557375*a.b8
def poleSemiOne (a:Coeff):ℚ := 3402914332672/218295 + 131072/1155*a.b6 +
  21889024/15015*a.b7 - 3848847491072/1089986625*a.b8
def poleSemiThree (a:Coeff):ℚ := -3672876448219136/2546775 + 268435456/121275*a.b8

/-- Predictions left out of the four-equation solve: both short OPE
coefficients from (2.32), the scalar anomalous term (4.9), and three
more semishort readouts of (4.6). This is not six additional inputs. -/
theorem left_out (a:Coeff) (h:Fits a):
    poleBPlus a=protectedPlus ∧ poleBTwo a=5*protectedPlus ∧
    polePureScalar a=25509449728/15 ∧ polePlusTwo a= -7322684358656/91875 ∧
    poleSemiOne a= -167914766336/315 ∧ poleSemiThree a= -1634776490442752/848925:=by
  rw [unique a h]
  decide +kernel

/-- The paper's protectedPlus-data route and its independent integrated
mass route fix exactly the same B⁴ once the spin directions are fixed. -/
theorem interchange (a:Coeff)
    (h4:poleGamma4+gamma4 a=2257848479744/63)
    (h2:poleGamma2+gamma2 a=166203518976/5)
    (hp:polePlus0+plus0 a= -269877248/45):
    massContinuum+mass a=orbifoldMass ↔ poleBPlus a=protectedPlus := by
  constructor
  · intro h
    exact (left_out a ⟨h4,h2,hp,h⟩).1
  · intro h
    rcases a with ⟨b4,b6,b7,b8⟩
    dsimp [poleGamma4,gamma4] at h4
    dsimp [poleGamma2,gamma2] at h2
    dsimp [polePlus0,plus0] at hp
    dsimp [poleBPlus,abbreviated,shortHigh,protectedPlus,halfBPS] at h
    dsimp [massContinuum,mass,orbifoldMass]
    linarith

/-- Omitting the separately evaluated non-polynomial integral would
give a false contact determination even though a 4×4 solve still
exists. -/
theorem nonlocal_indispensable :
    mass resolved ≠ orbifoldMass ∧ massContinuum ≠ 0 ∧
    mass resolved - orbifoldMass = -massContinuum := by decide +kernel

#print axioms unique
#print axioms left_out
end AdS4CFT3.MellinOrbifoldMixedContactLocalization
