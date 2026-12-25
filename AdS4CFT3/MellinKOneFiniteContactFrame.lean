import Mathlib.Tactic
/-!
# Independent finite-contact response: CFT spin and sphere mass derivative

ACR 2107.10274v4 (3.30), (4.10), (4.13). In the common mixed
one-loop units M⁴,M⁶,M⁷,M⁸ are the actual crossing-symmetric SUSY
polynomials. For mass derivatives divide by π⁴: one π² comes from the
Barnes contact integrals, the other from the localized Ward map. The
constants are published inputs, not fitted slopes. In particular,
a scalar-only fit is distinguished from a determination of the whole
nonlocal contribution to the partition function.
-/
namespace AdS4CFT3.MellinKOneFiniteContactFrame

structure Coeff where
  b4:ℚ
  b6:ℚ
  b7:ℚ
  b8:ℚ
  deriving DecidableEq

def plus0 (a:Coeff):ℚ:=16384/1485*a.b6+950272/6435*a.b7-131396796416/467137125*a.b8
def gamma2 (a:Coeff):ℚ:= -1536*a.b6-18432*a.b7+509591552/12675*a.b8
def gamma4 (a:Coeff):ℚ:= -32768*a.b8
def gamma0 (a:Coeff):ℚ:= -192*a.b4+15360/11*a.b6+192000/11*a.b7-18059264/1521*a.b8
def mass (a:Coeff):ℚ:=(8/7*a.b4-448/33*a.b6-529472/3003*a.b7+49716397568/342567225*a.b8)/2048
def halfBPS (a:Coeff):ℚ:=256/35*a.b4
def semiBPS (a:Coeff):ℚ:=256/7*a.b4
def lone (b:ℚ):Coeff:=⟨b,0,0,0⟩

/-- Two spins plus the independent semishort rule out all directions
*except* M⁴. This is for contact deformations, not for arbitrary extra
nonlocal functions. -/
theorem null_high (a:Coeff):plus0 a=0 ∧ gamma2 a=0 ∧ gamma4 a=0 ↔ a=lone a.b4:=by
  cases a with
  | mk x y z w=>
    dsimp [plus0,gamma2,gamma4,lone]
    constructor
    · rintro ⟨p,g,h⟩
      have A:w=0:=by linarith
      subst w
      have B:y=0:=by linarith
      have C:z=0:=by linarith
      simp [B,C]
    · intro H
      have Y:y=0:=congrArg Coeff.b6 H
      have Z:z=0:=congrArg Coeff.b7 H
      have W:w=0:=congrArg Coeff.b8 H
      simp [Y,Z,W]

theorem responses (a:ℚ):gamma0 (lone a)= -192*a ∧ mass (lone a)=a/1792 ∧
    halfBPS (lone a)=256/35*a ∧ semiBPS (lone a)=5*halfBPS (lone a):=by
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [gamma0,mass,halfBPS,semiBPS,lone] <;> ring

theorem invariant (a:Coeff) (p:plus0 a=0) (g2:gamma2 a=0) (g4:gamma4 a=0):
    gamma0 a+344064*mass a=0:=by
  have E:=(null_high a).1 ⟨p,g2,g4⟩
  conv_lhs=>rw [E]
  rw [(responses _).1,(responses _).2.1]
  ring

/-- One effective contact vector has exactly the independently
observed double difference. Neither input number defines its slopes. -/
theorem compatibility:
    plus0 (lone 5600)=0 ∧ gamma2 (lone 5600)=0 ∧ gamma4 (lone 5600)=0 ∧
    gamma0 (lone 5600)= -1075200 ∧ mass (lone 5600)=25/8 ∧
    halfBPS (lone 5600)=40960 ∧ semiBPS (lone 5600)=204800:=by decide +kernel

theorem effective_unique (a:Coeff) (p:plus0 a=0) (g2:gamma2 a=0) (g4:gamma4 a=0):
    gamma0 a= -1075200 ↔ a=lone 5600:=by
  have E:=(null_high a).1 ⟨p,g2,g4⟩
  constructor
  · intro obs
    have V:gamma0 a= -192*a.b4:=by conv_lhs=>rw [E,(responses _).1]
    have B:a.b4=5600:=by linarith
    exact E.trans (congrArg lone B)
  · rintro rfl;exact compatibility.2.2.2.1

/-- If a separate nonlocal finite subtraction remains unknown, these
two observed numbers constrain its *invariant* but do not separately
identify its scalar mass and contact coefficient. -/
theorem with_nonlocal (b x y:ℚ)
    (s:gamma0 (lone b)+x= -1075200) (m:mass (lone b)+y=25/8):
    x+344064*y=0 ∧ (b=5600 ↔ x=0 ∧ y=0):=by
  rw [(responses _).1] at s
  rw [(responses _).2.1] at m
  constructor
  · linarith
  constructor
  · intro E;constructor <;> linarith
  · rintro ⟨h,_⟩;linarith
#print axioms with_nonlocal
end AdS4CFT3.MellinKOneFiniteContactFrame
