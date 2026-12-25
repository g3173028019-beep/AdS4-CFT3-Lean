import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-!
# On-shell radial symplectic concomitant of the coupled compact polar equations

Pair Fourier–Laplace weights z and −z. In areal Regge–Wheeler gauge the
five slots are (H,J,C,V,P=r² S V′), the angular eigenvalue is λ, and
Z=(DS)′/D. The mixed Einstein row solves for C′ when z≠0. Keeping the
diagonal Einstein row visible makes the derivative of the pairing exactly
its antisymmetrization; no scalar or gravitational stability is assumed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux

abbrev Cell := Fin 5→ℂ
def pack (H J C V P : ℂ) : Cell := ![H,J,C,V,P]

def alt (a b c d : ℂ) := a*d-b*c
def symm (a b c d : ℂ) := a*d+b*c

def polarForm (a b c t v : ℂ) (w y : Cell) :=
  a*alt (w 0) (w 2) (y 0) (y 2)+b*alt (w 0) (w 3) (y 0) (y 3)+
  c*symm (w 0) (w 1) (y 0) (y 1)+t*symm (w 1) (w 2) (y 1) (y 2)+v*alt (w 3) (w 4) (y 3) (y 4)

def redPair (r d s Z p γ lam z : ℂ) :=
  polarForm (r^2*Z/2-r*s) (γ*r^2*s*p) (-lam*d*s/(4*z)) (z*r^2) (2*γ)

def coeffJet (r d Z potential γ lam z : ℂ) :=
  polarForm d (γ*r^2*d*potential) (-lam*d*Z/(4*z)) (2*z*r) 0

/-- The mixed Einstein constraint rather than a guessed gravitational
master scalar. It is completely regular in Z. -/
def offSlope (r d s Z p γ lam z : ℂ) (w : Cell) :=
  w 0/(2*r)+lam*d*w 1/(4*z*r^2)+(Z/(2*s)-1/r)*w 2-γ*p*w 3

def hamiltonLoad (r d s p potential γ lam z : ℂ) (w : Cell) :=
  (2*z^2/s+d*(lam+2)/r^2)*w 2-(lam*d/2-s*(1-γ*r^2*p^2))/r^2*w 0-
  z*w 1/r-(2*γ*d*potential-4*γ*s*p/r)*w 3+2*γ*p*w 4/r^2

def diagonal (r d s Z p potential γ lam z : ℂ) (w : Cell) :=
  Z*offSlope r d s Z p γ lam z w-hamiltonLoad r d s p potential γ lam z w

def velocity (r d s Z p potential mass γ lam z : ℂ) (w : Cell) : Cell :=
  let cp:=offSlope r d s Z p γ lam z w
  pack (z*w 1/s+2*cp+4*γ*p*w 3-Z*w 0/s) ((z*(w 0+2*w 2)-Z*w 1)/s) cp (w 4/(r^2*s))
    ((z^2*r^2/s+d*(lam+r^2*mass)+4*γ*r^2*s*p^2)*w 3-r^2*(p*Z-d*potential)*w 0)

theorem offSlope_iff {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0) (d Z p γ lam : ℂ) (w : Cell) (cp : ℂ) :
    lam*d*w 1/(2*r^2)+z*(w 0/r-2*cp+(Z/s-2/r)*w 2-2*γ*p*w 3)=0 ↔ cp=offSlope r d s Z p γ lam z w := by
  unfold offSlope;constructor <;> intro h
  · field_simp [rn,sn,zn] at h ⊢
    linear_combination (norm:=ring) -2*h
  · rw [h];field_simp [rn,sn,zn] <;> ring

set_option maxHeartbeats 1900000 in
theorem canonical_Lagrange_identity {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p potential mass γ lam : ℂ) (w y : Cell) :
    coeffJet r d Z potential γ lam z w y+
      redPair r d s Z p γ lam z (velocity r d s Z p potential mass γ lam z w) y+
      redPair r d s Z p γ lam z w (velocity r d s Z p potential mass γ lam (-z) y)=
    r^2/2*(diagonal r d s Z p potential γ lam z w*y 0-w 0*diagonal r d s Z p potential γ lam (-z) y) := by
  dsimp [coeffJet,redPair,polarForm,alt,symm,velocity,pack,offSlope,diagonal,hamiltonLoad]
  field_simp [rn,sn,zn] <;> ring

theorem on_shell_cancellation {r s z : ℂ} (rn : r≠0) (sn : s≠0) (zn : z≠0)
    (d Z p potential mass γ lam : ℂ) (w y : Cell)
    (hw : diagonal r d s Z p potential γ lam z w=0) (hy : diagonal r d s Z p potential γ lam (-z) y=0) :
    coeffJet r d Z potential γ lam z w y+
      redPair r d s Z p γ lam z (velocity r d s Z p potential mass γ lam z w) y+
      redPair r d s Z p γ lam z w (velocity r d s Z p potential mass γ lam (-z) y)=0 := by
  rw [canonical_Lagrange_identity rn sn zn,hw,hy];ring

#print axioms canonical_Lagrange_identity
end AdS4CFT3.Scalar.Thermal.Polar.Flux
