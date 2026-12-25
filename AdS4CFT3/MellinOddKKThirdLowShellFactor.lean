import AdS4CFT3.MellinOddKKThirdLowShellGroup0
import AdS4CFT3.MellinOddKKThirdLowShellGroup1
import AdS4CFT3.MellinOddKKThirdLowShellGroup2
import AdS4CFT3.MellinOddKKThirdLowShellGroup3
import AdS4CFT3.MellinOddKKThirdLowShellGroup4
import AdS4CFT3.MellinOddKKThirdLowShellPolynomial
/-!
# Complete factor of the original third-lowest shell

The entire dependence on the still-live radial depth D occurs
in the product of two simple adjacent depth factors and the
ratio of two adjacent complementary ladder endpoints. All
other factors depend solely on the physical invariants c=z+D
and l=M−2D, even as the retained shell index varies.
-/
namespace AdS4CFT3.MellinOddKKThirdLowShellFactor
open Finset
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKClosedCollinearInverse (scalar)
open MellinOddKKLowestPlusFourRelativeShell (shellRatio)
open MellinOddKKThirdLowShellGroups (group)
open MellinOddKKThirdLowShellPolynomial (common depDen spinDen factor)
open MellinOddKKLowTiltFivePhysicalMark (markRatio)
noncomputable section

def constant (c l:ℚ):ℚ:=
    let a:=c+l
    (c-2)*(c-1)*a*(a+1)*(a+2)*(a+3)*
      (2*c+l-1)*(2*c+l)*(2*c+l+1)*(2*c+l+2)/
      (2*spinDen l*(2*a+3)*(2*a+5)*(4*c+2*l-1)*(4*c+2*l+1))

def radial (c l d:ℚ):ℚ:=
    let a:=c+l
    d*(d-1)/depDen d*((a+d)*(a+d+1)/((2*a+2*d+1)*(2*a+2*d+3)))

theorem scalar_exact {c:ℚ} (hc:0<c) (l:ℕ):
    scalar c l 4=(c+l)*(c+l+1)*(c+l+2)*(c+l+3)/
      (384*(2*(c+l)+1)*(2*(c+l)+3)*(2*(c+l)+5)):=by
  unfold scalar
  norm_num [poch]
  field_simp (disch:=positivity) <;> ring

theorem assembly {c l d:ℚ} (hc:d+1/2<c) (hl:0≤l) (hd:2≤d):
    (c+l)*(c+l+1)*(c+l+2)*(c+l+3)/
      (384*(2*(c+l)+1)*(2*(c+l)+3)*(2*(c+l)+5))*
      (common c l d/(depDen d*spinDen l)*factor c l d)=constant c l*radial c l d:=by
  have C:0<c:=by linarith
  have A:0<c+l:=by linarith
  have W:0<4*c+2*l-1:=by linarith
  unfold common factor constant radial depDen spinDen
  dsimp only
  field_simp (disch:=first|positivity|linarith) <;> ring

theorem exact {z:ℚ} (hz:1/2<z) (M D:ℕ) (H:2*D≤M) (D2:2≤D):
    shellRatio z M D=constant (z+D) ((M-2*D:ℕ):ℚ)*radial (z+D) ((M-2*D:ℕ):ℚ) D:=by
  let c:=z+D
  let l:=((M-2*D:ℕ):ℚ)
  have hc:(D:ℚ)+1/2<c:=by unfold c;linarith
  have hl:0≤l:=by unfold l;positivity
  have hd:(2:ℚ)≤D:=by exact_mod_cast D2
  have C:0<c:=by linarith
  rw [MellinOddKKThirdLowShellGroups.regroup z M D H D2,scalar_exact C]
  change _*∑h∈range 5,markRatio z M D h*group c l D h=constant c l*radial c l D
  have E:∑h∈range 5,markRatio z M D h*group c l D h=
      ∑h∈range 5,markRatio (c-D) (l+2*D) D h*MellinOddKKThirdLowShellGroups.closed c l D h:=by
    have Z:c-(D:ℚ)=z:=by unfold c;ring
    have L:l+2*(D:ℚ)=M:=by unfold l;rw [Nat.cast_sub H];push_cast;ring
    rw [Z,L]
    apply sum_congr rfl
    intro h hh
    have HH:h≤4:=by have:=mem_range.mp hh;omega
    interval_cases h
    · rw [MellinOddKKThirdLowShellGroup0.exact c l D D2 hc hl]
    · rw [MellinOddKKThirdLowShellGroup1.exact c l D D2 hc hl]
    · rw [MellinOddKKThirdLowShellGroup2.exact c l D D2 hc hl]
    · rw [MellinOddKKThirdLowShellGroup3.exact c l D D2 hc hl]
    · rw [MellinOddKKThirdLowShellGroup4.exact c l D D2 hc hl]
  rw [E,MellinOddKKThirdLowShellPolynomial.exact hc hl hd]
  exact assembly hc hl hd

#print axioms exact
end
end AdS4CFT3.MellinOddKKThirdLowShellFactor
