import AdS4CFT3.ThermalHairPolarFluxRegularTip

/-!
# Lagrangianity of the two incoming polar solutions at equal frequency

Time reversal flips the stationary shift, and only that slot. Pairing
two incoming solutions at equal z via this involution gives a seemingly
singular lapse–area wedge. The exact mixed constraint divides that
wedge by S without differentiating the finite horizon data. Both
Einstein tip rows then cancel the finite residue, at arbitrary z where
the regular angular divisor is nonzero.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux
open Set Filter
open scoped Topology

def reverseState (w : Cell) : Cell := pack (w 0) (-w 1) (w 2) (w 3) (w 4)
def reverseWave (w : ℝ→Cell) (r : ℝ) := reverseState (w r)

theorem reverse_off (r d s Z p γ lam z : ℂ) (w : Cell) :
    offSlope r d s Z p γ lam (-z) (reverseState w)=offSlope r d s Z p γ lam z w := by
  dsimp [reverseState,pack,offSlope];ring

theorem reverse_diagonal (r d s Z p b γ lam z : ℂ) (w : Cell) :
    diagonal r d s Z p b γ lam (-z) (reverseState w)=diagonal r d s Z p b γ lam z w := by
  unfold diagonal;rw [reverse_off];dsimp [hamiltonLoad,reverseState,pack];ring

theorem reverse_velocity (r d s Z p b mass γ lam z : ℂ) (w : Cell) :
    velocity r d s Z p b mass γ lam (-z) (reverseState w)=reverseState (velocity r d s Z p b mass γ lam z w) := by
  dsimp only [velocity];rw [reverse_off]
  funext i;fin_cases i <;> dsimp [reverseState,pack] <;> ring

theorem OnShell.reversed {R : ℝ} {d s Z p b mass : ℝ→ℂ} {γ lam z : ℂ} {w : ℝ→Cell}
    (M : OnShell R d s Z p b mass γ lam z w) :
    OnShell R d s Z p b mass γ lam (-z) (reverseWave w) := by
  constructor
  · intro r e i;dsimp only [reverseWave];rw [reverse_velocity]
    fin_cases i
    · exact M.wave r e 0
    · exact (M.wave r e 1).neg
    · exact M.wave r e 2
    · exact M.wave r e 3
    · exact M.wave r e 4
  · intro r e;dsimp only [reverseWave];rw [reverse_diagonal];exact M.hamiltonian r e

def radialOdd (r d s p γ lam z : ℂ) (a : Advanced) :=
  2*z*a.volumeJet+2*γ*z*p*a.matter-lam*d*s*a.shift/(2*r^2)

theorem finite_mixed_split {r : ℂ} (rn : r≠0) (d s Z p γ lam z : ℂ) (a : Advanced)
    (row : shiftPoly r d s Z p γ lam z a=0) :
    gap r d lam z*a.lapse=z*(2*z-Z+2*s/r)*a.size+s*radialOdd r d s p γ lam z a := by
  dsimp [gap,radialOdd];dsimp only [shiftPoly] at row
  field_simp [rn];linear_combination (norm:=ring) row

theorem divided_lapse_wedge {r d s Z p γ lam z : ℂ} (rn : r≠0) (sn : s≠0) (ng : gap r d lam z≠0) {a e : Advanced}
    (A : shiftPoly r d s Z p γ lam z a=0) (B : shiftPoly r d s Z p γ lam z e=0) :
    (a.lapse*e.size-a.size*e.lapse)/s=
      (radialOdd r d s p γ lam z a*e.size-a.size*radialOdd r d s p γ lam z e)/gap r d lam z := by
  have h:=finite_mixed_split rn d s Z p γ lam z a A
  have k:=finite_mixed_split rn d s Z p γ lam z e B
  field_simp [sn,ng];linear_combination (norm:=ring) e.size*h-a.size*k

def regularEqualCut (r d s p γ lam z : ℂ) (a e : Advanced) :=
  r^2*(a.lapse*e.volumeJet-a.volumeJet*e.lapse+
    2*z*(radialOdd r d s p γ lam z a*e.size-a.size*radialOdd r d s p γ lam z e)/gap r d lam z+
    z*s*(a.shift*e.size-a.size*e.shift)-2*γ*s*(a.normal*e.matter-a.matter*e.normal)+
    2*γ*p*(a.lapse*e.matter-a.matter*e.lapse))

theorem same_ingoing_cut {r d s Z p γ lam z : ℂ} (rn : r≠0) (sn : s≠0) (ng : gap r d lam z≠0)
    (h : ℂ) {a e : Advanced} (A : shiftPoly r d s Z p γ lam z a=0) (B : shiftPoly r d s Z p γ lam z e=0) :
    cutPair r s p γ z (stationary r s z h a) (reverseState (stationary r s z h e))
      (sizeNormal s z h a) (sizeNormal s z h e)=h^2*regularEqualCut r d s p γ lam z a e := by
  have eq:=divided_lapse_wedge rn sn ng A B
  unfold regularEqualCut
  rw [show 2*z*(radialOdd r d s p γ lam z a*e.size-a.size*radialOdd r d s p γ lam z e)/gap r d lam z=
    2*z*((a.lapse*e.size-a.size*e.lapse)/s) by rw [eq];ring]
  dsimp [cutPair,stationary,reverseState,pack,sizeNormal];field_simp [sn] <;> ring

theorem same_frequency_tip_wedge {r d k p γ lam z : ℂ} (ng : gap r d lam z≠0) {a e : Advanced}
    (A : TipRows r d k p γ lam z a) (B : TipRows r d k p γ lam z e) :
    (k+2*z)*(a.volumeJet*e.size-a.size*e.volumeJet)=2*γ*k*p*(a.size*e.matter-a.matter*e.size) := by
  have w:a.lapse*e.size-a.size*e.lapse=0:=by
    apply mul_left_cancel₀ ng;rw [mul_zero]
    linear_combination (norm:=ring) e.size*A.lapse-a.size*B.lapse
  linear_combination (norm:=ring) e.size*A.volume-a.size*B.volume+((1-γ*r^2*p^2)/r^2)*w

theorem regularEqualCut_tip_zero {r d k p γ lam z : ℂ} (ng : gap r d lam z≠0) {a e : Advanced}
    (A : TipRows r d k p γ lam z a) (B : TipRows r d k p γ lam z e) :
    regularEqualCut r d 0 p γ lam z a e=0 := by
  have W:=same_frequency_tip_wedge ng A B
  have ja:=A.lapse;have je:=B.lapse
  dsimp [regularEqualCut,radialOdd];simp only [mul_zero,zero_mul,zero_div,sub_zero,add_zero]
  field_simp [ng]
  linear_combination (norm:=ring) r^2*(e.volumeJet*ja-a.volumeJet*je+
    2*γ*p*(e.matter*ja-a.matter*je)+z*W)

#print axioms same_ingoing_cut
#print axioms regularEqualCut_tip_zero
end AdS4CFT3.Scalar.Thermal.Polar.Flux
