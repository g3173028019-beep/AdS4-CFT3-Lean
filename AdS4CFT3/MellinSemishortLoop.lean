import AdS4CFT3.MellinCrossedChannels
/-! # Odd (A,2) one-loop OPE tower, including neighbouring semishort mixing
At physical odd ℓ≥5 use two even (A,+) multiplets and the independent crossed
[0120] cut. Both the sign of the odd channel and the relative 1/2 factor of
its discontinuity are kept. The mixing equation has a unique solution. -/
namespace AdS4CFT3.MellinSemishortLoop
open Real MeasureTheory MellinInversionZeta MellinInversionTower MellinCrossedChannels
open MellinProtectedLoop (scale)
open MellinProtectedTower (pref invert A B)
noncomputable section
theorem linear (n:ℕ)(D:ℝ→ℝ)(c:ℝ):invert n (fun z=>c*D z)=c*invert n D:=by
  have e (z:ℝ):MellinProtectedTower.kerNorm n*block n z/z*(c*D z)
      =c*(MellinProtectedTower.kerNorm n*block n z/z*D z):=by ring
  unfold invert;simp_rw [e];rw [integral_const_mul];ring
def raw (n:ℕ)(D:ℝ→ℝ):ℝ:=invert n (fun z=>8192*scale*D z)
def rA {d:ℕ}(n:ℕ)(p q:Fin d→ℚ):ℚ:=pref n*aa n p q/2
def rB {d:ℕ}(n:ℕ)(q:Fin d→ℚ):ℚ:=pref n*bb n q/2
theorem halfRow {d n:ℕ}(p q:Fin d→ℚ)(hn:d<n)(D:ℝ→ℝ)
    (hD:∀x,0<x→D (MellinInversionCrossed.zz x)=cut p q x):
    raw n D=scale*((rA n p q:ℝ)/π^2+(rB n q:ℝ)):=by
  unfold raw;rw [show (fun z=>8192*scale*D z)=(fun z=>(1/2:ℝ)*(16384*scale*D z)) by funext;ring,
    linear,MellinProtectedTower.measure p q hn D hD];unfold rA rB;push_cast;ring
def oddRhs (j:ℕ):ℝ:= -(invert (j+2) (fun z=> -(8192*scale*oddCut z)))
theorem oriented (j:ℕ):oddRhs j=raw (j+2) oddCut:=by
  unfold oddRhs raw;rw [show (fun z=> -(8192*scale*oddCut z))=(fun z=>(-1:ℝ)*(8192*scale*oddCut z)) by funext;ring,linear];ring
def left (j:ℕ):ℚ:=let x:ℚ:=j;12*(x+2)^4/((2*x+3)^2*(2*x+5)^2)
def mid (j:ℕ):ℚ:=let x:ℚ:=j;6*(x+2)^2/((2*x+3)*(2*x+5))
def solve (j:ℕ)(r a b:ℚ):ℚ:=(r-left j*a-(3/4)*b)/mid j
def oddA (j:ℕ):ℚ:=solve j (rA (j+2) a₁ b₁) (A (j-1)) (A (j+1))
def oddB (j:ℕ):ℚ:=solve j (rB (j+2) b₁) (B (j-1)) (B (j+1))
def OPE (j:ℕ):ℝ:=(oddRhs j-(left j:ℝ)*MellinProtectedTower.OPE (j-1)-(3/4)*MellinProtectedTower.OPE (j+1))/(mid j:ℝ)
theorem mid_pos (j:ℕ):0<(mid j:ℝ):=by unfold mid;push_cast;positivity
theorem identified (j:ℕ)(v:ℝ)(phys:(left j:ℝ)*MellinProtectedTower.OPE (j-1)+(mid j:ℝ)*v+
    (3/4)*MellinProtectedTower.OPE (j+1)=oddRhs j):v=OPE j:=by
  unfold OPE;apply (eq_div_iff (mid_pos j).ne').2;linear_combination phys
theorem all_spins (j:ℕ)(hj:5≤j):OPE j=scale*((oddA j:ℝ)/π^2+(oddB j:ℝ)):=by
  unfold OPE;rw [oriented,halfRow a₁ b₁ (by omega) oddCut (fun x hx=>odd hx),
    MellinProtectedTower.all_spins (j-1) (by omega),MellinProtectedTower.all_spins (j+1) (by omega)]
  unfold oddA oddB solve;push_cast;ring
set_option maxRecDepth 32000 in
set_option maxHeartbeats 15000000 in
theorem samples:oddA 5=254814018760343552/3277699425 ∧ oddB 5=281474976710656/72177105 ∧
    oddA 7=685074908941647872/40125539025 ∧ oddB 7=1250415429340163473408/1517999372546085:=by decide +kernel
#print axioms all_spins
#print axioms samples
end
end AdS4CFT3.MellinSemishortLoop
