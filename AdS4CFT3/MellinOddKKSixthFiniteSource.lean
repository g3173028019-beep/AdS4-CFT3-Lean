import AdS4CFT3.MellinOddKKUndividedWardScore
import AdS4CFT3.MellinOddKKSixthTriangle
import AdS4CFT3.MellinOddKKCertifiedRowPrefix
/-!
# The finite four-point input required for the measured sixth triangle

Recovering a finite radial/spin triangle needs only the Ward moment
equations in that very triangle, not a global QFT reconstruction and
not even an infinite tail of block data. The real weighted on-shell
primaries may include a nonzero overall Einstein phase. Both the
operator recovery and the regular charge head are checked here.
-/
namespace AdS4CFT3.MellinOddKKSixthFiniteSource
open Finset
open MellinOddKKChargeReadout (source₀ block₀ head₀ spectrum)
open MellinOddKKSixthTriangle (table)
open MellinOddKKCertifiedRowPrefix (meshPoint)
noncomputable section

structure Archive (p:ℚ) : Prop where
  lower : ∀i j,i+j≤5→spectrum p i j=MellinOddKKFifthTriangle.table p i j
  high : ∀i j,i+j=6→i≤1→spectrum p i j=table p i j
  three : ∀q l,q+l=6→meshPoint table q l 1
  fortySeven : ∀q l,q+l=6→meshPoint table q l 45

def Expansion (R:ℕ) (p:ℚ) (g:ℕ→ℕ→ℝ):Prop:=∀q l,q+l≤6→q≤R→
  (source₀ p q (2*l):ℝ)=
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),g i j*(block₀ p i (2*j) (q-i) (2*l):ℝ))+
    (∑j:Fin l,g q j*(block₀ p q (2*j) 0 (2*l):ℝ))+
    g q l*(head₀ p q (2*l):ℝ)

theorem built {p:ℚ} (hp:1<p) (R:ℕ):Expansion R p (fun q l=>(spectrum p q l:ℝ)) :=by
  intro q l _ _
  have S:=MellinOddKKChargeReadout.spectrum.eq_1 p q l
  have Z:=MellinOddKKUndividedWardScore.no_head_zero hp q (2*l)
  have E: spectrum p q l*head₀ p q (2*l)=
       source₀ p q (2*l)-(∑i:Fin q,∑j:Fin (l+(q-i.val)+1),spectrum p i j*block₀ p i (2*j) (q-i) (2*l))-
         (∑j:Fin l,spectrum p q j*block₀ p q (2*j) 0 (2*l)) :=(eq_div_iff Z).mp S
  have F:=congrArg (fun x:ℚ=>(x:ℝ)) E
  push_cast at F
  linarith

theorem recover {p:ℚ} (hp:1<p) {R:ℕ} {g:ℕ→ℕ→ℝ} (H:Expansion R p g)
    (q l:ℕ) (d:q+l≤6) (qr:q≤R):g q l=(spectrum p q l:ℝ) :=by
  have B:=built hp R
  induction q using Nat.strong_induction_on generalizing l with
  | ind q iq=>
    induction l using Nat.strong_induction_on with
    | ind l il=>
      have low (i:Fin q) (j:Fin (l+(q-i.val)+1)):g i j=(spectrum p i j:ℝ):=
        iq i i.isLt j (by have:=i.isLt;have:=j.isLt;omega) (by have:=i.isLt;omega)
      have ang (j:Fin l):g q j=(spectrum p q j:ℝ):=
        il j j.isLt (by have:=j.isLt;omega)
      have eq:=H q l d qr
      rw [B q l d qr] at eq
      simp only [low,ang] at eq
      have nz:(head₀ p q (2*l):ℝ)≠0:=by exact_mod_cast MellinOddKKUndividedWardScore.no_head_zero hp q (2*l)
      exact mul_right_cancel₀ nz (add_left_cancel eq).symm
theorem signed {R:ℕ} {p:ℚ} (hp:1<p) {G:ℝ} (nonzero:G≠0) {g:ℕ→ℕ→ℝ}
    (H:Expansion R p (fun q l=>g q l/G)) {q l:ℕ} (d:q+l≤6) (qr:q≤R)
    (measured:spectrum p q l=table p q l):g q l=G*(table p q l:ℝ) :=by
  have W:=recover hp H q l d qr
  change g q l/G=_ at W
  rw [measured] at W
  simpa only [mul_comm G] using (div_eq_iff nonzero).mp W
#print axioms recover
end
end AdS4CFT3.MellinOddKKSixthFiniteSource
