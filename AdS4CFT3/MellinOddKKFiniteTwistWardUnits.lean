import AdS4CFT3.MellinOddKKSixthPhysicalWindowsCore
import AdS4CFT3.MellinOddKKUndividedWardScore
import AdS4CFT3.MellinOddKKFiniteTwistCutFrameCore
/-!
# Finite real Einstein Ward input at the physical charges of one twist

At shell m, charge b needs only the Ward triangle of depth m-b.  In
particular the innermost charge of twist seventeen needs seven radial
levels, while the outermost needs only the original scalar. The proof
uses nonzero Ward heads, never division by an unknown OPE weight or
positivity of the signed Einstein vertex.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistWardUnits
open Finset
open MellinOddKKChargeReadout (spectrum source₀ block₀ head₀)
open MellinOddKKSixthPhysicalWindows (Window)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKFiniteTwistCutFrame (gravity contact free charge)
noncomputable section
theorem exact_row {p:ℚ} (hp:1<p) (q l:ℕ):
    (source₀ p q (2*l):ℝ)=
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),(spectrum p i j:ℝ)*(block₀ p i (2*j) (q-i) (2*l):ℝ))+
    (∑j:Fin l,(spectrum p q j:ℝ)*(block₀ p q (2*j) 0 (2*l):ℝ))+
    (spectrum p q l:ℝ)*(head₀ p q (2*l):ℝ):=by
  have S:=MellinOddKKChargeReadout.spectrum.eq_1 p q l
  have E:=congrArg (fun x:ℚ=>(x:ℝ))
    ((eq_div_iff (MellinOddKKUndividedWardScore.no_head_zero hp q (2*l))).mp S)
  push_cast at E
  linarith

theorem finite {D:ℕ} {p:ℚ} (hp:1<p) {A:ℝ} {Y:ℕ→ℕ→ℝ} (raw:Window D p A Y)
    (q l:ℕ) (d:q+l≤D):Y q l=A*(spectrum p q l:ℝ):=by
  induction q using Nat.strong_induction_on generalizing l with
  | ind q rad=>
    induction l using Nat.strong_induction_on with
    | ind l ang=>
      have low (i:Fin q) (j:Fin (l+(q-i.val)+1)):Y i j=A*(spectrum p i j:ℝ):=
        rad i i.isLt j (by have:=i.isLt;have:=j.isLt;omega)
      have same (j:Fin l):Y q j=A*(spectrum p q j:ℝ):=ang j j.isLt (by have:=j.isLt;omega)
      have E:=raw q l d
      rw [exact_row hp q l] at E
      simp only [mul_add,Finset.mul_sum,←mul_assoc,low,same] at E
      have H:(head₀ p q (2*l):ℝ)≠0:=by exact_mod_cast MellinOddKKUndividedWardScore.no_head_zero hp q (2*l)
      exact (mul_right_cancel₀ H (add_left_cancel E)).symm

def Inputs (m:ℕ) (Y:ℕ→ℕ→ℕ→ℝ):Prop:=
  ∀b,b≤m→Window (m-b) (oddCharge b) (gravity b:ℝ) (Y b)
def measured (m:ℕ) (Y:ℕ→ℕ→ℕ→ℝ) (F:ℝ→ℝ):ℝ:=
  ∑b∈range (m+1),Y b (m-b) 0*(contact m b:ℝ)/(free m b:ℝ)*F (charge m b:ℝ)
theorem coefficient {m b:ℕ} (hb:b≤m) {Y:ℕ→ℕ→ℕ→ℝ} (W:Inputs m Y):
    Y b (m-b) 0=(gravity b:ℝ)*(spectrum (oddCharge b) (m-b) 0:ℝ):=by
  have hp:1<oddCharge b:=by unfold oddCharge;linarith [Nat.cast_nonneg (α:=ℚ) b]
  exact finite hp (W b hb) _ _ (by omega)
theorem required: (∑b∈range 8,∑q∈range (7-b+1),(7-b-q+1))=120:=by decide +kernel
#print axioms finite
#print axioms coefficient
end
end AdS4CFT3.MellinOddKKFiniteTwistWardUnits
