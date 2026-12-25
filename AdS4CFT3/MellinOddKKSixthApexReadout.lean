import AdS4CFT3.MellinOddKKSixthPhysicalWindows
/-!
# What each separately measured apex contributes to the six-step detector

The 84-moment sufficient window need not be asserted minimal. Its seven
highest scalar moments, however, cannot be thrown away merely because
the physical extrapolation subtracts lower shells. A perturbation of
one apex changes no other Ward equation in its local triangle, and
enters the original seven-charge detector with an explicit nonzero
slope. This is sensitivity of a measured finite response, not a new
claim that the ABJM correlator admits arbitrary deformations.
-/
namespace AdS4CFT3.MellinOddKKSixthApexReadout
open Finset
open MellinOddKKChargeReadout (head₀ block₀ source₀)
open MellinOddKKChargeValuation (oddCharge)
open MellinOddKKChargeVertexProduct (vertex)
open MellinOddKKSixthChargeUnits (observed)
open MellinOddKKSixthPhysicalWindows (Window)
noncomputable section

def report (p:ℚ) (Y:ℕ→ℕ→ℝ) (q l:ℕ):ℝ:=
  (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),Y i j*(block₀ p i (2*j) (q-i) (2*l):ℝ))+
    (∑j:Fin l,Y q j*(block₀ p q (2*j) 0 (2*l):ℝ))+Y q l*(head₀ p q (2*l):ℝ)
def bump (D:ℕ) (t:ℝ) (Y:ℕ→ℕ→ℝ) (q l:ℕ):ℝ:=
  if q=D ∧ l=0 then Y q l+t else Y q l

theorem triangular {D q l:ℕ} (d:q+l≤D) (p:ℚ) (Y:ℕ→ℕ→ℝ) (t:ℝ):
    report p (bump D t Y) q l=report p Y q l+
      if q=D ∧ l=0 then t*(head₀ p D 0:ℝ) else 0:=by
  have lo (i:Fin q) (s:ℕ):bump D t Y i s=Y i s:=by
    have ne:i.val≠D:=by have:=i.isLt;omega
    simp [bump,ne]
  have ag (j:Fin l):bump D t Y q j=Y q j:=by
    have ne:¬(q=D ∧ j.val=0):=by have:=j.isLt;omega
    simp [bump,ne]
  unfold report;simp only [lo,ag]
  by_cases H:q=D ∧ l=0
  · obtain ⟨rfl,rfl⟩:=H;simp [bump];ring
  · simp [bump,H]
theorem source_window {D:ℕ} {p:ℚ} {A:ℝ} {Y:ℕ→ℕ→ℝ} (data:Window D p A Y)
    (q l:ℕ) (d:q+l≤D) (t:ℝ):
    report p (bump D t Y) q l=A*(source₀ p q (2*l):ℝ)+
      if q=D ∧ l=0 then t*(head₀ p D 0:ℝ) else 0:=by
  rw [triangular d]
  exact congrArg (fun z:ℝ=>z+_) (data q l d).symm

def localCharge (b j:ℕ):ℕ:=b+(6-j)
theorem distinct (b:ℕ) {i j:ℕ} (hi:i≤6) (hj:j≤6):localCharge b i=localCharge b j ↔ i=j:=by
  unfold localCharge;omega
def amend (b j:ℕ) (t:ℝ) (Y:ℕ→ℕ→ℕ→ℝ) (k:ℕ):ℕ→ℕ→ℝ:=
  if k=localCharge b j then bump j t (Y k) else Y k
def gain (A:ℕ→ℝ) (b j:ℕ):ℝ:=((b:ℝ)+8)^6*((-1:ℝ)^(6-j))*((6:ℕ).choose j:ℝ)*
    (vertex j ((localCharge b j:ℕ):ℚ):ℝ)/A (localCharge b j)

theorem exposed (A:ℕ→ℝ) (b j:ℕ) (inside:j≤6) (Y:ℕ→ℕ→ℕ→ℝ) (t:ℝ):
    observed A (amend b j t Y) b=observed A Y b+gain A b j*t:=by
  have addAt (i:ℕ) (hi:i∈range 7):
      amend b j t Y (b+(6-i)) i 0=Y (b+(6-i)) i 0+(if i=j then t else 0):=by
    by_cases h:i=j
    · subst i;simp [amend,bump,localCharge]
    · have v:localCharge b i≠localCharge b j:=mt ((distinct b (by have:=mem_range.mp hi;omega) inside).mp) h
      have vv:b+(6-i)≠localCharge b j:=v
      simp [amend,vv,h]
  unfold observed;unfold gain
  have pt (i:ℕ) (hi:i∈range 7):
      (-1:ℝ)^(6-i)*((6:ℕ).choose i:ℝ)*(amend b j t Y (b+(6-i)) i 0/A (b+(6-i))*(vertex i ((b+(6-i):ℕ):ℚ):ℝ))=
      (-1:ℝ)^(6-i)*((6:ℕ).choose i:ℝ)*(Y (b+(6-i)) i 0/A (b+(6-i))*(vertex i ((b+(6-i):ℕ):ℚ):ℝ))+
      if i=j then (-1:ℝ)^(6-i)*((6:ℕ).choose i:ℝ)*(t/A (b+(6-i))*(vertex i ((b+(6-i):ℕ):ℚ):ℝ)) else 0:=by
    rw [addAt i hi];split_ifs <;> ring
  rw [sum_congr rfl pt,sum_add_distrib]
  simp only [sum_ite_eq',mem_range,if_pos (by omega : j<7),localCharge]
  ring

theorem nonzero {A:ℕ→ℝ} {b j:ℕ} (inside:j≤6) (unit:A (localCharge b j)≠0):gain A b j≠0:=by
  have V:0<(vertex j ((localCharge b j:ℕ):ℚ):ℝ):=by
    exact_mod_cast MellinOddKKChargeVertexProduct.positive j (Nat.cast_nonneg _)
  have C:0<((6:ℕ).choose j:ℝ):=by exact_mod_cast Nat.choose_pos inside
  unfold gain
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by positivity) (by positivity)) C.ne') V.ne') unit
#print axioms source_window
#print axioms exposed
end
end AdS4CFT3.MellinOddKKSixthApexReadout
