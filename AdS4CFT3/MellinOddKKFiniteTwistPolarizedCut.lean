import AdS4CFT3.MellinOddKKFiniteTwistPhysicalCut
/-!
# Scalar odd cut for a polarized Einstein plus R⁴ insertion

On the measured odd shells every charge carries two independent signed
tree coefficients and the same positive free norm. We can therefore
unmix the quadratic form for a general pair of reduced couplings.
Its off-diagonal is the independently Mellin-inverted mixed loop. The
pure Einstein entry computed here is a *tree unitarity prediction*,
not a second inversion of a pure one-loop Mellin amplitude. Only the
scalar projection is asserted.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistPolarizedCut
open Finset
open MellinOddKKFiniteTwistCutFrame (gravity contact free loop tree)
open MellinOddKKFiniteTwistTreeLoop (known primary Inputs)
open MellinOddKKFiniteTwistWardUnits (measured)
def vertex (m b:ℕ):ℚ:=gravity b*known b (m-b)
def einstein (m:ℕ):ℚ:=∑b∈range (m+1),vertex m b^2/free m b
def contactSquare (m:ℕ):ℚ:=∑b∈range (m+1),contact m b^2/free m b
def gap (m:ℕ):ℚ:=einstein m*contactSquare m-(loop m)^2
noncomputable section
def energy (m:ℕ) (Y:ℕ→ℕ→ℕ→ℝ) (u v:ℝ):ℝ:=
  ∑b∈range (m+1),(u*Y b (m-b) 0+v*(contact m b:ℝ))^2/(free m b:ℝ)
theorem entire {m:ℕ} (small:m≤7) (old:Inputs m)
    {Y:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs m Y) (u v:ℝ):
    energy m Y u v=u^2*(einstein m:ℝ)+2*u*v*(loop m:ℝ)+v^2*(contactSquare m:ℝ):=by
  have X:=MellinOddKKFiniteTwistTreeLoop.mass ⟨m,by omega⟩
  change (∑b∈range (m+1),tree known m b)=loop m at X
  rw [←X];unfold energy einstein contactSquare
  push_cast;rw [mul_sum,mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro b hb
  have le:b≤m:=by have:=mem_range.mp hb;omega
  rw [MellinOddKKFiniteTwistWardUnits.coefficient le W]
  have A:=MellinOddKKFiniteTwistTreeLoop.attached small old le
  unfold primary at A;rw [A];unfold tree vertex;push_cast;ring

theorem contact_positive:∀m:Fin 8,0<contactSquare m:=by decide +kernel
theorem rank:gap 0=0 ∧ ∀j:Fin 7,0<gap (j.val+1):=by decide +kernel
/-- The optimal R⁴ subtraction leaves the pure Einstein Schur remainder.
The first shell is exceptional because it contains a single channel. -/
theorem completed_square {m:ℕ} (small:m≤7) (old:Inputs m)
    {Y:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs m Y) (u v:ℝ):
    energy m Y u v=(contactSquare m:ℝ)*(v+u*(loop m:ℝ)/(contactSquare m:ℝ))^2+
      u^2*((gap m/contactSquare m:ℚ):ℝ):=by
  rw [entire small old W];unfold gap;push_cast
  have V:(contactSquare m:ℝ)≠0:=by exact_mod_cast (contact_positive ⟨m,by omega⟩).ne'
  field_simp [V] <;> ring

theorem nonzero {m:ℕ} (positive:0<m) (small:m≤7) (old:Inputs m)
    {Y:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs m Y)
    {u v:ℝ} (coupled:u≠0 ∨ v≠0):0<energy m Y u v:=by
  have V:0<(contactSquare m:ℝ):=by exact_mod_cast contact_positive ⟨m,by omega⟩
  have D:0<gap m:=by
    have e:=rank.2 ⟨m-1,by omega⟩
    simpa only [show m-1+1=m by omega] using e
  have R:0<((gap m/contactSquare m:ℚ):ℝ):=by exact_mod_cast div_pos D (contact_positive ⟨m,by omega⟩)
  rw [completed_square small old W];by_cases zero:u=0
  · subst u;obtain no|yes:=coupled
    · exact (no rfl).elim
    · simp;exact mul_pos V (sq_pos_of_ne_zero yes)
  · exact add_pos_of_nonneg_of_pos (mul_nonneg V.le (sq_nonneg _)) (mul_pos (sq_pos_of_ne_zero zero) R)
#print axioms entire
#print axioms nonzero
end
end AdS4CFT3.MellinOddKKFiniteTwistPolarizedCut
