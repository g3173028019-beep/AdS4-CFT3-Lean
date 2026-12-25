import AdS4CFT3.MellinOddKKFiniteTwistTreeLoop
import AdS4CFT3.MellinOddKKFiniteTwistWardUnits
/-!
# Actual boundary charge-resolved cut and absolute independent-loop units

Multiplication by 2π² C₄(1) restores the mixed odd dDisc used in
the one-loop notebook. Only the finite raw Einstein Ward windows
at the charges of the given shell enter. A detector may be any
real weighting, positive or not; no fitted angular law is assumed.
The constant detector exhausts the independently inverted loop.
The first detector moment at twist seventeen resolves the internal
momentum fraction (p+1)/(τ+1), which the total loop does not specify.
-/
namespace AdS4CFT3.MellinOddKKFiniteTwistPhysicalCut
open Finset
open MellinOddKKFiniteTwistTreeLoop (primary known data)
open MellinOddKKFiniteTwistCutFrame (tree loop gravity contact free charge)
open MellinOddKKFiniteTwistWardUnits (measured)
noncomputable section
theorem detect {m:ℕ} (small:m≤7) (old:MellinOddKKFiniteTwistTreeLoop.Inputs m)
    {Y:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs m Y) (F:ℝ→ℝ):
    measured m Y F=(loop m:ℝ)*∑b∈range (m+1),(data m b:ℝ)*F (charge m b:ℝ):=by
  have nz:(loop m:ℝ)≠0:=by exact_mod_cast (MellinOddKKFiniteTwistCutFrame.positive_through_seven ⟨m,by omega⟩).ne'
  unfold measured;rw [mul_sum];apply sum_congr rfl;intro b hb
  have le:b≤m:=by have:=mem_range.mp hb;omega
  rw [MellinOddKKFiniteTwistWardUnits.coefficient le W]
  have E:=MellinOddKKFiniteTwistTreeLoop.attached small old le
  change _=(loop m:ℝ)*(((tree known m b/loop m:ℚ):ℝ)*_)
  unfold tree;simp only [Rat.cast_div,Rat.cast_mul]
  rw [←E];unfold primary
  field_simp [nz] <;> ring
theorem all_mass {m:ℕ} (small:m≤7):
    (∑b∈range (m+1),(data m b:ℝ))=1:=by
  have O:=MellinOddKKFiniteTwistTreeLoop.mass ⟨m,by omega⟩
  have nz:loop m≠0:=(MellinOddKKFiniteTwistCutFrame.positive_through_seven ⟨m,by omega⟩).ne'
  exact_mod_cast (show (∑b∈range (m+1),data m b)=1 by
    unfold data;rw [←sum_div,O];exact div_self nz)
theorem absolute {m:ℕ} (small:m≤7) (old:MellinOddKKFiniteTwistTreeLoop.Inputs m)
    {Y:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs m Y) (C₄:ℝ):
    2*Real.pi^2*C₄*measured m Y (fun _=>1)=2*Real.pi^2*C₄*(loop m:ℝ):=by
  rw [detect small old W];simp only [mul_one,all_mass small]
theorem first_at_seventeen (old:MellinOddKKFiniteTwistTreeLoop.Inputs 7)
    {Y:ℕ→ℕ→ℕ→ℝ} (W:MellinOddKKFiniteTwistWardUnits.Inputs 7 Y):
    measured 7 Y id/(loop 7:ℝ)=1091531268096361/1246075910356992:=by
  rw [detect (by decide) old W]
  have nz:(loop 7:ℝ)≠0:=by exact_mod_cast (MellinOddKKFiniteTwistCutFrame.positive_through_seven ⟨7,by decide⟩).ne'
  rw [mul_div_cancel_left₀ _ nz]
  change (∑b∈range 8,(data 7 b:ℝ)*(charge 7 b:ℝ))=_
  have E:=congrArg (fun z:ℚ=>(z:ℝ)) MellinOddKKFiniteTwistTreeLoop.moments.1
  push_cast at E
  exact E
#print axioms absolute
#print axioms first_at_seventeen
end
end AdS4CFT3.MellinOddKKFiniteTwistPhysicalCut
