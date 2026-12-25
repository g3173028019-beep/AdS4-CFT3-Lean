import AdS4CFT3.MellinOddRRAllOddUniversalRawNormalization
import AdS4CFT3.MellinOddRRAllOddFifthShellOptical
import AdS4CFT3.MellinOddKKAllDepthShortPhysicalTransfer
/-!
# Actual all-depth independent RR loop primary, normalized recursion

Every original RR raw source has the separately defined true
finite Barnes projection. Every prior RR primary contributes
its actual short Ward wave at the appropriate spin, including
clipped endpoints. The first-shell physical shape shift is
kept exact. This gives an unconditional evaluation algorithm
for the original solve, without using any tree prediction or
old fitted numerical primary coefficients as an input.
-/
namespace AdS4CFT3.MellinOddRRAllOddAllDepthNormalizedSolve
open Finset
open MellinOddKKChargeReadout (a₀)
open MellinOddRRAllOddPrimaryRecurrence (solve absHead absTransfer head_pos)
open MellinOddRRAllOddRawSpinParity (rawSpin)
open MellinOddRRAllOddFifthShellData (shapeProduct)
open MellinOddRRAllOddFifthShellOptical (shiftedSource)
open MellinOddKKAllDepthShortPhysicalTransfer (shortTransfer)
noncomputable section

def rawRatio :ℕ→ℕ→ℚ
  | 0,_=>1
  | 1,l=>MellinOddRRAllOddLowSpinExact.ratio (2*l:ℕ)
  | u+2,l=>MellinOddRRAllOddUniversalRawNormalization.ratio u (2*l)

theorem source_exact (r l:ℕ):rawSpin r (2*l)=rawSpin 0 (2*l)*rawRatio r l:=by
  cases r with
  | zero=>simp [rawRatio]
  | succ r=>
    cases r with
    | zero=>exact MellinOddRRAllOddLowSpinExact.raw1 l
    | succ u=>exact MellinOddRRAllOddUniversalRawNormalization.exact u l

def coefficient (r l:ℕ):ℚ:=
  rawRatio r l-∑i:Fin r,∑k∈range (r-i.val+1),
    shapeProduct (2*l:ℕ) k*coefficient i.val (l+k)*
      shortTransfer (a₀ 3+i.val) (2*(l+k)) (r-i.val) (2*l)
termination_by r
decreasing_by exact i.isLt

theorem transfer_exact (i k l d:ℕ):
    absTransfer i (2*(l+k)) d (2*l)=
      absHead i (2*(l+k))*shortTransfer (a₀ 3+i) (2*(l+k)) d (2*l):=by
  unfold absTransfer absHead
  have H:=MellinOddKKAllDepthShortPhysicalTransfer.actual 3 i (l+k) d l (by norm_num) (by omega)
  norm_num only [Nat.cast_ofNat] at H
  rw [H]
  ring

theorem actual (r l:ℕ):
    solve r l*absHead r (2*l)=rawSpin 0 (2*l)*coefficient r l:=by
  induction r using Nat.strong_induction_on generalizing l with
  | ind r IH=>
    rw [solve,div_mul_cancel₀ _ (head_pos r (2*l)).ne',source_exact r l,coefficient]
    have E:(∑i:Fin r,∑k∈range (r-i.val+1),solve i.val (l+k)*
        absTransfer i.val (2*(l+k)) (r-i.val) (2*l))=
      rawSpin 0 (2*l)*∑i:Fin r,∑k∈range (r-i.val+1),
        shapeProduct (2*l:ℕ) k*coefficient i.val (l+k)*
          shortTransfer (a₀ 3+i.val) (2*(l+k)) (r-i.val) (2*l):=by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro k _
      rw [transfer_exact,←mul_assoc,IH i.val i.isLt (l+k),shiftedSource l k]
      ring
    rw [E]
    ring

theorem solve_exact (r l:ℕ):solve r l=rawSpin 0 (2*l)*coefficient r l/absHead r (2*l):=
  (eq_div_iff (head_pos r (2*l)).ne').mpr (actual r l)

theorem physical (g:ℕ→ℕ→ℚ) (E:MellinOddRRAllOddPrimaryRecurrence.Expansion g) (r l:ℕ):
    g r l=rawSpin 0 (2*l)*coefficient r l/absHead r (2*l):=
  (MellinOddRRAllOddPrimaryRecurrence.inferred g E r l).trans (solve_exact r l)

#print axioms physical
end
end AdS4CFT3.MellinOddRRAllOddAllDepthNormalizedSolve
