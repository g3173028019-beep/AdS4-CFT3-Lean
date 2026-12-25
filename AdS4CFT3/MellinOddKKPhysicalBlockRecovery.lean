import AdS4CFT3.MellinOddKKThirdUniversalPrimary
/-!
# Recovery from the 22pp block expansion, not from a supplied list of primaries

This is the precise field-theory input for the odd Einstein channel:
after the common signed tree vertex is stripped, the Mellin source is
expanded in the indicated weighted conformal blocks. Everything after
this expansion is triangular algebra. The proof applies to real-valued
measured block weights, so it does not assume they are rational. It
shows that the cubic radial and spin-six weights are the rational
values inferred from the crossed source. No diagonalization of
degenerate primaries or construction of the full CFT is postulated.
-/
namespace AdS4CFT3.MellinOddKKPhysicalBlockRecovery
open Finset
open MellinOddKKChargeReadout (source₀ head₀ ward₀ block₀ spectrum)
open MellinOddKKCompositionQuadrature (poch)
open MellinOddKKThirdEdgeShape (thirdPrimary)
noncomputable section

theorem poch_pos {a:ℚ} (ha:0<a) (n:ℕ):0<poch a n:=by
  induction n with
  | zero=>norm_num [poch]
  | succ n ih=>simp only [poch];positivity

theorem ward_pos {p:ℚ} (hp:1<p) (J:ℕ):0<ward₀ p J:=by
  have pp:0<p:=by linarith
  unfold ward₀;positivity [sub_pos.mpr hp]

theorem head_pos {p:ℚ} (hp:1<p) (i J:ℕ):0<head₀ p i J:=by
  have sg:=ward_pos hp 0
  have s:=ward_pos (p:=p+2*i) (by linarith [(Nat.cast_nonneg i:0≤(i:ℚ))]) J
  have h:=poch_pos (show (0:ℚ)<1/2 by norm_num) J
  unfold head₀;positivity

/-- Resolved source equation at fixed real normalized weights. The
higher-spin ancestors at earlier radial shells are retained. -/
def Expansion (p:ℚ) (g:ℕ→ℕ→ℝ):Prop:=∀q l,
  (source₀ p q (2*l):ℝ)=
    (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),g i j*(block₀ p i (2*j) (q-i) (2*l):ℝ))+
    (∑j:Fin l,g q j*(block₀ p q (2*j) 0 (2*l):ℝ))+
    g q l*(head₀ p q (2*l):ℝ)

/-- Actual computed weights satisfy the complete specified expansion
without appealing to uniqueness or to a candidate row. -/
theorem built {p:ℚ} (hp:1<p):Expansion p (fun q l=>(spectrum p q l:ℝ)) := by
  intro q l
  have s:=MellinOddKKChargeReadout.spectrum.eq_1 p q l
  have nz:head₀ p q (2*l)≠0:=(head_pos hp ..).ne'
  have e: spectrum p q l*head₀ p q (2*l)=
       source₀ p q (2*l)-
         (∑i:Fin q,∑j:Fin (l+(q-i.val)+1),spectrum p i j*block₀ p i (2*j) (q-i) (2*l))-
         (∑j:Fin l,spectrum p q j*block₀ p q (2*j) 0 (2*l)) :=
    (eq_div_iff nz).mp s
  have R:=congrArg (fun x:ℚ=>(x:ℝ)) e
  push_cast at R
  linarith

/-- A real block expansion on this channel has exactly the solver's
normalized weighted outputs, regardless of any independent measurement. -/
theorem recovery {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g) (q l:ℕ) :
    g q l=(spectrum p q l:ℝ) := by
  have B:=built hp
  induction q using Nat.strong_induction_on generalizing l with
  | ind q iq=>
    induction l using Nat.strong_induction_on with
    | ind l il=>
      have r (i:Fin q) (j:ℕ):g i j=(spectrum p i j:ℝ):=iq i i.isLt j
      have s (j:Fin l):g q j=(spectrum p q j:ℝ):=il j j.isLt
      have A:=H q l
      rw [B q l] at A
      simp only [r,s] at A
      have nz:(head₀ p q (2*l):ℝ)≠0:=by exact_mod_cast (head_pos hp q (2*l)).ne'
      exact mul_right_cancel₀ nz (add_left_cancel A).symm

theorem resolved_third {p:ℚ} (hp:1<p) {g:ℕ→ℕ→ℝ} (H:Expansion p g):
    g 3 0=(thirdPrimary p:ℝ) := by rw [recovery hp H,MellinOddKKThirdUniversalPrimary.scalar hp]

/-- If dimensional weights are reported with a nonzero signed or complex-
phase-stripped real normalization, the inference commutes with restoring it. -/
theorem restore {p:ℚ} (hp:1<p) (G:ℝ) (nz:G≠0) (g:ℕ→ℕ→ℝ)
    (H:Expansion p (fun q l=>g q l/G)):
    g 3 0=G*(thirdPrimary p:ℝ):=by
  have eq:=resolved_third hp H
  change g 3 0/G=_ at eq
  simpa only [mul_comm G] using (div_eq_iff nz).mp eq

#print axioms recovery
#print axioms restore
end
end AdS4CFT3.MellinOddKKPhysicalBlockRecovery
