import AdS4CFT3.MellinOddKKLoopPoleQuartic
/-!
# All-twist absolute normalization of the mixed one-loop scalar projection

The odd radial half-factorials in the Mellin residue, the primary
head and the radial weight do not separately look like a local norm.
After the genuine quartic inversion they cancel to a positive
quadratic multiple of the R⁴ shell weight. The mixed finite-charge
tree decomposition remains a separate identity; this computation
concerns only the independently normalized one-loop side.
-/
namespace AdS4CFT3.MellinOddKKLoopPoleNormalization
open MellinOddKKFiniteTwistCutFrame (h f loop primaryHead normShell contactShell aggregate spinZeroForm)
open MellinOddKKLoopPoleCalculus (half_step fact_step hpos fpos)
theorem powers (m:ℕ):(4:ℚ)^(2*m+7)=((2:ℚ)^(2*m+13))^2/4096:=by
  apply (eq_div_iff (by norm_num : (4096:ℚ)≠0)).2
  rw [show (4:ℚ)=2^2 by norm_num,show (4096:ℚ)=2^12 by norm_num,
    ←pow_mul,←pow_add,←pow_mul]
  congr 1;omega

theorem calibrated (m:ℕ):loop m=aggregate m:=by
  have hr4:h (m+4)=((m:ℚ)+7/2)*h (m+3):=by
    rw [show m+4=(m+3)+1 by omega,half_step];push_cast;ring
  have hr5:h (m+5)=((m:ℚ)+9/2)*h (m+4):=by
    rw [show m+5=(m+4)+1 by omega,half_step];push_cast;ring
  have fr:f (2*m+6)=(2*(m:ℚ)+6)*f (2*m+5):=by
    rw [show 2*m+6=(2*m+5)+1 by omega,fact_step];push_cast;ring
  rw [loop,MellinOddKKLoopPoleQuartic.entire,aggregate,contactShell,normShell,primaryHead,
     powers m,hr5,hr4,fr]
  unfold spinZeroForm
  have A:2*(m:ℚ)+3-1≠0:=by linarith [Nat.cast_nonneg (α:=ℚ) m]
  rw [show 2*(m:ℚ)+3-1=2*m+2 by ring]
  field_simp (disch:=first | positivity | exact (hpos _).ne' | exact (fpos _).ne' | exact A) <;> ring

theorem contact_pos (m:ℕ):0<contactShell m:=by
  unfold contactShell;positivity [hpos (m+3),hpos (m+5),hpos (2*m+5)]
theorem norm_pos (m:ℕ):0<normShell m:=by
  unfold normShell;positivity [fpos m,hpos (m+1),fpos (2*m+5),hpos (m+4),hpos (2*m+5),fpos (m+4)]
theorem positive (m:ℕ):0<loop m:=by
  rw [calibrated,aggregate];positivity [contact_pos m,norm_pos m]
theorem scaled (m:ℕ):224*loop m*normShell m/(contactShell m)^2=10*(m:ℚ)^2+55*m+63:=by
  rw [calibrated];unfold aggregate
  field_simp [(contact_pos m).ne',(norm_pos m).ne'] <;> ring
#print axioms calibrated
end AdS4CFT3.MellinOddKKLoopPoleNormalization
