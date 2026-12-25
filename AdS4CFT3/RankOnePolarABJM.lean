import AdS4CFT3.RankOneBFWilson
import AdS4CFT3.RankOneTwistedSector
/-! S²×S¹ abelian polar Wilson line correlators.  The phase at each
pole is BZ (4.7), with signs independently chosen at the two end
points.  The actual chiral determinant at nonzero relative magnetic
flux is retained; k dividing the total electric charge is necessary.
The common-flux regulator is unchanged. -/
noncomputable section
namespace AdS4CFT3.RankOnePolarABJM
open Complex Filter RankOneBF RankOneWilson RankOneTwistedABJM RankOneTwistedSector
open TwistedABJMMatter TwistedCircleProduct TwistedChiralFactor RankOneBFMolien
open scoped BigOperators Topology
/-- true = north, false = south. -/
def sign (n:Bool):ℤ:=if n then 1 else -1
def omega (k:ℕ) (β:ℝ):ℂ:=angle ((k:ℝ)*β)
def omegaPhase (k:ℕ) (β:ℝ):ℂ:=fugacity (omega k β)
def shifted (α β:ℝ) (A B:ℤ):ℝ:=α-((A+B:ℤ):ℝ)*β
def level (k:ℕ) (Q Qt:ℤ) (σ τ:Bool) (α β:ℝ) (D:ℕ→Finset ℤ) {n:Fl→ℤ} {a:Fl→ℂ}
    (tw:twist n) (h:contour n a (omega k β)) (M:ℕ):ℂ:=
  raw k M Q Qt (sign σ*Q) (sign τ*Qt) (α:T) (β:T) (D M) (fun d=>hol d tw h)
theorem fug_char (n:ℤ) (s:ℝ):ch n (s:T)=fugacity (angle s)^n:=by
  rw [AddCircle.fourier_coe_apply,fugacity,←exp_int_mul];congr 1;unfold angle;push_cast;ring
theorem phase_char (k:ℕ) (p:ℤ) (β:ℝ):ch p ((k:ℤ) • (β:T))=omegaPhase k β^p:=by
  rw [←AddCircle.coe_zsmul,zsmul_eq_mul,fug_char];rfl
theorem root_shift (k:ℕ) (A B:ℤ) (α β:ℝ) (j:ℕ):
    roots k (eff (α:T) (β:T) A B) j=((shifted α β A B+j/(k:ℝ):ℝ):T):=by
  rw [eff,←AddCircle.coe_zsmul,zsmul_eq_mul,←AddCircle.coe_sub];rfl
theorem wilson_rule (k:ℕ) [NeZero k] (Q Qt d:ℤ) (σ τ:Bool) (α β:ℝ) (D:ℕ→Finset ℤ) {n:Fl→ℤ} {a:Fl→ℂ}
    (tw:twist n) (h:contour n a (omega k β)) (hit:(k:ℤ)*d+Q+Qt=0) (included:∀ᶠ M in atTop,d∈D M):
    Tendsto (level k Q Qt σ τ α β D tw h) atTop (𝓝 (
      (omegaPhase k β)^(-(sign τ*Qt*d))*(k:ℂ)⁻¹*
       ∑j∈Finset.range k,
         let s:=shifted α β (sign σ*Q) (sign τ*Qt)+j/(k:ℝ)
         (fugacity (angle s))^Q*four d n a (angle s) (omega k β))):=by
  have H:=selected k Q Qt (sign σ*Q) (sign τ*Qt) d (α:T) (β:T) D (fun m=>hol m tw h) hit included
  unfold level;dsimp only;simpa only [rootMean,phase_char,root_shift,decorate,ContinuousMap.mul_apply,fug_char,hol_coe,mul_assoc] using H
theorem forbidden (k:ℕ) (Q Qt:ℤ) (σ τ:Bool) (α β:ℝ) (D:ℕ→Finset ℤ) {n:Fl→ℤ} {a:Fl→ℂ}
    (tw:twist n) (h:contour n a (omega k β)) (forbid:¬(k:ℤ)∣Q+Qt) (M:ℕ):
    level k Q Qt σ τ α β D tw h M=0:=raw_zero _ _ _ _ _ _ _ _ _ _ forbid

/-- The background twists which leave two positive chiral zero-lines
when relative magnetic flux is −r. -/
def screenedFlux (r:ℤ):Fl→ℤ:=![-r,-r,1+r,1+r]
theorem screened_twist (r:ℤ):twist (screenedFlux r):=by simp [twist,screenedFlux];ring
theorem screened_matter (r:ℤ) (a b c v ω:ℂ):
    four (-r) (screenedFlux r) (flavors a a b c) v ω=four 0 flux (flavors a a b c) v ω:=by
  rw [two_lines];simp [four,screenedFlux,flavors,exponent,one_zero,show ∀r:ℤ,r-(1+r)+1=0 by intro n;ring]
def shiftedCharge (k:ℕ) (r:ℤ) (τ:Bool) (α β:ℝ):ℝ:=shifted α β 0 (sign τ*((k:ℤ)*r))
theorem screened (k:ℕ) [NeZero k] (r:ℤ) (τ:Bool) (α β:ℝ) {a b c:ℂ} (D:ℕ→Finset ℤ)
    (h:contour (screenedFlux r) (flavors a a b c) (omega k β)) (inc:∀ᶠ M in atTop,-r∈D M)
    (hy:(combined (shiftedCharge k r τ α β) a)^k≠1):
    Tendsto (level k 0 (k*r) true τ α β D (screened_twist r) h) atTop
       (𝓝 ((omegaPhase k β)^((sign τ)*(k:ℤ)*r^2)*
        (k*(combined (shiftedCharge k r τ α β) a)^k/(1-(combined (shiftedCharge k r τ α β) a)^k)^2))):=by
  have sel:(k:ℤ)*(-r)+0+(k:ℤ)*r=0:=by ring
  have H:=wilson_rule k 0 (k*r) (-r) true τ α β D (screened_twist r) h sel inc
  simp only [mul_zero,zpow_zero,one_mul,screened_matter,equal_mode] at H
  have phase: -(sign τ*((k:ℤ)*r)*(-r))=sign τ*(k:ℤ)*r^2:=by ring
  rw [phase,mul_assoc] at H;rw [←degenerate k hy];exact H
end AdS4CFT3.RankOnePolarABJM
#print axioms AdS4CFT3.RankOnePolarABJM.wilson_rule
#print axioms AdS4CFT3.RankOnePolarABJM.screened
