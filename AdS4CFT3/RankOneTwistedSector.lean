import AdS4CFT3.RankOneTwistedABJM
import AdS4CFT3.RankOneBFMolien
/-! A closed, finite-level, genus-zero rank-one ABJM twisted sector.
For fluxes (0,0,1,1) only two positive-charge Ramond zero lines remain,
so Ω drops out but the half-holonomies contribute one unit of *gauge*
charge. Equal active fugacities give a simple exact meromorphic function
whose convergent expansion counts charge-shifted two-variable monomials.
-/
noncomputable section
namespace AdS4CFT3.RankOneTwistedSector
open Complex Filter RankOneBF RankOneBFMolien RankOneTwistedABJM TwistedChiralFactor TwistedABJMMatter TwistedCircleProduct TwistedOmegaSpectrum
open scoped BigOperators Topology
def flux :Fl→ℤ:=![0,0,1,1]
theorem flux_ok:twist flux:=by norm_num [twist,flux,Matrix.cons_val_zero,Matrix.cons_val_succ]
def flavors (a b c d:ℂ):Fl→ℂ:=![a,b,c,d]
theorem one_zero (u ω:ℂ):answer 1 u ω=weight u ∧ answer 0 u ω=1:=by
  simp [answer,shift,mag]
theorem two_lines (a b c d v ω:ℂ):four 0 flux (flavors a b c d) v ω=weight (v+a)*weight (v+b):=by
  simp [four,flux,flavors,exponent,(one_zero _ _).1,(one_zero _ _).2]
theorem fug_angle (s:ℝ):fugacity (angle s)=ch 1 (s:T):=by
  rw [AddCircle.fourier_coe_apply,fugacity];congr 1;push_cast;unfold angle;ring
theorem fug_shift (k:ℕ) (α:ℝ) (j:ℕ):
    fugacity (angle (α+j/(k:ℝ)))=fugacity (angle α)*unitRoot k^j:=by
  rw [fug_angle,fug_angle,show ((α+j/(k:ℝ):ℝ):T)=roots k (α:T) j from rfl,root_character];simp
def combined (α:ℝ) (a:ℂ):ℂ:=fugacity (angle α)*fugacity a
theorem equal_mode (k:ℕ) (α:ℝ) (a b c ω:ℂ) (j:ℕ):
    four 0 flux (flavors a a b c) (angle (α+j/(k:ℝ))) ω=
      combined α a*unitRoot k^j/(1-combined α a*unitRoot k^j)^2:=by
  rw [two_lines,←pow_two,weight,div_pow,half_squared,f_add,fug_shift];unfold combined;ring
theorem distinct_mode (k:ℕ) (α:ℝ) (a b c d ω:ℂ) (j:ℕ):
    four 0 flux (flavors a b c d) (angle (α+j/(k:ℝ))) ω=
      (fugacity (angle α)*half a*half b)*
        (unitRoot k^j/((1-combined α a*unitRoot k^j)*(1-combined α b*unitRoot k^j))):=by
  rw [two_lines,weight,weight,div_mul_div_comm,half_add,half_add,f_add,f_add]
  rw [show ∀x a b:ℂ,x*a*(x*b)=x^2*a*b by intros;ring,half_squared,fug_shift];unfold combined;ring
theorem equal_index (k:ℕ) [NeZero k] (α:ℝ) {a b c ω:ℂ} (h:contour flux (flavors a a b c) ω)
    (hy:(combined α a)^k≠1) (D:ℕ→Finset ℤ) (hD:∀M,0∈D M):
    Tendsto (fun M=>rawProject k M (α:T) (D M) (fun d=>hol d flux_ok h)) atTop
      (𝓝 ((k:ℂ)*(combined α a)^k/(1-(combined α a)^k)^2)):=by
  have E:=index k α flux_ok h D hD
  simp_rw [equal_mode] at E
  rwa [←degenerate k hy]
theorem distinct_index (k:ℕ) [NeZero k] (α:ℝ) {a b c d ω:ℂ} (h:contour flux (flavors a b c d) ω)
    (hu:(combined α a)^k≠1) (hv:(combined α b)^k≠1) (ne:combined α a≠combined α b)
    (D:ℕ→Finset ℤ) (hD:∀M,0∈D M):
    Tendsto (fun M=>rawProject k M (α:T) (D M) (fun d=>hol d flux_ok h)) atTop
      (𝓝 ((fugacity (angle α)*half a*half b)*(((1-(combined α a)^k)⁻¹-(1-(combined α b)^k)⁻¹)/(combined α a-combined α b)))):=by
  have E:=index k α flux_ok h D hD
  simp_rw [distinct_mode] at E;rw [←Finset.mul_sum,mul_left_comm] at E
  rwa [←distinct k hu hv ne]
theorem expansion (k:ℕ) [NeZero k] (α:ℝ) (a:ℂ) (h:‖combined α a‖<1):
    HasSum (fun n:ℕ=>((k*n:ℕ):ℂ)*(combined α a)^(k*n)) ((k:ℂ)*(combined α a)^k/(1-(combined α a)^k)^2):=by
  have nz:(combined α a)^k≠1:=by
    intro e;have le:‖(combined α a)^k‖<1:=by rw [norm_pow];exact pow_lt_one₀ (norm_nonneg _) h (NeZero.ne k)
    simpa [e] using le
  simpa only [degenerate k nz] using RankOneBFMolien.series k h
/-- The integer multiplicity kℓ is exactly the count of monomials
with two nonnegative exponents and total degree kℓ−1. -/
abbrev Pairs (N:ℕ):= {p:Fin N×Fin N // p.1.val+p.2.val+1=N}
theorem pairs_count (N:ℕ):Fintype.card (Pairs N)=N:=by
  let e:Fin N≃Pairs N:={
    toFun:=fun i=>⟨(i,Fin.rev i),by change i.val+(N-(i.val+1))+1=N;have:=i.isLt;omega⟩
    invFun:=fun p=>p.val.1
    left_inv:=fun _=>rfl
    right_inv:=by intro p;apply Subtype.ext;apply Prod.ext;rfl;apply Fin.ext;have h:=p.property;have:=p.val.1.isLt;simp only [Fin.val_rev];omega}
  rw [←Fintype.card_congr e,Fintype.card_fin]
end AdS4CFT3.RankOneTwistedSector
#print axioms AdS4CFT3.RankOneTwistedSector.equal_index
#print axioms AdS4CFT3.RankOneTwistedSector.pairs_count
