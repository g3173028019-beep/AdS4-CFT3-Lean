import AdS4CFT3.RenyiMatrixSaddle
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
/-! # The independently evaluated localized ellipsoid functional of ABJM
Round convention of Herzog et al., (15)-(22), arXiv:1011.5487;
the classical/short-range ω and ω³ weights follow Nishioka (2.4)-(2.7).
No squashed-sphere free energy or gravity answer is assumed. -/
noncomputable section
namespace AdS4CFT3.Renyi
open Real Filter Set MeasureTheory
open scoped Topology
def ω(q:ℝ):=(sqrt q+(sqrt q)⁻¹)/2
lemma ω_pos {q:ℝ}(hq:0<q):0<ω q:=by unfold ω;positivity
lemma ω_sq {q:ℝ}(hq:0<q):ω q^2=(q+1)^2/(4*q):=by
  have hg:=sqrt_pos.mpr hq
  have he:sqrt q+(sqrt q)⁻¹=(q+1)/sqrt q:=by apply (eq_div_iff hg.ne').2;rw [add_mul,inv_mul_cancel₀ hg.ne',←sq,sq_sqrt hq.le]
  unfold ω;rw [he,div_pow,div_pow,sq_sqrt hq.le];ring
namespace Matrix
def width(k o:ℝ):=2*π*o/sqrt (2*k)
def scale(k o:ℝ):=o^2*π*sqrt (2*k)/2
def rho(k o:ℝ)(d:ℝ→ℝ)(x:ℝ):=d (x/width k o)/width k o
def phase(k o:ℝ)(v:ℝ→ℝ)(x:ℝ):=π/2*v (x/width k o)
def action(k o:ℝ)(ρ Y:ℝ→ℝ):=∫x:ℝ,(k*o/π)*x*ρ x*Y x+o^3*(ρ x)^2*(π^2-4*(Y x)^2)
lemma width_pos {k o:ℝ}(hk:0<k)(ho:0<o):0<width k o:=by unfold width;positivity
lemma scale_pos {k o:ℝ}(hk:0<k)(ho:0<o):0<scale k o:=by unfold scale;positivity
lemma jacobian {A:ℝ}(hA:0<A)(F:ℝ→ℝ):(∫x,F x)=∫s:ℝ,A*F (A*s):=by
  rw [integral_const_mul,Measure.integral_comp_mul_left,smul_eq_mul,abs_of_pos (inv_pos.mpr hA),←mul_assoc,mul_inv_cancel₀ hA.ne',one_mul]
lemma normalization {k o:ℝ}(hk:0<k)(ho:0<o)(d:ℝ→ℝ):(∫x,rho k o d x)=∫s,d s:=by
  rw [jacobian (width_pos hk ho)];apply integral_congr_ae;apply Eventually.of_forall;intro s
  unfold rho;field_simp [(width_pos hk ho).ne']
lemma weights {k o:ℝ}(hk:0<k)(ho:0<o):k*o*width k o/2=scale k o ∧ o^3*π^2/width k o=scale k o:=by
  have hp:0<sqrt (2*k):=by positivity
  have he:=sq_sqrt (show 0≤2*k by positivity)
  unfold width scale;constructor <;> field_simp [hp.ne',pi_ne_zero,ho.ne'] <;> nlinarith only [he,sq_sqrt (show 0≤k*2 by positivity)]
theorem chart {k o:ℝ}(hk:0<k)(ho:0<o)(d v:ℝ→ℝ):
    action k o (rho k o d) (phase k o v)=scale k o*∫s:ℝ,localAction s (d s) (v s):=by
  have hA:=width_pos hk ho;have hw:=weights hk ho
  unfold action;rw [jacobian hA,←integral_const_mul]
  apply integral_congr_ae;apply Eventually.of_forall;intro s
  dsimp only;unfold rho phase;rw [mul_div_cancel_left₀ _ hA.ne']
  calc
    _ = (k*o*width k o/2)*(s*d s*v s)+(o^3*π^2/width k o)*((d s)^2*(1-(v s)^2)):=by field_simp [hA.ne',pi_ne_zero] <;> ring
    _ = _ := by rw [hw.1,hw.2];unfold localAction;ring
def value(k q:ℝ):=action k (ω q) (rho k (ω q) density) (phase k (ω q) clip)
theorem ellipsoid_value {k q:ℝ}(hk:0<k)(hq:0<q):
    value k q=(q+1)^2/(4*q)*(π*sqrt (2*k)/3):=by
  rw [value,chart hk (ω_pos hq)];change scale k (ω q)*(∫s:ℝ,energy s)=_
  rw [seed_energy,scale,ω_sq hq];ring
theorem ellipsoid_saddle {k q:ℝ}(hk:0<k)(hq:0<q)(d v:ℝ→ℝ)(hd:∀s,0≤d s)(hi:Integrable d)(hm:(∫s,d s)=1)
    (iv:Integrable (fun s=>localAction s (density s) (v s)))(id:Integrable (fun s=>localAction s (d s) (clip s))):
    action k (ω q) (rho k (ω q) density) (phase k (ω q) v)≤value k q ∧
      value k q≤action k (ω q) (rho k (ω q) d) (phase k (ω q) clip):=by
  have h:=global_saddle d v hd hi hm iv id
  unfold value;rw [chart hk (ω_pos hq),chart hk (ω_pos hq),chart hk (ω_pos hq)]
  change _≤scale k (ω q)*(∫s:ℝ,energy s) ∧ scale k (ω q)*(∫s:ℝ,energy s)≤_
  rw [seed_energy];exact ⟨mul_le_mul_of_nonneg_left h.1 (scale_pos hk (ω_pos hq)).le,mul_le_mul_of_nonneg_left h.2 (scale_pos hk (ω_pos hq)).le⟩
end Matrix
end AdS4CFT3.Renyi
