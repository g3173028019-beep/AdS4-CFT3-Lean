import AdS4CFT3.TwistedPolylog
import Mathlib.Analysis.Normed.Group.Tannery
/-! # From microscopic, separated Bethe modes to the local continuum interaction
The eigenvalue phase and density are sampled at t+εs (not frozen by definition).
Two independent dominated convergence theorems, first in the separation s
and then on all Fourier modes, justify the short-range replacement for
bounded continuous profiles. Applies for any ε_N→0, in particular 1/√N. -/
noncomputable section
namespace AdS4CFT3.Twisted
open MeasureTheory Filter Set
open scoped Topology
def shortMode (p:ℕ)(A:ℕ→ℝ→ℝ)(t a:ℝ)(n:ℕ)(s:ℝ):ℝ:=
  A n (t+a*s)/(n:ℝ)^p*Real.exp (-(n:ℝ)*s)
def shortInteraction (p:ℕ)(A:ℕ→ℝ→ℝ)(t a:ℝ):ℝ:=
  ∫s:ℝ in Ioi 0, ∑'n:ℕ,shortMode p A t a n s
private theorem boundInt {p:ℕ}(hp:0<p)(M:ℝ)(n:ℕ):
    IntegrableOn (dampTerm p (fun _=>M) n) (Ioi (0:ℝ)):=by
  cases n with
  | zero=>unfold dampTerm;simp [zero_pow hp.ne']
  | succ n=>exact (integrableOn_exp_mul_Ioi (show -((n+1:ℕ):ℝ)<0 by exact neg_lt_zero.mpr (by positivity)) 0).const_mul _
private theorem modeBound {p:ℕ}{A:ℕ→ℝ→ℝ}{M:ℝ}(hB:∀n s,|A n s|≤M)(n:ℕ)(t a s:ℝ):
    ‖shortMode p A t a n s‖≤dampTerm p (fun _=>M) n s:=by
  rw [Real.norm_eq_abs,shortMode,abs_mul,abs_div,abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _ :0≤(n:ℝ)) _)]
  unfold dampTerm;gcongr;exact hB _ _
private theorem modeCont {p:ℕ}{A:ℕ→ℝ→ℝ}(hA:∀n,Continuous (A n))(t a:ℝ)(n:ℕ):
    Continuous (shortMode p A t a n):=by unfold shortMode;fun_prop
private theorem modes (p:ℕ)(hp:0<p){A:ℕ→ℝ→ℝ}{M:ℝ}(hc:∀n,Continuous (A n))
    (hb:∀n s,|A n s|≤M)(t a:ℝ):
    (∀n,IntegrableOn (shortMode p A t a n) (Ioi (0:ℝ))) ∧
    (∀n,(∫s:ℝ in Ioi 0,‖shortMode p A t a n s‖)≤M/(n:ℝ)^(p+1)):=by
  have hm (n:ℕ):IntegrableOn (shortMode p A t a n) (Ioi (0:ℝ)):=
    (boundInt hp M n).mono' (modeCont hc t a n).aestronglyMeasurable (.of_forall (modeBound hb n t a))
  refine ⟨hm,fun n=>?_⟩
  rw [←term_value hp (fun _=>M) n]
  exact integral_mono (hm n).norm (boundInt hp M n) (modeBound hb n t a)
theorem short_interaction_limit {p:ℕ}(hp:0<p){A:ℕ→ℝ→ℝ}{M:ℝ}(hc:∀n,Continuous (A n))
    (hb:∀n s,|A n s|≤M)(t:ℝ){a:ℕ→ℝ}(ha:Tendsto a atTop (𝓝 0)):
    Tendsto (fun N=>shortInteraction p A t (a N)) atTop (𝓝 (∑'n:ℕ,A n t/(n:ℝ)^(p+1))):=by
  have hsum:Summable (fun n:ℕ=>M/(n:ℝ)^(p+1)):=by
    simpa only [div_eq_mul_inv,one_mul] using
      (Real.summable_one_div_nat_pow.mpr (show 1<p+1 by omega)).mul_left M
  have heq (a':ℝ):shortInteraction p A t a'=∑'n:ℕ,∫s:ℝ in Ioi 0,shortMode p A t a' n s:=by
    unfold shortInteraction
    obtain ⟨h1,h2⟩:=modes p hp hc hb t a'
    exact (integral_tsum_of_summable_integral_norm h1 (Summable.of_nonneg_of_le
      (fun _=>integral_nonneg fun _=>norm_nonneg _) h2 hsum)).symm
  simp_rw [heq]
  apply tendsto_tsum_of_dominated_convergence hsum
  · intro n
    rw [←term_value hp (fun j=>A j t) n]
    apply tendsto_integral_of_dominated_convergence (dampTerm p (fun _=>M) n)
      (fun N=>(modeCont hc t (a N) n).aestronglyMeasurable) (boundInt hp M n)
      (fun N=>.of_forall (modeBound hb n t (a N)))
    apply Filter.Eventually.of_forall;intro s
    have hw:Tendsto (fun N=>t+a N*s) atTop (𝓝 t):=by simpa using
      ((tendsto_const_nhds (x:=t)).add (ha.mul_const s))
    exact (((hc n).continuousAt.tendsto.comp hw).div_const _).mul_const _
  · apply Filter.Eventually.of_forall;intro N n
    exact (norm_integral_le_integral_norm _).trans ((modes p hp hc hb t (a N)).2 n)
def weightedWave (S:ℝ→ℝ)(f θ:ℝ→ℝ)(n:ℕ)(t:ℝ):ℝ:=f t*S (n*θ t)
private theorem waveC {S f θ:ℝ→ℝ}(hs:Continuous S)(hf:Continuous f)(hθ:Continuous θ)(n:ℕ):
    Continuous (weightedWave S f θ n):=by unfold weightedWave;fun_prop
private theorem waveB {S f θ:ℝ→ℝ}{M:ℝ}(hs:∀s,|S s|≤1)(hf:∀t,|f t|≤M):
    ∀n t,|weightedWave S f θ n t|≤M:=by
  intro n t;unfold weightedWave;rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hs _) (abs_nonneg _)).trans (by simpa using hf t)
theorem bethe_short_range {f θ:ℝ→ℝ}(hf:Continuous f)(hθ:Continuous θ){M:ℝ}(hM:∀t,|f t|≤M)
    (t:ℝ)(hl:0≤θ t)(hr:θ t≤2*Real.pi){a:ℕ→ℝ}(ha:Tendsto a atTop (𝓝 0)):
    Tendsto (fun N=>2*shortInteraction 2 (weightedWave Real.sin f θ) t (a N)) atTop
      (𝓝 (f t*g 1 Real.pi (θ t))) ∧
    Tendsto (fun N=>2*shortInteraction 1 (weightedWave Real.cos f θ) t (a N)) atTop
      (𝓝 (f t*gp 1 Real.pi (θ t))):=by
  have fact (p:ℕ)(S:ℝ→ℝ):
      (∑'n:ℕ,weightedWave S f θ n t/(n:ℝ)^(p+1))=f t*(∑'n:ℕ,S (n*θ t)/(n:ℝ)^(p+1)):=by
    rw [←tsum_mul_left];apply tsum_congr;intro n;unfold weightedWave;ring
  constructor
  · have h:=(short_interaction_limit (by norm_num:0<2) (waveC Real.continuous_sin hf hθ)
        (waveB Real.abs_sin_le_one hM) t ha).const_mul 2
    rw [fact,(tri_fourier hl hr).tsum_eq] at h;convert h using 1;ring
  · have h:=(short_interaction_limit (by norm_num:0<1) (waveC Real.continuous_cos hf hθ)
        (waveB Real.abs_cos_le_one hM) t ha).const_mul 2
    rw [fact,(di_fourier hl hr).tsum_eq] at h;convert h using 1;ring
#print axioms bethe_short_range
end AdS4CFT3.Twisted

