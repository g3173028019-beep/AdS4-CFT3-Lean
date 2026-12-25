import AdS4CFT3.MellinOddMixedOptical
import AdS4CFT3.MellinFlatHyper
import AdS4CFT3.ThermalBFLaurent
/-! # True simple poles of the additional even Einstein×R⁴ hypergeometric master

The odd Gamma-ratio alone cannot be analytically continued to the even
log² data. The regularized ₃F₂ and digamma component have their own
simple poles. This module proves the local pole of the actual convergent
Mittag–Leffler continuation and its normalization against the defining
Euclidean hypergeometric series. -/
namespace AdS4CFT3.MellinEvenMixedMaster
open Real ComplexConjugate Filter Finset Set MellinFlatPoleMaster
open scoped Topology
noncomputable section
theorem anti:Antitone w:=by
  apply antitone_nat_of_succ_le
  intro m;have e:=w_rec m
  nlinarith only [e,w_pos (m+1),Nat.cast_nonneg (α:=ℝ) m,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (w_pos (m+1))]
def t (Z:ℂ)(m:ℕ):ℂ:=(w m:ℂ)/(Z+(m:ℂ))
def source (Z:ℂ):ℂ:=(2/(sqrt π:ℂ))*∑'m,t Z m
theorem euclidean {X:ℝ}(h:0≤X):source ((1+X:ℝ):ℂ)=
    ((Gamma (1+X)/(Gamma (3/2)*Gamma (2+X))*(2*(1+X))*
      (∑'m,MellinFlatHyper.pFqTerm X m):ℝ):ℂ):=by
  rw [(MellinFlatHyper.exact_series h).tsum_eq,MellinFlatHyper.regularized h]
  have e (m:ℕ):t ((1+X:ℝ):ℂ) m=2*((term X m:ℝ):ℂ):=by
    unfold t term;push_cast
    rw [show 1+(X:ℂ)+m=m+X+1 by ring];simp only [div_eq_mul_inv,mul_inv_rev];ring
  unfold source master;rw [show (fun m=>t ((1+X:ℝ):ℂ) m)=(fun m=>2*((term X m:ℝ):ℂ)) by funext m;exact e m,
    tsum_mul_left,←Complex.ofReal_tsum];push_cast;ring
def tail (n:ℕ)(z:ℂ)(m:ℕ):ℂ:=(w (m+(n+1)):ℂ)/(z+((m:ℂ)+1))
def dom (m:ℕ):ℝ:=4*term 0 m
theorem sm:Summable dom:=(MellinFlatReal.sums (X:=0) (by norm_num)).mul_left 4
theorem lower {z:ℂ}(hz:z∈Metric.ball 0 (1/2))(m:ℕ):(m+1:ℝ)/2≤‖z+((m:ℂ)+1)‖:=by
  have q:=norm_sub_norm_le ((m:ℂ)+1) (-z)
  rw [sub_neg_eq_add,add_comm ((m:ℂ)+1) z,norm_neg] at q
  have n:‖(m:ℂ)+1‖=(m:ℝ)+1:=by exact_mod_cast (show |(m:ℝ)+1|=(m:ℝ)+1 by rw [abs_of_pos (by positivity)])
  rw [n] at q;rw [Metric.mem_ball,dist_zero_right] at hz
  linarith [Nat.cast_nonneg (α:=ℝ) m]
theorem nz {z:ℂ}(hz:z∈Metric.ball 0 (1/2))(m:ℕ):z+((m:ℂ)+1)≠0:=by
  intro e;have b:=lower hz m;rw [e,norm_zero] at b;linarith [Nat.cast_nonneg (α:=ℝ) m]
theorem bound (n m:ℕ){z:ℂ}(hz:z∈Metric.ball 0 (1/2)):‖tail n z m‖≤dom m:=by
  rw [tail,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (w_pos _)]
  have h:=div_le_div_of_nonneg_left (w_pos (m+(n+1))) (by positivity:0<((m:ℝ)+1)/2) (lower hz m)
  apply le_trans h;unfold dom term
  have g:=anti (show m≤m+(n+1) by omega)
  field_simp [show (m:ℝ)+1≠0 by positivity] <;>nlinarith
theorem sumtail (n:ℕ){z:ℂ}(hz:z∈Metric.ball 0 (1/2)):Summable (tail n z):=
  Summable.of_norm_bounded sm (fun m=>bound n m hz)
theorem analytic (n:ℕ):DifferentiableAt ℂ (fun z=>∑'m,tail n z m) 0:=by
  have h:DifferentiableOn ℂ (fun z=>∑'m,tail n z m) (Metric.ball 0 (1/2)):=by
    apply Complex.differentiableOn_tsum_of_summable_norm sm _ Metric.isOpen_ball
    · exact fun m z h=>bound n m h
    · intro m z hz;unfold tail;fun_prop (disch:=exact nz hz m)
  exact h.differentiableAt (Metric.ball_mem_nhds _ (by norm_num))
theorem split (n:ℕ){z:ℂ}(hz:z∈Metric.ball 0 (1/2)): (∑'m,t (z-n) m)=
    (∑j∈range n,t (z-n) j)+(w n:ℂ)/z+∑'m,tail n z m:=by
  have row (m:ℕ):t (z-n) (m+(n+1))=tail n z m:=by unfold t tail;push_cast;rw [show z-n+(m+(n+1))=z+(m+1) by ring]
  have h:Summable (fun m=>t (z-n) (m+(n+1))):=by simpa only [row] using sumtail n hz
  have h':Summable (t (z-n)):=(summable_nat_add_iff (k:=n+1)).1 h
  rw [←h'.sum_add_tsum_nat_add (n+1),sum_range_succ]
  have e:t (z-n) n=(w n:ℂ)/z:=by unfold t;rw [sub_add_cancel]
  rw [e];congr 1;exact tsum_congr row
theorem pole (n:ℕ):Tendsto (fun z:ℂ=>z*source (z-n)) (𝓝[≠] 0) (𝓝 ((2/(sqrt π:ℂ))*(w n:ℂ))):=by
  let A:ℂ→ℂ:=fun z=>(∑j∈range n,t (z-n) j)+∑'m,tail n z m
  have c:ContinuousAt A 0:=by
    apply ContinuousAt.add _ (analytic n).continuousAt
    apply DifferentiableAt.continuousAt (𝕜:=ℂ)
    apply DifferentiableAt.fun_sum;intro j hj;unfold t
    have nz:0-(n:ℂ)+(j:ℂ)≠0:=by
      intro e;have r:=congrArg Complex.re e;simp at r;have b:j<n:=mem_range.mp hj
      have v:(j:ℝ)<n:=by exact_mod_cast b
      linarith
    fun_prop (disch:=exact nz)
  have lim:Tendsto (fun z:ℂ=>z*A z) (𝓝[≠] 0) (𝓝 0):=by
    have e:Tendsto (fun z:ℂ=>z) (𝓝[≠] 0) (𝓝 0):=nhdsWithin_le_nhds
    have a:=e.mul (c.continuousWithinAt.tendsto (s:={(0:ℂ)}ᶜ))
    change Tendsto (fun z:ℂ=>z*A z) _ (𝓝 ((0:ℂ)*A 0)) at a;rw [zero_mul] at a;exact a
  have h:=((lim.add_const (w n:ℂ)).const_mul (2/(sqrt π:ℂ)))
  rw [zero_add] at h;apply h.congr'
  filter_upwards [self_mem_nhdsWithin,Filter.Eventually.filter_mono nhdsWithin_le_nhds
    (Metric.ball_mem_nhds (0:ℂ) (by norm_num:0<(1/2:ℝ)))] with z zn hz
  have nz:z≠0:=zn
  unfold source A;rw [split n hz];field_simp [nz] <;>ring
#print axioms euclidean
#print axioms pole
end
end AdS4CFT3.MellinEvenMixedMaster
