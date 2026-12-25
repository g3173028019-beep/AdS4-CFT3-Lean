import AdS4CFT3.MellinEvenMixedMaster
/-! # Genuine triple pole and the even highest-log discontinuity for R|R⁴

The pole chart is z=1−s/2+n, so U^(s/2)=U^(n+1)exp(−z log U).
The two pieces of the ancillary [0040] even-pole source are kept separate:
a cubic digamma piece and the independently normalized ₃F₂ pole master.
The two external Gamma factors give a third-order pole; its log²/2
is obtained from the actual complex exponential Taylor remainder. -/
namespace AdS4CFT3.MellinEvenMixedLoop
open Real Filter Finset Set MellinOddMixedLoop MellinOddGravitySource
open MellinFlatPoleMaster MellinEvenMixedMaster MellinEvenKKR4Physical
open scoped Topology
noncomputable section
def J {K:Type*}[Field K](s:K):K:=315*s^3-3430*s^2+11720*s-12288
def HC {K:Type*}[Field K](s:K):K:= -256/105*(s-4)*(s-2)*J s
theorem dig_source (s:ℂ): -(s/2-1)*(8192*s-32768)*
    (5*s*(7*s*(9*s/2-49)/2+586)/2-1536)/210=HC s:=by unfold HC J;ring
theorem soft:HC (2:ℝ)=0 ∧ HC (4:ℝ)=0 ∧ poly (2:ℝ)=0 ∧ poly (4:ℝ)=0:=by norm_num [HC,J,poly]
def E (n:ℕ):ℝ:=2*n+2
def harm (Z:ℂ):ℂ:=Complex.digamma Z+eulerMascheroniConstant
def M (n:ℕ)(z:ℂ):ℂ:=HC ((E n:ℂ)-2*z)/(π:ℂ)^2*harm (z-n)+
    poly ((E n:ℂ)-2*z)/((π:ℂ)*(sqrt π:ℂ))*MellinEvenMixedMaster.source (z-n)
def coeff (n:ℕ):ℝ:=(-HC (E n)+2*poly (E n)*w n)/π^2
theorem hpole (n:ℕ):Tendsto (fun z:ℂ=>z*harm (z-n)) (𝓝[≠] 0) (𝓝 (-1)):=by
  have r:Tendsto (fun z:ℂ=>z-n) (𝓝[≠] 0) (𝓝[≠] (-(n:ℂ))):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · have c:ContinuousAt (fun z:ℂ=>z-n) 0:=by fun_prop
      simpa using c.continuousWithinAt.tendsto (s:={(0:ℂ)}ᶜ)
    · filter_upwards [self_mem_nhdsWithin] with z hz
      change z-n≠-(n:ℂ);intro e;exact (show z≠0 from hz) (by linear_combination e)
  have v:=(Scalar.Thermal.bf_digamma_residue n).comp r
  have id:Tendsto (fun z:ℂ=>z) (𝓝[≠] 0) (𝓝 0):=nhdsWithin_le_nhds
  have a:=v.add (id.mul_const (eulerMascheroniConstant:ℂ));dsimp only [Function.comp_apply] at a
  rw [zero_mul,add_zero] at a;apply a.congr';filter_upwards with z;unfold harm;ring
theorem castHC (x:ℝ):HC (x:ℂ)=((HC x:ℝ):ℂ):=by unfold HC J;push_cast;rfl
theorem hcont (s:ℂ):ContinuousAt (HC (K:=ℂ)) s:=by unfold HC J;fun_prop
theorem pole (n:ℕ):Tendsto (fun z:ℂ=>z*M n z) (𝓝[≠] 0) (𝓝 (coeff n:ℂ)):=by
  have hc:ContinuousAt (fun z:ℂ=>HC ((E n:ℂ)-2*z)/(π:ℂ)^2) 0:=by
    apply ContinuousAt.div_const;exact (hcont _).comp (by fun_prop)
  have pc:ContinuousAt (fun z:ℂ=>poly ((E n:ℂ)-2*z)/((π:ℂ)*(sqrt π:ℂ))) 0:=by
    apply ContinuousAt.div_const;exact (ca _).comp (by fun_prop)
  have g:=(hc.continuousWithinAt.tendsto (s:={(0:ℂ)}ᶜ)).mul (hpole n)
  have h:=(pc.continuousWithinAt.tendsto (s:={(0:ℂ)}ᶜ)).mul (MellinEvenMixedMaster.pole n)
  have v:=g.add h
  have d:HC (E n:ℂ)/(π:ℂ)^2*(-1)+poly (E n:ℂ)/((π:ℂ)*(sqrt π:ℂ))*(2/(sqrt π:ℂ)*(w n:ℂ))=(coeff n:ℂ):=by
    rw [castpoly,castHC];unfold coeff;push_cast
    have sq:=congrArg Complex.ofReal (sq_sqrt pi_nonneg);push_cast at sq
    field_simp [show (π:ℂ)≠0 by exact_mod_cast pi_ne_zero,show (sqrt π:ℂ)≠0 by exact_mod_cast (sqrt_pos.mpr pi_pos).ne']
    rw [sq] <;>ring
  simp only [mul_zero,sub_zero] at v;rw [d] at v;apply v.congr';filter_upwards with z;unfold M;ring
def radial (n:ℕ):ℝ:=coeff n/(n.factorial:ℝ)^2
theorem triple (n:ℕ)(reg:ℂ→ℂ)(hr:ContinuousAt reg 0):Tendsto
    (fun z:ℂ=>z^3*(M n z+reg z)*Complex.Gamma (z-n)^2) (𝓝[≠] 0) (𝓝 (radial n:ℂ)):=by
  have id:Tendsto (fun z:ℂ=>z) (𝓝[≠] 0) (𝓝 0):=nhdsWithin_le_nhds
  have g:=((pole n).add (id.mul (hr.continuousWithinAt.tendsto (s:={(0:ℂ)}ᶜ)))).mul ((MellinEvenKKPole.primary n).pow 2)
  have e:(coeff n:ℂ)*(MellinEvenKKPole.res n)^2=(radial n:ℂ):=by
    unfold radial MellinEvenKKPole.res;push_cast;rw [div_pow,pow_right_comm (-1:ℂ) n 2];norm_num;ring
  rw [zero_mul,add_zero,e] at g;apply g.congr';filter_upwards with z;ring
theorem exp_jet (L:ℂ):Tendsto (fun z:ℂ=>(Complex.exp (-z*L)-1+z*L)/z^2) (𝓝[≠] 0) (𝓝 (L^2/2)):=by
  by_cases nz:L=0
  · subst L;simp
  have f:ContinuousAt (fun z:ℂ=> -z*L) 0:=by fun_prop
  have h:=((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero).comp
    (show Tendsto (fun z:ℂ=> -z*L) (𝓝[≠] 0) (𝓝 0) by simpa using f.continuousWithinAt.tendsto (s:={(0:ℂ)}ᶜ))
  have v:=(h.mul_const (L^2)).add_const (L^2/2)
  rw [zero_mul,zero_add] at v;apply v.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  simp only [Function.comp_apply];norm_num [sum_range_succ,Nat.factorial]
  field_simp [nz,show z≠0 from hz] <;>ring
theorem highest_log (n:ℕ)(L:ℂ)(reg:ℂ→ℂ)(hr:ContinuousAt reg 0):Tendsto
    (fun z:ℂ=>z*(M n z+reg z)*Complex.Gamma (z-n)^2*(Complex.exp (-z*L)-1+z*L))
    (𝓝[≠] 0) (𝓝 ((radial n:ℂ)*L^2/2)):=by
  have v:=(triple n reg hr).mul (exp_jet L)
  rw [←mul_div_assoc] at v;apply v.congr';filter_upwards [self_mem_nhdsWithin] with z hz
  field_simp [show z≠0 from hz] <;>ring
theorem wfac (n:ℕ):2*w n=(n.factorial:ℝ)/(MellinTwistFourOPE.hf (n+1):ℝ):=by
  have hp (i:ℕ):0<(MellinTwistFourOPE.hf (i+1):ℝ):=by exact_mod_cast MellinEvenKKR4Sum.hp _
  induction n with
  | zero=>norm_num [w_zero,MellinTwistFourOPE.hf,Nat.doubleFactorial]
  | succ n ih=>
    rw [Nat.factorial_succ,MellinDescendantWeights.hf_succ (n+1)];push_cast
    have r:=w_rec n
    have z:2*w n*(MellinTwistFourOPE.hf (n+1):ℝ)=n.factorial:=(eq_div_iff (hp n).ne').1 ih
    field_simp [(hp n).ne',show (n:ℝ)+1+1/2≠0 by positivity]
    linear_combination (MellinTwistFourOPE.hf (n+1):ℝ)*r+((n:ℝ)+1)*z
def row (m:ℕ):ℝ:=3*C₄ 1/2*radial (m+2)
def physical (m n:ℕ):ℂ:=(row m:ℂ)*BarnesFirst.B (MellinEvenKKSource.line 0 (m+2) n)/(n.factorial:ℂ)
theorem measured (m n:ℕ):physical m n=((row m*MellinEvenKKSource.angular 0 (m+2) n:ℝ):ℂ):=by
  unfold physical;rw [mul_div_assoc,(MellinEvenKKSource.ang ..).2];push_cast;rfl
#print axioms highest_log
#print axioms measured
end
end AdS4CFT3.MellinEvenMixedLoop
