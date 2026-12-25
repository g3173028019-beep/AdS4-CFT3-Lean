import AdS4CFT3.TwistedHomotopyKernels
/-! # Uniform radial kernel bounds and its genuine angular-wall barrier
The real logarithm cannot drive an eigenvalue to positive infinity unless
its angle approaches +π/4 (and likewise at the opposite endpoint). Its
diagonal term then diverges, while oppositely signed terms stay bounded. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Complex Set Filter
open scoped Topology
def cAngle:ℝ:=Real.sin (3*Real.pi/8)
def cap:ℝ:=Real.log (2/(1-cAngle))
private theorem crange:0≤cAngle ∧ cAngle<1:=by
  have p:=Real.pi_pos
  constructor
  · exact Real.sin_nonneg_of_mem_Icc ⟨by linarith,by linarith⟩
  · rw [←Real.sin_pi_div_two];exact Real.strictMonoOn_sin (by constructor <;>linarith) (by constructor <;>linarith) (by linarith)
theorem cap_nonneg:0≤cap:=by unfold cap;apply Real.log_nonneg;apply (le_div_iff₀ (sub_pos.mpr crange.2)).mpr;linarith [crange.1]
theorem A_cap {s a:ℝ}(ha:angle a)(h:a≤3*Real.pi/8):A s a≤cap:=by
  have p:=Real.pi_pos;have c:=crange
  have c1:Real.sin a≤cAngle:=Real.strictMonoOn_sin.monotoneOn ⟨ha.1.le,ha.2.le⟩ (by constructor <;>linarith) h
  have m:(-1:ℝ)<Real.sin a:=by
    rw [show (-1:ℝ)=Real.sin (-(Real.pi/2)) by rw [Real.sin_neg,Real.sin_pi_div_two]];apply Real.strictMonoOn_sin _ ⟨ha.1.le,ha.2.le⟩ ha.1;constructor <;>linarith
  have ch:=Real.one_le_cosh s
  have hn:0<Real.cosh s+Real.sin a:=by linarith
  have hd:0<Real.cosh s-Real.sin a:=by linarith [c.2]
  unfold A cap;apply Real.log_le_log (div_pos hn hd);apply (div_le_div_iff₀ hd (sub_pos.mpr c.2)).mpr
  nlinarith [mul_nonneg (show 0≤1+cAngle by linarith [c.1]) (sub_nonneg.mpr ch),
    mul_nonneg (show 0≤3-cAngle by linarith [c.2]) (sub_nonneg.mpr c1),sq_nonneg (1-cAngle)]
theorem A_floor {s a:ℝ}(ha:angle a)(h: -(3*Real.pi/8)≤a): -cap≤A s a:=by
  have e:=A_cap (s:=s) (a:=-a) (by unfold angle;constructor <;>linarith [ha.1,ha.2]) (by linarith)
  rw [A_odd] at e;linarith
theorem diagonal_diverges:Tendsto (fun p:ℝ=>A 0 (2*p)) (𝓝[<] (Real.pi/4)) atTop:=by
  have h:ContinuousAt (fun x:ℝ=>Real.sin (2*x)) (Real.pi/4):=by fun_prop
  have S:Tendsto (fun p:ℝ=>Real.sin (2*p)) (𝓝[<] (Real.pi/4)) (𝓝 1):=by
    have E:=h.continuousWithinAt.tendsto (s:=Set.Iio (Real.pi/4))
    simpa only [show 2*(Real.pi/4)=Real.pi/2 by ring,Real.sin_pi_div_two] using E
  have pos:∀ᶠ t:ℝ in 𝓝[<] (Real.pi/4),0<t:=mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (by positivity))
  have jt:Tendsto (fun t:ℝ=>1-Real.sin (2*t)) (𝓝[<] (Real.pi/4)) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr;constructor
    · have e:=(tendsto_const_nhds (x:=(1:ℝ))).sub S;simpa using e
    · filter_upwards [pos,self_mem_nhdsWithin] with t hp ht
      change 0<1-Real.sin (2*t);change t<Real.pi/4 at ht
      apply sub_pos.mpr;rw [←Real.sin_pi_div_two];apply Real.strictMonoOn_sin _ _ _ <;>first | (constructor <;> linarith [Real.pi_pos]) | linarith
  have num:Tendsto (fun t:ℝ=>1+Real.sin (2*t)) (𝓝[<] (Real.pi/4)) (𝓝 2):=by simpa only [show (1:ℝ)+1=2 by norm_num] using (tendsto_const_nhds (x:=(1:ℝ))).add S
  have U:=num.pos_mul_atTop (by norm_num:0<(2:ℝ)) (tendsto_inv_nhdsGT_zero.comp jt)
  simpa [A,Real.cosh_zero,div_eq_mul_inv,Function.comp_def] using Real.tendsto_log_atTop.comp U
#print axioms diagonal_diverges
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
