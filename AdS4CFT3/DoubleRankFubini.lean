import AdS4CFT3.DoubleRankChart
/-! # Absolute Fubini and uniform strip-independent rank-two domination
The phase is not thrown away in the answer; the exponential envelope is
used only to justify rearranging the two momenta. -/
noncomputable section
namespace AdS4CFT3.MassGas.Double
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma shape_bound (a s t:ℝ):0≤shape 1 a s t ∧
    shape 1 a s t≤2*exp (-(1/2:ℝ)*|s|)*exp (-(1/2:ℝ)*|t|):=by
  have hs:0<cosh s+cosh t:=by positivity
  have hc:0<cosh t^2+sinh a^2:=by positivity
  have he:sinh t^2/(cosh t^2+sinh a^2)≤1:=by
    apply (div_le_one hc).mpr;nlinarith [cosh_sq_sub_sinh_sq t,sq_nonneg (sinh a)]
  have h1:|s|+|t|≤|s+t|+|s-t|:=by
    have hS:=abs_add_le (s+t) (s-t);have hT:=abs_sub (s+t) (s-t)
    rw [show (s+t)+(s-t)=2*s by ring,abs_mul] at hS
    rw [show (s+t)-(s-t)=2*t by ring,abs_mul] at hT
    norm_num at hS hT;linarith
  simp only [shape,Nat.cast_one,div_one]
  refine ⟨by positivity,?_⟩
  calc _≤1/(cosh s+cosh t):=div_le_div_of_nonneg_right he hs.le
       _=2*(boltz (s+t)*boltz (s-t)):=by rw [Two.bprod];field_simp
       _≤2*(exp (-|s+t|/2)*exp (-|s-t|/2)):=mul_le_mul_of_nonneg_left (mul_le_mul (boltz_sandwich _).1 (boltz_sandwich _).1 (by unfold boltz;positivity) (exp_pos _).le) (by norm_num)
       _=2*exp (-|s+t|/2+ -|s-t|/2):=by rw [exp_add]
       _≤2*exp (-(1/2:ℝ)*|s|+ -(1/2:ℝ)*|t|):=mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [h1])) (by norm_num)
       _=_:=by rw [exp_add];ring
lemma shape_cont (a:ℝ):Continuous (fun z:ℝ×ℝ=>shape 1 a z.1 z.2):=by
  simp only [shape,Nat.cast_one,div_one]
  exact (((continuous_sinh.comp continuous_snd).pow 2).div (((continuous_cosh.comp continuous_snd).pow 2).add continuous_const)
     (fun z=>(add_pos_of_pos_of_nonneg (sq_pos_of_pos (cosh_pos z.2)) (sq_nonneg (sinh a))).ne')).div
       ((continuous_cosh.comp continuous_fst).add (continuous_cosh.comp continuous_snd))
       (fun z=>(add_pos (cosh_pos z.1) (cosh_pos z.2)).ne')
lemma envelope_int : Integrable (fun z:ℝ×ℝ=>(2*exp (-(1/2:ℝ)*|z.1|))*exp (-(1/2:ℝ)*|z.2|)) (volume.prod volume):=by
  have h:=exp_abs_integrable_posRate (show (0:ℝ)<1/2 by norm_num)
  exact (h.const_mul 2).mul_prod h
lemma shape_int (a p:ℝ):Integrable (fun z:ℝ×ℝ=>char p z.1*(shape 1 a z.1 z.2:ℂ)) (volume.prod volume):=by
  have hh:Continuous (fun z:ℝ×ℝ=>char p z.1):=by unfold char;fun_prop
  apply envelope_int.mono' (hh.mul (Complex.continuous_ofReal.comp (shape_cont a))).aestronglyMeasurable
  apply Eventually.of_forall;rintro ⟨s,t⟩
  change ‖char p s*(shape 1 a s t:ℂ)‖≤2*exp (-(1/2:ℝ)*|s|)*exp (-(1/2:ℝ)*|t|)
  rw [norm_mul,char_norm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (shape_bound a s t).1]
  exact (shape_bound a s t).2
end AdS4CFT3.MassGas.Double
