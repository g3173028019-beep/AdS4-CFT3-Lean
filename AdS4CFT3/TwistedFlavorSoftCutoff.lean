import AdS4CFT3.TwistedFlavorEmpiricalMesh
/-! # A probability bound for discarding a soft core cutoff -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Set Finset MeasureTheory Filter
private theorem soft_point {f u B:ℝ}(bd:|f|≤B)(h:u∈Set.Icc 0 1):|f-f*u|≤B*(1-u):=by
  rw [show f-f*u=f*(1-u) by ring,abs_mul,abs_of_nonneg (sub_nonneg.mpr h.2)];exact mul_le_mul_of_nonneg_right bd (sub_nonneg.mpr h.2)
theorem empirical_soft {N:ℕ}(hn:0<N)(x:Fin N→ℝ)(f u:ℝ→ℝ){B:ℝ}(bd:∀t,|f t|≤B)(range:∀t,u t∈Set.Icc 0 1):
    |empirical x f-empirical x (fun t=>f t*u t)|≤B*(1-empirical x u):=by
  have nn:0<(N:ℝ):=by exact_mod_cast hn
  unfold empirical;rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos nn,div_le_iff₀ nn]
  have q:=sum_le_sum (s:=univ) (fun i _=>soft_point (bd (x i)) (range (x i)))
  apply (abs_sum_le_sum_abs ..).trans
  rw [←mul_sum,sum_sub_distrib] at q;simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at q
  exact q.trans_eq (by field_simp [nn.ne'])
theorem average_soft {D:Charges}(H:D.positive)(ho:D.ordered){k:ℝ}(hk:0<k){f u:ℝ→ℝ}(hf:Continuous f)(hu:Continuous u)
    {B:ℝ}(bd:∀t,|f t|≤B)(range:∀t,u t∈Set.Icc 0 1):
    |average D k f-average D k (fun t=>f t*u t)|≤B*(1-average D k u):=by
  let r:=rhoLevel D k;let g:=fun t=>f t*u t
  have R:Integrable r:=level_rho_int H ho hk;have rn(t:ℝ):0≤r t:=(level_point H hk t).density
  have ub(t:ℝ):|u t|≤1:=by rw [abs_of_nonneg (range t).1];exact (range t).2
  have gb(t:ℝ):|g t|≤B:=by dsimp [g];rw [abs_mul];exact (mul_le_mul_of_nonneg_left (ub t) (abs_nonneg _)).trans (by simpa using bd t)
  have F:Integrable (fun t=>f t*r t):=tested_int H ho hk hf bd
  have G:Integrable (fun t=>g t*r t):=tested_int H ho hk (hf.mul hu) gb
  have U:Integrable (fun t=>u t*r t):=tested_int H ho hk hu ub
  have I:Integrable (fun t=>B*(r t-u t*r t)):=(R.sub U).const_mul B
  have ab:=norm_integral_le_of_norm_le (f:=fun t=>f t*r t-g t*r t) I (ae_of_all volume (fun t=>by
    rw [Real.norm_eq_abs,←sub_mul,abs_mul,abs_of_nonneg (rn t)]
    exact (mul_le_mul_of_nonneg_right (soft_point (bd t) (range t)) (rn t)).trans_eq (by ring)))
  change |(∫t,f t*r t)-(∫t,g t*r t)|≤B*(1-∫t,u t*r t)
  rw [←integral_sub F G];rw [integral_const_mul,integral_sub R U] at ab
  have nrm:(∫t,r t)=1:=level_normalized H ho hk;rwa [nrm] at ab
#print axioms empirical_soft
#print axioms average_soft
end AdS4CFT3.Twisted.FlavorCertificate
