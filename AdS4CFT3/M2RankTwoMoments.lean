import AdS4CFT3.M2PlanarTransfer
import AdS4CFT3.QuantumFreeEnergyLower
/-! # The genuinely integrated two-eigenvalue protected tr(X⁴) correlators
We use the rank-two, level-one mirror determinant and ordered null Wick propagator of Mezei–Pufu–Wang (arXiv:1703.08749 §6.1). No large-N or eigenvalue rigidity assumption. -/
namespace AdS4CFT3.M2RankTwoMoments
noncomputable section
open Set Filter MeasureTheory Real M2PlanarGraph
open scoped Topology BigOperators

def H (x : ℝ) := tanh (π*x)
lemma H_cont : Continuous H := by
  change Continuous (fun x:ℝ=> tanh (π*x));simp_rw [tanh_eq_sinh_div_cosh];exact (continuous_sinh.comp (continuous_const.mul continuous_id)).div
    (continuous_cosh.comp (continuous_const.mul continuous_id)) fun _=>(cosh_pos _).ne'
lemma H_bound (x : ℝ) : |H x|≤1 := (abs_tanh_lt_one _).le
lemma pit (x : ℝ) : H x ^ 2 + K x ^ 2 = 1 := by
  unfold H K;rw [tanh_eq_sinh_div_cosh];field_simp [(cosh_pos _).ne']
  nlinarith [cosh_sq_sub_sinh_sq (π*x)]
lemma H_deriv (x : ℝ) : HasDerivAt H (π*K x^2) x := by
  have d:=((hasDerivAt_id x).const_mul π)
  convert d.sinh.div d.cosh (cosh_pos _).ne' using 1
  · funext y;simp [H,tanh_eq_sinh_div_cosh]
  · simp only [id_eq,mul_one];unfold K;field_simp [(cosh_pos _).ne']
    nlinarith [cosh_sq_sub_sinh_sq (π*x)]
lemma K_deriv (x : ℝ) : HasDerivAt K (-π*H x*K x) x := by
  convert (((hasDerivAt_id x).const_mul π).cosh.inv (cosh_pos _).ne') using 1
  · rfl
  · simp only [id_eq,mul_one];unfold K H;rw [tanh_eq_sinh_div_cosh]
    field_simp [(cosh_pos _).ne'] <;> ring
lemma pow_le_K (m : ℕ) (x : ℝ) : K x^(m+1)≤K x := by
  rw [pow_succ]; simpa using mul_le_mul_of_nonneg_right (pow_le_one₀ (K_pos _).le (K_le _) (n:=m)) (K_pos x).le
lemma pow_int (m : ℕ) : Integrable (fun x=>K x^(m+1)) :=
  K_int.mono' (K_cont.pow _).aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [norm_of_nonneg (pow_nonneg (K_pos _).le _)];exact pow_le_K m x)
lemma K_mass : (∫ x:ℝ,K x)=1 := by
  have e (x:ℝ):K x=2*QuantumGas.boltz ((2*π)*x) := by
    simp [K,QuantumGas.boltz,show 2*π*x/2=π*x by ring];ring
  simp_rw [e];rw [integral_const_mul,Measure.integral_comp_mul_left,QuantumGas.integral_boltz,abs_of_pos (by positivity),smul_eq_mul];field_simp
lemma pow_deriv (m : ℕ) (x : ℝ) : HasDerivAt (fun u=>K u^(m+1)) (-(m+1:ℕ)*π*H x*K x^(m+1):ℝ) x := by
  convert (K_deriv x).pow (m+1) using 1;simp [pow_succ];ring
def tail (x : ℝ) := exp (-(π/2)*|x|)
lemma xK_bound (x : ℝ) : |x| *K x≤(4/π)*tail x := by
  let u:=π/2*|x|
  have hu : u≤exp u := (add_one_le_exp u).trans' (by linarith)
  have he : exp u * exp (-(π*|x|)) = tail x := by unfold tail;rw [←Real.exp_add];congr 1;dsimp [u];ring
  have hp:=mul_le_mul_of_nonneg_right hu (exp_pos (-(π*|x|))).le
  rw [he] at hp;dsimp [u] at hp
  have h:=mul_le_mul_of_nonneg_left (M2Nonplanar.K_tail x) (abs_nonneg x)
  field_simp; nlinarith [mul_le_mul_of_nonneg_left h pi_pos.le]
lemma tail_int : Integrable tail := QuantumGas.exp_abs_integrable_posRate (by positivity : 0<π/2)
lemma tail_limit {l:Filter ℝ} (h:Tendsto (fun x:ℝ=>|x|) l atTop) : Tendsto tail l (𝓝 0) := by
  change Tendsto (fun x:ℝ=>exp (-(π/2)*|x|)) l (𝓝 0)
  simpa only [Function.comp_def,neg_mul,←neg_mul] using tendsto_exp_neg_atTop_nhds_zero.comp (h.const_mul_atTop (by positivity : 0<π/2))


lemma abs_top : Tendsto (fun x:ℝ=>|x|) atTop atTop := tendsto_atTop_mono le_abs_self tendsto_id
lemma abs_bot : Tendsto (fun x:ℝ=>|x|) atBot atTop := tendsto_atTop_mono neg_le_abs tendsto_neg_atBot_atTop
lemma vanish {f:ℝ→ℝ} {c:ℝ} (hf:∀x,‖f x‖≤c*tail x) {l:Filter ℝ} (hl:Tendsto (fun x:ℝ=>|x|) l atTop) :
    Tendsto f l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tail_limit hl).const_mul c) (fun x=>norm_nonneg _) hf
lemma pow_H_bound (m:ℕ) (x:ℝ) : ‖K x^(m+1)*H x‖ ≤ 2*tail x := by
  rw [norm_mul,norm_of_nonneg (pow_nonneg (K_pos _).le _),Real.norm_eq_abs]
  calc
    _ ≤ K x := by simpa using (mul_le_mul (pow_le_K m x) (H_bound x) (abs_nonneg _) (K_pos x).le)
    _ ≤ _ := (M2Nonplanar.K_tail _).trans <| mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by have:=mul_nonneg pi_pos.le (abs_nonneg x);linarith)) (by norm_num)
lemma xpow_bound (m:ℕ) (x:ℝ) : ‖x*K x^(m+1)‖ ≤ (4/π)*tail x := by
  rw [norm_mul,Real.norm_eq_abs,norm_of_nonneg (pow_nonneg (K_pos _).le _)]
  exact (mul_le_mul_of_nonneg_left (pow_le_K m x) (abs_nonneg x)).trans (xK_bound _)
lemma xpowH_int (m:ℕ) : Integrable (fun x=> x*H x*K x^(m+1)) := by
  apply (tail_int.const_mul (4/π)).mono' ((continuous_id.mul H_cont).mul (K_cont.pow _)).aestronglyMeasurable
  apply ae_of_all;intro x
  change ‖x*H x*K x^(m+1)‖ ≤ _;rw [mul_right_comm,norm_mul]
  exact (by simpa using mul_le_mul (xpow_bound m x) (H_bound x) (abs_nonneg _) (mul_nonneg (by positivity) (exp_pos _).le : 0≤(4/π)*tail x))
def J (m:ℕ) := ∫x:ℝ,K x^m
/-- Integration by parts on the whole real line, rather than a table of spectral moments. -/
theorem odd_recurrence (m:ℕ) : ((m+2:ℕ):ℝ)*J (m+3)=((m+1:ℕ):ℝ)*J (m+1) := by
  let f:=fun x=>K x^(m+1)*H x
  have fd (x:ℝ):HasDerivAt f (π*(((m+2:ℕ):ℝ)*K x^(m+3)-((m+1:ℕ):ℝ)*K x^(m+1))) x := by
    convert (pow_deriv m x).mul (H_deriv x) using 1
    have hh:=pit x
    push_cast;rw [show m+3=(m+1)+2 by omega,pow_add]
    linear_combination (π*((m:ℝ)+1)*K x^(m+1))*hh
  have fi:=(((pow_int (m+2)).const_mul ((m+2:ℕ):ℝ)).sub ((pow_int m).const_mul ((m+1:ℕ):ℝ))).const_mul π
  have ih:=integral_of_hasDerivAt_of_tendsto fd fi (vanish (pow_H_bound m) abs_bot) (vanish (pow_H_bound m) abs_top)
  rw [integral_const_mul,integral_sub ((pow_int (m+2)).const_mul _) ((pow_int m).const_mul _),integral_const_mul,integral_const_mul,sub_self] at ih
  exact sub_eq_zero.mp ((mul_eq_zero.mp ih).resolve_left pi_ne_zero)
lemma moment_ibp (m:ℕ) : (∫ x:ℝ,x*H x*K x^(m+1))=J (m+1)/(((m+1:ℕ):ℝ)*π) := by
  let f:=fun x:ℝ=>x*K x^(m+1)
  have fd (x:ℝ):HasDerivAt f (K x^(m+1) - ((((m+1:ℕ):ℝ)*π) * (x*H x*K x^(m+1)))) x := by
    convert (hasDerivAt_id x).mul (pow_deriv m x) using 1
    · rfl
    · simp only [id_eq,one_mul];ring
  have fi:Integrable (fun x:ℝ=> K x^(m+1)-(((m+1:ℕ):ℝ)*π)*(x*H x*K x^(m+1))) := (pow_int m).sub ((xpowH_int m).const_mul _)
  have ih:=integral_of_hasDerivAt_of_tendsto fd fi (vanish (xpow_bound m) abs_bot) (vanish (xpow_bound m) abs_top)
  rw [integral_sub (pow_int m) ((xpowH_int m).const_mul _),integral_const_mul,sub_self] at ih
  apply (eq_div_iff (by positivity)).2;unfold J;linarith


/-- The full positive mirror joint density, stripped only of its Weyl and one-loop constants. -/
def density (z:ℝ×ℝ) := K z.1*K z.2*H (z.1-z.2)^2
def integrand (j:ℕ) (z:ℝ×ℝ) := density z * K (z.1-z.2)^(2*j)
def moment (j:ℕ) := ∫ z:ℝ×ℝ,integrand j z
def multiplier (j:ℕ) (u:ℝ) := H u^2*K u^(2*j)
def sheared (j:ℕ) (z:ℝ×ℝ) := multiplier j z.1*(K (z.2+z.1)*K z.2)
lemma sheared_cont (j:ℕ) : Continuous (sheared j) := by
  unfold sheared multiplier;exact (((H_cont.comp continuous_fst).pow 2).mul ((K_cont.comp continuous_fst).pow _)).mul ((K_cont.comp (continuous_snd.add continuous_fst)).mul (K_cont.comp continuous_snd))
lemma sheared_nn (j:ℕ) (z:ℝ×ℝ) : 0≤sheared j z := by
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (K_pos _).le _)) (mul_nonneg (K_pos _).le (K_pos _).le)
lemma shear_slice (j:ℕ) (u:ℝ) : (∫ y:ℝ,sheared j (u,y))=multiplier j u*K2 u := by
  have e (y:ℝ):sheared j (u,y)=multiplier j u*((fun t:ℝ=>K t*K (t-u)) (y+u)) := by simp [sheared]
  calc
    _ = ∫ y:ℝ,multiplier j u*((fun t:ℝ=>K t*K (t-u)) (y+u)) := integral_congr_ae (ae_of_all _ e)
    _ = multiplier j u*(∫ y:ℝ,((fun t:ℝ=>K t*K (t-u)) (y+u))) := integral_const_mul _ _
    _ = _ := congrArg (fun v=>multiplier j u*v) (integral_add_right_eq_self (fun t:ℝ=>K t*K (t-u)) u)
lemma shear_id (j:ℕ) (u:ℝ) : multiplier j u*K2 u=2*(u*H u*K u^(2*j+1)) := by
  by_cases hz:u=0
  · simp [hz,multiplier,H]
  rw [convolution hz];unfold multiplier H K;rw [tanh_eq_sinh_div_cosh,pow_succ]
  have hs : sinh (π*u)≠0 := by simpa using mul_ne_zero pi_ne_zero hz
  field_simp [hs,(cosh_pos _).ne'] <;> ring_nf <;> simp [(cosh_pos _).ne']
lemma shear_int (j:ℕ) : Integrable (sheared j) := by
  change Integrable _ ((volume:Measure ℝ).prod volume)
  refine (integrable_prod_iff (sheared_cont j).aestronglyMeasurable).2 ⟨ae_of_all _ (fun u=>?_),?_⟩
  · have h:=((K2_int u).comp_add_right u).const_mul (multiplier j u)
    simpa [sheared] using h
  · have e (u:ℝ): (∫ y:ℝ,‖sheared j (u,y)‖)=2*(u*H u*K u^(2*j+1)) := by
      simp_rw [norm_of_nonneg (sheared_nn _ _)]; exact (shear_slice j u).trans (shear_id j u)
    simpa only [e] using (xpowH_int (2*j)).const_mul 2
lemma original_eq (j:ℕ) (z:ℝ×ℝ) : integrand j z = sheared j (z.1-z.2,z.2) := by
  unfold integrand sheared density multiplier
  simp [add_comm z.2 (z.1-z.2)] <;> ring
lemma integrand_int (j:ℕ) : Integrable (integrand j) := by
  have h:=(measurePreserving_sub_prod (volume:Measure ℝ) volume).integrable_comp_of_integrable (shear_int j)
  exact h.congr (ae_of_all _ fun z=>(original_eq j z).symm)
/-- Exact gap moments of the *actual two-eigenvalue* measure. -/
theorem mirror_moment (j:ℕ) : moment j=2*J (2*j+1)/(((2*j+1:ℕ):ℝ)*π) := by
  let s:=fun z:ℝ×ℝ=>(z.1-z.2,z.2)
  have hm : MeasurePreserving s (volume:Measure (ℝ×ℝ)) volume := measurePreserving_sub_prod _ _
  have eqm : (∫ z:ℝ×ℝ,sheared j (s z)) = ∫ z:ℝ×ℝ,sheared j z := by
    have h:=integral_map hm.measurable.aemeasurable ((sheared_cont j).aestronglyMeasurable (μ:=Measure.map s volume))
    rw [hm.map_eq] at h;exact h.symm
  unfold moment;simp_rw [original_eq];rw [eqm];change (∫ z,sheared j z ∂(volume.prod volume))=_;rw [integral_prod _ (shear_int j)]
  simp_rw [shear_slice,shear_id];rw [integral_const_mul,moment_ibp];ring
lemma first_moments :
    moment 0=2/π ∧ moment 1=1/(3*π) ∧ moment 2=3/(20*π) ∧ moment 3=5/(56*π) := by
  have m1 : J 1=1 := by simpa [J] using K_mass
  have r1:=odd_recurrence 0;have r3:=odd_recurrence 2;have r5:=odd_recurrence 4
  norm_num at r1 r3 r5
  rw [m1] at r1
  have j3:J 3=1/2:=by linarith
  have j5:J 5=3/8:=by linarith
  have j7:J 7=5/16:=by linarith
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num [mirror_moment,m1,j3,j5,j7] <;> field_simp [pi_ne_zero] <;> ring
/-- Includes the rank-two Weyl factor 1/2!, two adjoint zero weights, and two fundamental factors. -/
theorem partition_two : (1/32:ℝ)*moment 0=1/(16*π) := by rw [first_moments.1];ring
#print axioms mirror_moment
#print axioms partition_two

end
end AdS4CFT3.M2RankTwoMoments
