import AdS4CFT3.TwistedFlavorHandleLogRegulator
import AdS4CFT3.TwistedFlavorHandleRadialBudget
import AdS4CFT3.TwistedFlavorExpCloud
/-!
# N^(3/2) polylogarithmic upper bound for the original selected handle

A pointwise Weyl cutoff alone would lose an entire N² of pairs. Here the
quadratic logarithmic factor multiplies the previously proved, true
exponential two-point cloud of the finite Bethe vacuum. The missing
one-body pressure is supplied by the sign-valued phase test; all dressed
four-matter and gauge factors have their original normalization.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

theorem actual_cloud_uniform {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (h:Independent.allowed p η)
    (w:(n:ℕ)→Point n) (S:∀ n,State p (levelTime k hk) η (w n)) :
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,pairCloud (rpart (w n))/sizeScale n≤B := by
  obtain ⟨C,lim⟩:=bounded_cloud hk h (a:=1) (by norm_num) w S
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [lim] with n e
  apply le_trans _ ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
  have eq:pairCloud (rpart (w n))=∑i,∑j,Real.exp (-1*|rpart (w n) i-rpart (w n) j|) := by
    unfold pairCloud;rw [sum_comm];simp
  rw [eq];exact e

theorem original_disk_sum_upper {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η)
    (w:(n:ℕ)→Point n) (S:∀ n,State p (levelTime k hk) η (w n)) :
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,diskPairSum p (w n)/sizeScale n≤B*logProfile n := by
  obtain ⟨W,A,wp,_,a1,sep⟩ := genuine_weyl_clearance ha hb hk
  let μ:=chargeScale (weylScale k p) W A
  have cp:=weylScale_pos ha hb hk
  obtain ⟨C,cpos,reg⟩:=log_regulator cp wp a1
  obtain ⟨D,dp,cloud⟩:=actual_cloud_uniform hk hη w S
  refine ⟨C*D,mul_pos cpos dp,?_⟩
  filter_upwards [cloud,eventually_gt_atTop (0:ℕ)] with n nc hn
  have μp:0<μ n:=charge_scale_pos cp wp (zero_lt_one.trans_le a1) hn
  have B:=finite_cloud_upper hk (S n) μp (fun i j h=>sep hn (S n) i j h)
  have up:0≤diskUpper (μ n) := add_nonneg farConstant_pos.le (mul_nonneg (by positivity) (le_max_left ..))
  have E:=div_le_div_of_nonneg_right B (scale_pos hn).le
  rw [mul_div_assoc] at E
  apply E.trans ((mul_le_mul_of_nonneg_left nc up).trans _)
  have L:=mul_le_mul_of_nonneg_right (reg hn) dp.le
  change diskUpper (μ n)*D≤C*D*logProfile n
  linarith only [L]

theorem genuine_radius_uniform {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (hη:Independent.allowed p η) (w:(n:ℕ)→Point n) (S:∀ n,State p (levelTime k hk) η (w n)) :
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,(k:ℝ)*absoluteRadius (w n)/sizeScale n≤B := by
  let C:=2*μk (sortedD p η) (k:ℝ)/3
  let a:=testAmplitude p η
  have ap:0<a:=test_amplitude_pos hη
  have v:=genuine_flavor_limit hk hη w S
  have endp:C < abs C + 1:=by linarith [le_abs_self C]
  refine ⟨(|C|+1)/a,div_pos (by positivity) ap,?_⟩
  filter_upwards [v.eventually_lt_const endp,eventually_gt_atTop (0:ℕ)] with n upper hn
  have b: (k:ℝ)*a*absoluteRadius (w n)/sizeScale n≤|C|+1 :=
    (genuine_absolute_radius_budget hk hn hη (S n)).trans upper.le
  apply (le_div_iff₀ ap).mpr
  convert b using 1 <;> ring

theorem genuine_selected_handle_upper_rate {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η)
    (w:(n:ℕ)→Point n) (S:∀ n,State p (levelTime k hk) η (w n)) :
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,Real.log ‖physicalHandle k p η (w n)‖≤
      C*sizeScale n*logProfile n := by
  obtain ⟨B,bp,cloud⟩:=original_disk_sum_upper hk ha hb hη w S
  obtain ⟨D,dp,radius⟩:=genuine_radius_uniform hk hη w S
  have err:=genuine_short_handle_law hk ha hb hη w S
  refine ⟨1+D+2*B,by positivity,?_⟩
  filter_upwards [cloud,radius,err.eventually_lt_const zero_lt_one,eventually_gt_atTop (0:ℕ)] with n d r e hn
  have m:=self_force_bounded_by_pressure hk (S n)
  have sc:=scale_pos hn
  have p1:=logProfile_one hn
  have mx:=div_le_div_of_nonneg_right m sc.le
  rw [add_div] at mx
  rw [sub_div,add_div] at e
  have cp:=le_mul_of_one_le_right (show 0≤1+D by positivity) p1
  have budget:Real.log ‖physicalHandle k p η (w n)‖/sizeScale n≤(1+D+2*B)*logProfile n := by
    linarith only [d,r,e,mx,cp]
  apply ((div_le_iff₀ sc).mp budget).trans_eq;ring

#print axioms original_disk_sum_upper
#print axioms genuine_selected_handle_upper_rate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
