import AdS4CFT3.EdgeVirialRank
import AdS4CFT3.EdgeVirialOne
/-! # First interacting edge correction at every finite rank
The uniform estimates on overlapping edges are before taking the scale limit. -/
noncomputable section
namespace AdS4CFT3.MassGas.Edge.Virial
open AdS4CFT3.MassGas Oscillatory QuantumGas MeasureTheory Real Set Filter
open scoped Topology
lemma U_limit:Tendsto U atTop (𝓝 1):=by
  simpa only [one_shape] using (mass_limit (k:=1) (by decide) 1 0)
def defect (k n:ℕ)(a T:ℝ):=U T^n-J k n a T
lemma zero_defect (k:ℕ)(a T:ℝ):defect k 0 a T=0:=by
  have h:@shape 0 k a T=@sites 0 T:=by funext x;simp [shape,pairProd,sites]
  unfold defect J;rw [h,site_mass];simp
lemma one_defect (k:ℕ)(a T:ℝ):defect k 1 a T=0:=by simp [defect,J,one_shape]
lemma cut_square (k a:ℝ):Tendsto (fun T:ℝ=>T*cutoff k a T^2) atTop (𝓝 0):=by
  apply ((tendsto_const_nhds (x:=(k*(2*length a))^2)).div_atTop tendsto_id).congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT;unfold cutoff;simp only [id_eq];field_simp <;> ring
theorem rank_first {k:ℕ} (hk:0<k) (n:ℕ)(a:ℝ):
    Tendsto (fun T=>T*defect k (n+2) a T) atTop (𝓝 (pairs (n+2)*(k*length a))):=by
  let q:=pairs (n+2)
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  let S(T:ℝ):=q*U T^n*(T*lost k a T)
  have hS:Tendsto S atTop (𝓝 (q*(k*length a))):=by
    simpa only [one_pow,mul_one,S] using (((U_limit.pow n).const_mul q).mul (two_body_weight hk' a))
  have bound:Tendsto (fun T:ℝ=>(q^2*U T^n)*(T*cutoff k a T^2)) atTop (𝓝 0):=by
    simpa only [mul_zero] using (((U_limit.pow n).const_mul (q^2)).mul (cut_square k a))
  have he:Tendsto (fun T:ℝ=>S T-T*defect k (n+2) a T) atTop (𝓝 0):=by
    apply squeeze_zero' _ _ bound
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      have h:=mul_nonneg (show 0≤T by linarith) (sub_nonneg.mpr (rank_estimate hk n a hT).2.1)
      dsimp [S,q,defect];linarith only [h]
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with T hT
      have h:=mul_le_mul_of_nonneg_left (rank_estimate hk n a hT).2.2 (show 0≤T by linarith)
      dsimp [S,q,defect];linarith only [h]
  simpa only [sub_zero,sub_sub_cancel] using hS.sub he
lemma power_pairs (u:ℝ)(n:ℕ):Grand.power u (n+2)*pairs (n+2)=(u^2/2)*Grand.power u n:=by
  have h0:=Nat.add_choose_mul_factorial_mul_factorial n 2
  have h:(↑((n+2).choose 2):ℝ)*(↑n.factorial:ℝ)*2=↑((n+2).factorial):=by exact_mod_cast h0
  unfold Grand.power pairs;rw [pow_add]
  field_simp
  linear_combination u^n*u^2*h
def coeffLoss (k:ℕ) (a u T:ℝ)(n:ℕ):=Grand.power u (n+2)*(T*defect k (n+2) a T)
lemma coeff_limit {k:ℕ} (hk:0<k) (a u:ℝ)(n:ℕ):
    Tendsto (fun T=>coeffLoss k a u T n) atTop (𝓝 ((u^2/2*(k*length a))*Grand.power u n)):=by
  have h:Grand.power u (n+2)*(pairs (n+2)*(k*length a))=(u^2/2*(k*length a))*Grand.power u n:=by rw [←mul_assoc,power_pairs];ring
  rw [←h];exact (rank_first hk n a).const_mul _
lemma uniform_coeff {k:ℕ} (hk:0<k) (a:ℝ) {u:ℝ} (hu:0≤u):
    ∀ᶠ T:ℝ in atTop,∀n,‖coeffLoss k a u T n‖≤((k*length a+1)*u^2/2)*Grand.power (2*u) n:=by
  have hk':0<(k:ℝ):=by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (1:ℝ),U_limit.eventually_le_const (by norm_num:(1:ℝ)<2),
    (two_body_weight hk' a).eventually_le_const (lt_add_one _)] with T hT hU hL n
  have ht:0≤T:=by linarith
  have h:=rank_estimate hk n a hT
  have hp:0≤Grand.power u (n+2):=div_nonneg (pow_nonneg hu _) (by positivity)
  have hD:0≤defect k (n+2) a T:=h.1
  rw [coeffLoss,Real.norm_of_nonneg (mul_nonneg hp (mul_nonneg ht hD))]
  let q:=pairs (n+2)
  have hq:0≤q:=Nat.cast_nonneg _
  have hqU:0≤q*U T^n:=mul_nonneg hq (pow_nonneg (U_nonneg hT) _)
  calc
    _ ≤ Grand.power u (n+2)*(T*(q*U T^n*lost k a T)):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.2.1 ht) hp
    _ = (Grand.power u (n+2)*q)*(U T^n*(T*lost k a T)):=by ring
    _ ≤ (u^2/2*Grand.power u n)*((2:ℝ)^n*(k*length a+1)):=by
      dsimp [q];rw [power_pairs]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (div_nonneg (pow_nonneg hu _) (by positivity)))
      apply mul_le_mul (pow_le_pow_left₀ (U_nonneg hT) hU n) hL _ (by positivity)
      exact mul_nonneg ht (integral_nonneg fun _=>integral_nonneg fun _=>mul_nonneg (mul_nonneg (soft_bounds hT _).1 (soft_bounds hT _).1) (loss_bounds _ _).1)
    _ = _ := by unfold Grand.power;rw [mul_pow];ring
end AdS4CFT3.MassGas.Edge.Virial
