import AdS4CFT3.ThermalHairBaldBFZeroBalancedFinitePart
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The unit-radius BF Robin ratio tends to minus infinity at large growth

For each fixed coefficient index n the positive recurrence multiplier
tends to infinity as z→∞. Relative to the logarithmic coefficient K,
the first n weighted coefficients tend to zero. The finite part divided
by K consequently has an arbitrarily large negative harmonic-sum
contribution; 1/K tends to zero. This proves the unbounded lower
range needed for the complete real Robin threshold, without assuming
a digamma asymptotic or locating poles by numerical shooting.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
open Set Filter Real
open scoped Topology

theorem product_lower {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    (z+1)^2/8≤productPar lam z:=by
  dsimp [productPar];nlinarith [sq_nonneg z]

def indexBound (n : ℕ):ℝ:=8*((n:ℝ)+1)*((n:ℝ)+2)

theorem multiplier_lower {lam z : ℝ} (lp : 0<lam) (zp : 0≤z) (n : ℕ):
    (z+1)/indexBound n≤productPar lam z/((n+1:ℕ)*((n+1:ℕ)+cpar z)):=by
  have np:0<((n+1:ℕ):ℝ):=by positivity
  have den:0<((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+cpar z):=by
    unfold cpar;positivity
  have ip:0 < indexBound n:=by unfold indexBound;positivity
  have A:((n+1:ℕ):ℝ)*(((n+1:ℕ):ℝ)+cpar z)≤((n:ℝ)+1)*((n:ℝ)+2)*(z+1):=by
    dsimp [cpar];push_cast;nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) zp,
      mul_nonneg (sq_nonneg (n:ℝ)) zp]
  apply (div_le_div_iff₀ ip den).mpr
  have j:=mul_le_mul_of_nonneg_left A (show 0≤z+1 by linarith)
  have k:=mul_le_mul_of_nonneg_left (product_lower lp zp) ip.le
  dsimp [indexBound] at k ⊢
  push_cast at j ⊢
  nlinarith

theorem normalized_weight_bound {lam z : ℝ} (lp : 0<lam) (zp : 0≤z) (n : ℕ):
    weighted (cpar z) (productPar lam z) n/logCoefficient (cpar z) (productPar lam z)
      ≤ indexBound n/(z+1):=by
  let c:=cpar z;let q:=productPar lam z;let K:=logCoefficient c q
  have p:=physical_params lp zp
  have y:0<weighted c q n:=weighted_positive (by dsimp [c];linarith [p.1]) p.2 n
  have Kp:=logCoefficient_positive p.1 p.2
  have B:=coefficient_bound p.1 p.2 (n+1)
  rw [weighted] at B
  have e:weighted c q n*q/((n+1:ℕ)*((n+1:ℕ)+c))≤K:=by
    dsimp [K,c,q] at *;rw [mul_add, mul_one] at B
    rw [mul_div_assoc];linarith
  have j:weighted c q n*((z+1)/indexBound n)≤K:=by
    have a:=mul_le_mul_of_nonneg_left (multiplier_lower lp zp n) y.le
    have b':weighted c q n*(q/((n+1:ℕ)*((n+1:ℕ)+c)))≤K:=by rw [←mul_div_assoc];exact e
    exact a.trans b'
  apply (div_le_div_iff₀ Kp (show 0<z+1 by linarith)).mpr
  have a:0 < indexBound n:=by unfold indexBound;positivity
  have e':=mul_le_mul_of_nonneg_right j a.le
  field_simp [a.ne'] at e'
  nlinarith

theorem normalized_weight_tends_zero {lam : ℝ} (lp : 0<lam) (n : ℕ):
    Tendsto (fun z=>weighted (cpar z) (productPar lam z) n/logCoefficient (cpar z) (productPar lam z)) atTop (𝓝 0):=by
  have A:Tendsto (fun z : ℝ=>z+1) atTop atTop:=tendsto_atTop.mpr (fun b=>(eventually_ge_atTop b).mono (fun z h=>by linarith))
  have B:Tendsto (fun z : ℝ=>indexBound n/(z+1)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp A).const_mul (indexBound n)
  apply squeeze_zero' _ _ B
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z zp
    have p:=physical_params lp zp
    exact div_nonneg (weighted_positive (by linarith [p.1]) p.2 n).le (logCoefficient_positive p.1 p.2).le
  · exact (eventually_ge_atTop (0:ℝ)).mono (fun z zp=>normalized_weight_bound lp zp n)

theorem inverse_log_coefficient_zero {lam : ℝ} (lp : 0<lam):
    Tendsto (fun z=>(logCoefficient (cpar z) (productPar lam z))⁻¹) atTop (𝓝 0):=by
  have A:Tendsto (fun z : ℝ=>(z+1)) atTop atTop:=tendsto_atTop.mpr (fun b=>(eventually_ge_atTop b).mono (fun z h=>by linarith))
  have B:Tendsto (fun z : ℝ=>8/(z+1)) atTop (𝓝 0):=by
    simpa only [Function.comp_def,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp A).const_mul (8:ℝ)
  apply squeeze_zero' _ _ B
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z zp
    have p:=physical_params lp zp
    exact inv_nonneg.mpr (logCoefficient_positive p.1 p.2).le
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with z zp
    have p:=physical_params lp zp
    have a:=coefficient_bound p.1 p.2 0
    dsimp [weighted] at a
    have q:=product_lower lp zp
    have C:0<cpar z:=by linarith [p.1]
    have k:(z+1)/8≤productPar lam z/cpar z:=by
      apply (le_div_iff₀ C).mpr;dsimp [cpar];nlinarith
    have e:=k.trans a
    have h:0<(z+1)/8:=by positivity
    exact (inv_le_inv₀ (logCoefficient_positive p.1 p.2) h).mpr e |>.trans_eq (by rw [inv_div])

def normalizedDeficit (lam z : ℝ) (n : ℕ):=
  (1-weighted (cpar z) (productPar lam z) n/logCoefficient (cpar z) (productPar lam z))/((n+1:ℕ):ℝ)

theorem harmonic_diverges : Tendsto (fun N : ℕ=>∑n∈Finset.range N,1/((n+1:ℕ):ℝ)) atTop atTop:=by
  apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _=>by positivity)).mp
  intro h
  exact Real.not_summable_one_div_natCast ((summable_nat_add_iff 1).mp h)

theorem normalized_deficit_summable {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    Summable (normalizedDeficit lam z):=by
  have p:=physical_params lp zp
  have kn:logCoefficient (cpar z) (productPar lam z)≠0:=(logCoefficient_positive p.1 p.2).ne'
  apply ((remainder_summable p.1 p.2).mul_left (-(logCoefficient (cpar z) (productPar lam z))⁻¹)).congr
  intro n;dsimp [normalizedDeficit,remainderCoeff];field_simp [kn] <;> ring

theorem normalized_deficit_nonnegative {lam z : ℝ} (lp : 0<lam) (zp : 0≤z) (n : ℕ):
    0≤normalizedDeficit lam z n:=by
  have p:=physical_params lp zp
  unfold normalizedDeficit
  apply div_nonneg _ (by positivity)
  exact sub_nonneg.mpr ((div_le_one (logCoefficient_positive p.1 p.2)).2 (coefficient_bound p.1 p.2 n))

theorem normalized_deficit_diverges {lam : ℝ} (lp : 0<lam):
    Tendsto (fun z=>∑'n : ℕ,normalizedDeficit lam z n) atTop atTop:=by
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨N,hN⟩:=((tendsto_atTop.mp harmonic_diverges (2*B))).exists
  have U:∀n∈Finset.range N,∀ᶠ z in atTop,weighted (cpar z) (productPar lam z) n/logCoefficient (cpar z) (productPar lam z)≤1/2:=by
    intro n hn
    exact (normalized_weight_tends_zero lp n).eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1/2))
  filter_upwards [eventually_ge_atTop (0:ℝ),(eventually_all_finset (Finset.range N)).mpr U] with z zp h
  have S:=normalized_deficit_summable lp zp
  calc B≤(1/2)*(∑n∈Finset.range N,1/((n+1:ℕ):ℝ)):=by linarith
    _=∑n∈Finset.range N,(1/2:ℝ)/((n+1:ℕ):ℝ):=by rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro n hn;ring
    _≤∑n∈Finset.range N,normalizedDeficit lam z n:=by
      apply Finset.sum_le_sum
      intro n hn;unfold normalizedDeficit
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [h n hn]
    _≤_:=S.sum_le_tsum _ (fun n _=>normalized_deficit_nonnegative lp zp n)

theorem growth_ratio_exact {lam z : ℝ} (lp : 0<lam) (zp : 0≤z):
    finiteCoefficient (cpar z) (productPar lam z)/logCoefficient (cpar z) (productPar lam z)=
      (logCoefficient (cpar z) (productPar lam z))⁻¹-(∑'n : ℕ,normalizedDeficit lam z n):=by
  have p:=physical_params lp zp
  have kn:logCoefficient (cpar z) (productPar lam z)≠0:=(logCoefficient_positive p.1 p.2).ne'
  have e:(∑'n : ℕ,normalizedDeficit lam z n)=-(logCoefficient (cpar z) (productPar lam z))⁻¹*
    (∑'n : ℕ,remainderCoeff (cpar z) (productPar lam z) n):=by
    rw [←tsum_mul_left];apply tsum_congr;intro n
    dsimp [normalizedDeficit,remainderCoeff];field_simp [kn] <;> ring
  rw [e];dsimp [finiteCoefficient];ring

theorem robin_ratio_tends_atBot {lam : ℝ} (lp : 0<lam) (μ : ℝ):
    Tendsto (fun z=>finiteCoefficient (cpar z) (productPar lam z)/(2*logCoefficient (cpar z) (productPar lam z))+log μ)
      atTop atBot:=by
  apply tendsto_atBot.mpr;intro b
  have A:∀ᶠ z in atTop,(logCoefficient (cpar z) (productPar lam z))⁻¹≤1:=
    (inverse_log_coefficient_zero lp).eventually (Iic_mem_nhds (by norm_num : (0:ℝ)<1))
  have B:=tendsto_atTop.mp (normalized_deficit_diverges lp) (1+2*log μ-2*b)
  filter_upwards [eventually_ge_atTop (0:ℝ),A,B] with z zp a b'
  have e:=growth_ratio_exact lp zp
  have j:finiteCoefficient (cpar z) (productPar lam z)/(2*logCoefficient (cpar z) (productPar lam z))=
      (1/2)*(finiteCoefficient (cpar z) (productPar lam z)/logCoefficient (cpar z) (productPar lam z)):=by
    ring
  rw [j,e];linarith

#print axioms normalized_weight_tends_zero
#print axioms normalized_deficit_diverges
#print axioms robin_ratio_tends_atBot
end AdS4CFT3.Scalar.Thermal.BF.ZeroBalanced
