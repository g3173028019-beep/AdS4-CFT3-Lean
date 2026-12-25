import AdS4CFT3.TwistedFlavorVanishingGramSlack
import AdS4CFT3.TwistedFlavorHandleLogRegulator
/-!
# Uniform linear two-particle census down to a power of rank

On the genuine split-flavor solution, the normalized number of pairs in
a microscopic interval of radius r is O(r), simultaneously down to
r=N^(-1/30). This is a bound on all pair *counts*, not the stronger
and unnecessary statement that individual radial gaps have a power floor.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology

def coreRadius (N:ℕ) : ℝ := (N:ℝ)^(-(1/30:ℝ))

theorem core_radius_pos {N:ℕ} (hn:0<N) : 0<coreRadius N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hn) _

theorem core_radius_vanish : Tendsto coreRadius atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop (by norm_num : 0<(1/30:ℝ))).comp tendsto_natCast_atTop_atTop

theorem core_radius_cube {N:ℕ} (hn:0<N) :
    (N:ℝ)^(1/10:ℝ)*(coreRadius N)^3=1 := by
  have n:0<(N:ℝ):=by exact_mod_cast hn
  unfold coreRadius
  rw [←Real.rpow_mul_natCast n.le,←Real.rpow_add n]
  norm_num

theorem core_radius_log_vanish :
    Tendsto (fun N:ℕ=>logProfile N*coreRadius N) atTop (𝓝 0) := by
  let a:ℝ:=1/60
  have ap:0<a:=by norm_num [a]
  have y:= (tendsto_rpow_neg_atTop ap).comp tendsto_natCast_atTop_atTop
  have z:= (isLittleO_log_rpow_atTop ap).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have z' : Tendsto (fun N:ℕ=>log (N:ℝ)*(N:ℝ)^(-a)) atTop (𝓝 0) := by
    apply z.congr; intro N
    simp only [Function.comp_apply,Real.rpow_neg (Nat.cast_nonneg N),div_eq_mul_inv]
  have zz := (y.add z').pow 2
  simp only [add_zero,zero_pow (by decide:2≠0)] at zz
  apply zz.congr
  intro N
  dsimp only [Function.comp_apply,Pi.add_apply]
  change ((N:ℝ)^(-a)+log (N:ℝ)*(N:ℝ)^(-a))^2=(1+log (N:ℝ))^2*coreRadius N
  rw [show (N:ℝ)^(-a)+log (N:ℝ)*(N:ℝ)^(-a)=(1+log (N:ℝ))*(N:ℝ)^(-a) by ring, mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  congr 1
  unfold coreRadius; norm_num [a]

/-- There is one constant for all ranks, all actual roots and all
microscopic windows above the shrinking power-scale core. -/
theorem true_mesoscopic_census {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (h:Independent.allowed p η) :
    ∃ B:ℝ,0<B ∧ ∀ᶠ N:ℕ in atTop,∀w:Point N,Baryonic.State p (levelTime k hk) η w →
      ∀ r:ℝ,coreRadius N≤r → 2*r≤1 → crowdMass w r≤B*r := by
  let D:=sortedD p η; let K:=gramRate p 1
  let C:=1+|quantitativeGridCap D k|
  let U:=(2*μk D k/3+1)/(2*V p 3 η)
  have kp:0<(k:ℝ):=by exact_mod_cast hk
  have μp:0≤μk D k:=mul_nonneg (sqrt_nonneg _) (price_pos (sorted_pos h)).le
  have den:0<2*V p 3 η:=mul_pos (by norm_num) (V_positive h 3)
  have up:0<U:=div_pos (by linarith) den
  have cp:0<C:=by dsimp [C];positivity
  have k0:0<K:=gramRate_pos ha hb 1
  refine ⟨(16/3:ℝ)*U+4*C/K,by positivity,?_⟩
  filter_upwards [adaptive_mesh_bounds,eventually_gt_atTop (0:ℕ),genuine_limsup hk h (show 0<(1:ℝ) by norm_num)] with N m hn vu
  intro w S r cr r1
  let M:=adaptiveMesh N
  have m3 : 3≤M:=m.1
  have hm : 0<M := by omega
  have mp : 0<(M:ℝ):=by exact_mod_cast hm
  have rp:= (core_radius_pos hn).trans_le cr
  have E:=physical_small_pair_budget ha hb hk hm hn h S
    (show (3:ℝ)≤(M:ℝ) by exact_mod_cast m3) rp r1
  have A:=growing_mesh_slack hk hm hn h S m.2.1
  have Cbound:(M:ℝ)*gramSlack k p η w M (M:ℝ)≤C:=
    A.trans (by dsimp [C,D];linarith only [le_abs_self (quantitativeGridCap (sortedD p η) k)])
  have r3:=pow_le_pow_left₀ (core_radius_pos hn).le cr 3
  have factor:1≤2*(M:ℝ)*r^3:=by
    rw [←core_radius_cube hn]
    exact mul_le_mul m.2.2 r3 (pow_nonneg (core_radius_pos hn).le 3) (by positivity)
  have bound : gramSlack k p η w M (M:ℝ) ≤ 2*C*r^3 := by
    apply le_of_mul_le_mul_left (a:=(M:ℝ)) _ mp
    have v:=mul_le_mul_of_nonneg_left factor cp.le
    linarith only [Cbound,v]
  have tail:2*gramSlack k p η w M (M:ℝ)/(K*r^2)≤(4*C/K)*r := by
    rw [div_le_iff₀ (mul_pos k0 (sq_pos_of_pos rp))]
    have id:(4*C/K*r)*(K*r^2)=4*C*r^3:=by field_simp
    rw [id];linarith
  have coeff:=div_le_div_of_nonneg_right (vu w S) den.le
  change vacuumValue k p η w/(2*V p 3 η)≤U at coeff
  have good:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left coeff
    (show 0≤(16/3:ℝ) by norm_num)) rp.le
  linarith only [E,tail,good]

#print axioms true_mesoscopic_census
#print axioms core_radius_log_vanish
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
