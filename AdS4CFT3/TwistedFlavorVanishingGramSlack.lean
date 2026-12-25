import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import AdS4CFT3.TwistedFlavorRecoveryRateBounds
import AdS4CFT3.TwistedFlavorMicroscopicCrowd
/-!
# An actual polynomial estimate for the microscopic four-flavor excess
The bounded cost below is uniform in every true saddle and in growing
meshes with M⁵≤√N. In particular bins can grow faster than all powers of
log N. This is needed before using the finite-rank logarithmic regulator.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent FlavorCertificate
open scoped Topology

def quantitativeGridCap (D : Charges) (k:ℝ) : ℝ :=
  let W:=gridWidth D k
  4*k*W*max D.c D.a+2*gridSensitivityCap D k+2*Vbound+
    8*Vbound/W^2+μk D k/(3*W)+120*Vbound*(exp 1+4)/W

theorem growing_mesh_slack {N M k : ℕ} {p:Region} {η:ℝ}
    (hk : 0<k) (hm : 0<M) (hn : 0<N) (h : Independent.allowed p η)
    {w : Point N} (S : Baryonic.State p (levelTime k hk) η w)
    (dom : (M:ℝ)^5≤sqrt N) :
    (M:ℝ)*gramSlack k p η w M (M:ℝ)≤quantitativeGridCap (sortedD p η) k := by
  let D:=sortedD p η; let m:ℝ:=M; let d:=sqrt N
  let W:=gridWidth D k; let cap:=max D.c D.a
  let Z:=gridSensitivityCap D k
  have H:=sorted_pos h; have ord:=sorted_order p η
  have kp : 0<(k:ℝ) := by exact_mod_cast hk
  have m1 : 1≤m := by change 1≤(M:ℝ);exact_mod_cast hm
  have mp : 0<m := zero_lt_one.trans_le m1
  have wp : 0<W := sub_pos.mpr (start_lt_stop H ord kp)
  have n : 0<(N:ℝ) := by exact_mod_cast hn
  have dp : 0<d := sqrt_pos.mpr n
  have nd : d^2=(N:ℝ) := sq_sqrt n.le
  have rt (a:ℕ) (h:a≤5) : m^a≤d := (pow_le_pow_right₀ m1 h).trans dom
  have md : m≤d := by simpa only [pow_one] using rt 1 (by decide)
  have d2 : m^4≤(N:ℝ) := by
    rw [←nd]
    calc m^4=(m^2)^2 := by ring
         _≤d^2 := pow_le_pow_left₀ (sq_nonneg _) (rt 2 (by decide)) _
  have z0 : 0≤Z := grid_cap_nonneg H ord kp
  have z := true_mesh_sensitivity_bound H ord kp hm
  have round : m*(((m+1)/(N:ℝ))*meshSensitivity D k M)≤2*Z := by
    have r0 : 0≤m*((m+1)/(N:ℝ)) := by positivity
    have e:=mul_le_mul_of_nonneg_left z r0
    have ratio : m*((m+1)/(N:ℝ))*m^2≤2 := by
      rw [show m*((m+1)/(N:ℝ))*m^2=((m+1)*m^3)/(N:ℝ) by ring,div_le_iff₀ n]
      have scaled := mul_le_mul_of_nonneg_right (show m+1≤2*m by linarith) (pow_nonneg mp.le 3)
      nlinarith only [d2,scaled]
    have r:=mul_le_mul_of_nonneg_right ratio z0
    change m*((m+1)/(N:ℝ))*meshSensitivity D k M≤m*((m+1)/(N:ℝ))*(m^2*Z) at e
    linarith only [e,r]
  have vp : 0≤2*Vbound := by positivity [Vbound_nonneg]
  have self : m*(2*Vbound/d)≤2*Vbound := by
    rw [show m*(2*Vbound/d)=2*Vbound*(m/d) by ring]
    exact mul_le_of_le_one_right vp ((div_le_one dp).mpr md)
  have cross := mul_le_mul_of_nonneg_right (recovery_cross_rate m1 wp dom) Vbound_nonneg
  have μp : 0≤μk D k := mul_nonneg (sqrt_nonneg _) (price_pos H).le
  have trunc : m*((m/d)/(W/m)*(μk D k/3))≤μk D k/(3*W) := by
    have id : m*((m/d)/(W/m)*(μk D k/3))=(m^3/d)*(μk D k/(3*W)) := by field_simp [mp.ne',dp.ne',wp.ne'] <;>ring
    rw [id]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one dp).mpr (rt 3 (by decide)))
  have tail:=recovery_stencil_rate m1 wp
  have va:=mul_le_mul_of_nonneg_left (genuine_finite_upper hk hm hn h S) mp.le
  have Wm : m*(W/m)=W := by field_simp
  have baseline := congrArg (fun x:ℝ=>(k:ℝ)*x*cap) Wm
  change m*vacuumValue k p η w≤m*(2*μk D k/3+3*(k:ℝ)*(W/m)*cap+
    ((m+1)/(N:ℝ)*meshSensitivity D k M+2*Vbound/d+
    d*(Vbound*exp (-(d*((W/m)/(m+1))))))) at va
  change m*(vacuumValue k p η w-2*μk D k/3+(k:ℝ)*(W/m)*cap+
    (m/d)/(W/m)*(μk D k/3)+m*(err m/(W/m)))≤
    4*(k:ℝ)*W*cap+2*Z+2*Vbound+8*Vbound/W^2+μk D k/(3*W)+120*Vbound*(exp 1+4)/W
  have ce : 8/W^2*Vbound=8*Vbound/W^2 := by ring
  rw [ce] at cross
  linear_combination va+round+self+cross+trunc+tail+4*baseline

/-- A genuinely growing integer mesh chosen with floor, not a diagonal
subsequence. The radius estimates below thus hold at every large rank. -/
def adaptiveMesh (N:ℕ) : ℕ := ⌊(N:ℝ)^(1/10:ℝ)⌋₊

theorem adaptive_mesh_bounds :
    ∀ᶠ N:ℕ in atTop, 3≤adaptiveMesh N ∧
      ((adaptiveMesh N:ℕ):ℝ)^5≤sqrt N ∧
      (N:ℝ)^(1/10:ℝ)≤2*(adaptiveMesh N:ℝ) := by
  have c : 0<(1/10:ℝ) := by norm_num
  have big := (tendsto_rpow_atTop c).comp tendsto_natCast_atTop_atTop
  filter_upwards [big.eventually_ge_atTop 4] with N q
  let y:ℝ:=(N:ℝ)^(1/10:ℝ)
  have yp : 0≤y := rpow_nonneg (Nat.cast_nonneg N) _
  change 4≤y at q
  have fm := Nat.floor_le yp
  have fn := Nat.lt_floor_add_one y
  have three : 3≤⌊y⌋₊ := (Nat.le_floor_iff yp).mpr (by norm_num;linarith)
  refine ⟨three,?_,?_⟩
  · change (↑⌊y⌋₊:ℝ)^5≤sqrt (N:ℝ)
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) fm (5:ℕ)).trans_eq
    dsimp [y];rw [←Real.rpow_mul_natCast (Nat.cast_nonneg N)]
    norm_num [Real.sqrt_eq_rpow,y]
  · change y≤2*(↑⌊y⌋₊:ℝ)
    have g:1≤(↑⌊y⌋₊:ℝ) := by exact_mod_cast (show 1≤⌊y⌋₊ by omega)
    linarith

#print axioms growing_mesh_slack
#print axioms adaptive_mesh_bounds
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
