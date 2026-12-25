import AdS4CFT3.TwistedFlavorFourCurvature
import AdS4CFT3.TwistedRadialLogCosts
/-!
# O(N log N) escape budget for the original baryonic Bethe vacua

The archive's no-escape proof uses a qualitative tail radius for each
precision. The genuine convex-potential estimate supplies exponential
decay with a fixed coefficient. Choosing precision proportional to 1/N
then costs O(log N) per shell. Neither a spacing assumption nor any
continuum approximation is made. The same cap bounds each individual
diagonal radial force by O(N log N) at fixed level.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Filter Chamber Chamber.Homotopy Independent Baryonic
open scoped Topology

def tailStrength : ℝ := Real.exp 1*Vbound

def shellDistance (N : ℕ) (m : ℝ) : ℝ :=
  1+Real.log (1+2*tailStrength/m)+Real.log ((N:ℝ)+1)

def escapeRadius (N : ℕ) (C m : ℝ) : ℝ := (N:ℝ)*(C+shellDistance N m)

theorem strength_nonnegative : 0≤tailStrength :=
  mul_nonneg (Real.exp_pos _).le Vbound_nonneg

theorem shell_ge_one (N : ℕ) {m : ℝ} (hm : 0<m) : 1≤shellDistance N m := by
  have k := strength_nonnegative
  have first : 0≤Real.log (1+2*tailStrength/m) :=
    Real.log_nonneg (by have := div_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤2) k) hm.le; linarith)
  have second : 0≤Real.log ((N:ℝ)+1) := Real.log_nonneg (by linarith [Nat.cast_nonneg N (α:=ℝ)])
  unfold shellDistance
  linarith

theorem chosen_phase_tail (N : ℕ) {m : ℝ} (hm : 0<m) {p : Region} {q s : ℝ}
    (hq : Independent.allowed p q) (hs : shellDistance N m≤s) :
    Real.pi - phK p s q ≤ m/(2*((N:ℝ)+1)) := by
  let c := 1+2*tailStrength/m
  have K := strength_nonnegative
  have cp : 0<c := by dsimp [c];positivity
  have np : 0<(N:ℝ)+1 := by positivity
  have far := derived_tail hq ((shell_ge_one N hm).trans hs)
  change -(phK p s q-Real.pi) ≤ tailStrength*Real.exp (-s) at far
  have e : Real.exp (-(shellDistance N m)) =
      (Real.exp 1)⁻¹ * c⁻¹ * ((N:ℝ)+1)⁻¹ := by
    unfold shellDistance
    rw [Real.exp_neg,Real.exp_add,Real.exp_add,Real.exp_log cp,Real.exp_log np]
    simp [mul_inv_rev,c];ring
  have exp1 : (Real.exp 1)⁻¹ ≤ 1 := (inv_le_one₀ (Real.exp_pos _)).mpr (by simp)
  calc
    Real.pi-phK p s q ≤ tailStrength*Real.exp (-s) := by linarith only [far]
    _ ≤ tailStrength*Real.exp (-(shellDistance N m)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hs)) K
    _ ≤ tailStrength*(1*c⁻¹*((N:ℝ)+1)⁻¹) := by rw [e];gcongr
    _ ≤ _ := by
      dsimp [c]
      field_simp [cp.ne',np.ne',hm.ne']
      nlinarith only [hm,K]

theorem escapeRadius_nonnegative (N : ℕ) {C m : ℝ} (hC : 0≤C) (hm : 0<m) :
    0≤escapeRadius N C m := by
  unfold escapeRadius
  exact mul_nonneg (Nat.cast_nonneg _) (add_nonneg hC (zero_le_one.trans (shell_ge_one N hm)))

theorem radius_subleading {C m : ℝ} (hC : 0≤C) (hm : 0<m) :
    Tendsto (fun n : ℕ => escapeRadius n C m/AdS4CFT3.Twisted.RadialPinning.sizeScale n)
      atTop (𝓝 0) := by
  apply AdS4CFT3.Twisted.RadialPinning.cost_of_nlog_upper (escapeRadius · C m)
    (a:=C+1+Real.log (1+2*tailStrength/m)+Real.log 2) (b:=1)
    (Eventually.of_forall fun n=>escapeRadius_nonnegative n hC hm)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have n1 : 1≤(n:ℝ) := by exact_mod_cast hn
  have np : 0<(n:ℝ) := by linarith
  have le : Real.log ((n:ℝ)+1) ≤ Real.log 2+Real.log (n:ℝ) := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) np.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  dsimp only [escapeRadius,shellDistance]
  nlinarith only [mul_le_mul_of_nonneg_left le np.le]

theorem genuine_no_escape_cost {p : Region} {η : ℝ} (hη : Independent.allowed p η) :
    ∃ C m : ℝ, 0≤C ∧ 0<m ∧ ∀ {N : ℕ} {t : ℝ} {w : Point N},
      t∈Set.Icc 0 1 → State p t η w → ∀ i,|rpart w i|≤escapeRadius N C m := by
  let m := bandMargin p η η
  obtain ⟨hm,ml,mr⟩ := Baryonic.margin_on (A:=η) (B:=η) hη.1 hη.2
  obtain ⟨C,hC,up,lo⟩ := Baryonic.bandCaps hη.1 hη.2 le_rfl
  refine ⟨C,m,hC,hm,?_⟩
  intro N t w ht S
  let ε := m/(2*((N:ℝ)+1))
  have ep : 0<ε := div_pos hm (by positivity)
  have small : (N:ℝ)*ε<m := by
    dsimp [ε];rw [←mul_div_assoc,div_lt_iff₀ (by positivity : (0:ℝ)<2*((N:ℝ)+1))]
    nlinarith only [hm,mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) hm.le]
  have large (i : Fin N) :
      ((N:ℝ)*C<rpart w i → m≤apart w i-η/2) ∧ ((N:ℝ)*C< -rpart w i → m≤ -(apart w i-η/2)) := by
    have NC : 0≤(N:ℝ)*C := by positivity
    constructor
    · intro high;by_contra! bad
      have row (j : Fin N) : radK p (rpart w i-rpart w j) (apart w i+apart w j) ≤ C :=
        up (halfOk S i j) (by change _≤upper p-m; linarith [ml,(Baryonic.angles S j).2]) _
      have bound := sum_le_sum (s:=univ) (fun j _ => row j)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at bound
      rw [radialEq S i] at high
      linarith only [high,(mul_le_mul_of_nonneg_left bound ht.1).trans
        (mul_le_of_le_one_left NC ht.2)]
    · intro high;by_contra! bad
      have row (j : Fin N) : -C ≤ radK p (rpart w i-rpart w j) (apart w i+apart w j) :=
        lo (halfOk S i j) (by change lower p+m≤_;linarith [mr,(Baryonic.angles S j).1]) _
      have bound := sum_le_sum (s:=univ) (fun j _ => row j)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at bound
      rw [radialEq S i] at high
      nlinarith only [high,mul_le_mul_of_nonneg_left bound ht.1,mul_le_of_le_one_left NC ht.2]
  have row (i : Fin N) : apart w i-η/2+t*∑ j,splitEdge p w i j=0 := by
    unfold splitEdge
    rw [sum_add_distrib,←mul_sum,total_sign,mul_comm Real.pi]
    exact angleEq S i
  have anti (i j : Fin N) : splitEdge p w i j= -splitEdge p w j i := by
    have rev : signI i j= -signI j i := by unfold signI;ring
    unfold splitEdge
    rw [rev,add_comm (apart w j) (apart w i),←neg_sub (rpart w i) (rpart w j),phase_odd (halfOk S i j)]
    ring
  have tail (i j : Fin N) (d : shellDistance N m≤rpart w i-rpart w j) : -ε≤splitEdge p w i j := by
    have sb : -1≤signI i j := by unfold signI;split_ifs <;> norm_num
    have T := chosen_phase_tail N hm (halfOk S i j) d
    unfold splitEdge
    linarith only [T,mul_le_mul_of_nonneg_left sb Real.pi_pos.le]
  have d0 := zero_le_one.trans (shell_ge_one N hm)
  have U := one_sided_cap d0 hm ep.le small ht.1 ht.2 row anti (fun i=>(large i).1) tail
  have V := one_sided_cap (r:=fun i=> -rpart w i) (φ:=fun i=> -(apart w i-η/2))
    (f:=fun i j=> -splitEdge p w i j) d0 hm ep.le small ht.1 ht.2
    (fun i=>by rw [sum_neg_distrib];linear_combination -(row i)) (fun i j=>by linarith [anti i j])
    (fun i=>(large i).2) (fun i j h=>by rw [anti i j,neg_neg];exact tail j i (by linarith))
  intro i
  exact abs_le.mpr ⟨by dsimp [escapeRadius];linarith [V i],by dsimp [escapeRadius];linarith [U i]⟩

#print axioms genuine_no_escape_cost
#print axioms radius_subleading
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
