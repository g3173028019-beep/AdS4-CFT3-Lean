import AdS4CFT3.TwistedABJMPrincipalFiniteComponentRadius
/-! # Logarithmic radius pressure of the actual principal components

For a finite nonzero principal limit the component radius is
positive and both true exterior matter products are nonzero.
Taking the real log of the exact norm CS determinant gives
k (L-U) log r = U log |τ| + external upper log-pressure
minus external lower log-pressure. At nonzero imbalance,
the corresponding radius is determined by this actual
exterior pressure divided by the level times node imbalance.
This quantitative identity works for arbitrary rank and
collision multiplicities, not only reciprocal/equal-radius
chambers. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {J:Type*}[Fintype J][DecidableEq J]

def exteriorLowerLogPressure(Y:Flavors)(ξ η:J→ℂ)(L U:Finset J):ℝ:=
  ∑i∈L,∑j∈univ\U,Real.log ‖homogeneousLink Y (ξ i) (η j)‖
def exteriorUpperLogPressure(Y:Flavors)(ξ η:J→ℂ)(L U:Finset J):ℝ:=
  ∑j∈U,∑i∈univ\L,Real.log ‖homogeneousLink Y (ξ i) (η j)‖

theorem norm_log_finite_lower_exterior {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η):
    let L:=lowerComponent Y ξ η c
    let U:=upperComponent Y ξ η c
    Real.log ‖finiteHomogeneousLower Y ξ η L U‖=exteriorLowerLogPressure Y ξ η L U:=by
  dsimp only [finiteHomogeneousLower,exteriorLowerLogPressure]
  simp_rw [norm_prod]
  rw [Real.log_prod]
  · apply sum_congr rfl
    intro i hi
    exact Real.log_prod (fun j hj=>norm_ne_zero_iff.mpr (regular_link_nonzero ny (component_lower_exterior ny ξ η c hi hj)))
  · intro i hi
    exact prod_ne_zero_iff.mpr (fun j hj=>norm_ne_zero_iff.mpr (regular_link_nonzero ny (component_lower_exterior ny ξ η c hi hj)))

theorem norm_log_finite_upper_exterior {Y:Flavors}(ny:∀a,Y a≠0)(ξ η:J→ℂ)(c:Component Y ξ η):
    let L:=lowerComponent Y ξ η c
    let U:=upperComponent Y ξ η c
    Real.log ‖finiteHomogeneousUpper Y ξ η L U‖=exteriorUpperLogPressure Y ξ η L U:=by
  dsimp only [finiteHomogeneousUpper,exteriorUpperLogPressure]
  simp_rw [norm_prod]
  rw [Real.log_prod]
  · apply sum_congr rfl
    intro j hj
    exact Real.log_prod (fun i hi=>norm_ne_zero_iff.mpr (regular_link_nonzero ny (component_upper_exterior ny ξ η c hj hi)))
  · intro j hj
    exact prod_ne_zero_iff.mpr (fun i hi=>norm_ne_zero_iff.mpr (regular_link_nonzero ny (component_upper_exterior ny ξ η c hj hi)))

theorem positive_component_log_pressure
    {r a b t:ℝ}(nr:r≠0)(na:a≠0)(nb:b≠0)(nt:t≠0)
    (k l u:ℕ)(D:r^(k*l)*a=t^u*r^(k*u)*b):
    (k:ℝ)*((l:ℝ)-(u:ℝ))*Real.log r=(u:ℝ)*Real.log t+Real.log b-Real.log a:=by
  have E:=congrArg Real.log D
  rw [Real.log_mul (pow_ne_zero _ nr) na,
    Real.log_mul (mul_ne_zero (pow_ne_zero _ nt) (pow_ne_zero _ nr)) nb,
    Real.log_mul (pow_ne_zero _ nt) (pow_ne_zero _ nr),
    Real.log_pow,Real.log_pow,Real.log_pow] at E
  push_cast at E
  linear_combination E

theorem principal_finite_component_log_pressure
    (θ:Angles)(ξ η:J→ℂ)(c:Component (phaseFugacity θ) ξ η)
    (nx:∀i,ξ i≠0)(nz:∀j,η j≠0){τ:ℂ}(nt:τ≠0)(k:ℕ)
    (D:let Y:=phaseFugacity θ
      let L:=lowerComponent Y ξ η c
      let U:=upperComponent Y ξ η c
      (∏i∈L,(ξ i)^k)*finiteHomogeneousLower Y ξ η L U=
        τ^U.card*(∏j∈U,(η j)^k)*finiteHomogeneousUpper Y ξ η L U):
    let Y:=phaseFugacity θ
    let L:=lowerComponent Y ξ η c
    let U:=upperComponent Y ξ η c
    let r:=principalComponentRadius θ ξ η c
    (k:ℝ)*((L.card:ℝ)-(U.card:ℝ))*Real.log r=
      (U.card:ℝ)*Real.log ‖τ‖+exteriorUpperLogPressure Y ξ η L U-exteriorLowerLogPressure Y ξ η L U:=by
  dsimp only
  have G:=principal_component_norm_pressure_balance θ ξ η c k τ D
  have n:=actual_component_exterior_factors_nonzero (phaseFugacity_nonzero θ) ξ η c
  have E:=positive_component_log_pressure
    (ne_of_gt (principal_component_radius_pos θ ξ η nx nz c)) (norm_ne_zero_iff.mpr n.1) (norm_ne_zero_iff.mpr n.2)
    (norm_ne_zero_iff.mpr nt) k _ _ G
  rw [norm_log_finite_lower_exterior (phaseFugacity_nonzero θ) ξ η c,
      norm_log_finite_upper_exterior (phaseFugacity_nonzero θ) ξ η c] at E
  exact E

set_option maxHeartbeats 600000 in
theorem positive_component_radius_log_abs_bound
    {r a b t:ℝ}{k l u:ℕ}(hk:0<k)(hn:l≠u)
    (D:(k:ℝ)*((l:ℝ)-(u:ℝ))*Real.log r=(u:ℝ)*t+b-a):
    |Real.log r|≤((u:ℝ)*|t|+|a|+|b|)/((k:ℝ)*|(l:ℝ)-(u:ℝ)|):=by
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have G:(l:ℝ)-(u:ℝ)≠0:=sub_ne_zero.mpr (by exact_mod_cast hn)
  have H:0<(k:ℝ)*|(l:ℝ)-(u:ℝ)|:=mul_pos K (abs_pos.mpr G)
  apply (le_div_iff₀ H).mpr
  have E:((k:ℝ)*|(l:ℝ)-(u:ℝ)|)*|Real.log r|=|(u:ℝ)*t+b-a|:=by
    simpa only [abs_mul,abs_of_pos K] using congrArg (fun x:ℝ=>|x|) D
  rw [mul_comm |Real.log r|,E]
  calc
    _=|(u:ℝ)*t+b+(-a)|:=by rw [sub_eq_add_neg]
    _≤|(u:ℝ)*t+b|+|(-a)|:=abs_add_le _ _
    _≤|(u:ℝ)*t|+|b|+|(-a)|:=add_le_add (abs_add_le _ _) le_rfl
    _=_:=by rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg u),abs_neg];ring

#print axioms principal_finite_component_log_pressure
#print axioms positive_component_radius_log_abs_bound
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
