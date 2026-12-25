import AdS4CFT3.TwistedABJMActualDissipativeAdmittanceInverse
import AdS4CFT3.TwistedABJMActualOrientedLinkMargin
import AdS4CFT3.TwistedABJMActualRadialDensityDerivativeBound
import Mathlib.Algebra.Order.Chebyshev
/-! # Genuine four-chiral admittance decays on both radial exteriors

For q(a)=a/(1-a), its oriented dissipative contribution is
D_a=|Im a|/|1-a|². A physical sine margin σ gives |Im a|≥σ|a|,
so |q|²≤(|a|/σ)D_a. On the large-radius exterior instead use
q+1=1/(1-a), which satisfies |q+1|²≤D_a/(σ|a|).
The two minus and two plus chirals cancel the same constant +1
exactly in the true tangent edge. All four normalized letters
have radius ρ for physical unit fugacities. Hence
 |G|² ≤ (4/σ) min(ρ,ρ⁻¹) (-Im G).
Summing shell populations supplies a true decaying admittance row
bound, and the full original log-Jacobian inverse no longer
needs a local radial graph, mean budget or holonomy ordering.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N:ℕ}

def actualChiralAbsDissipation(a:ℂ):ℝ:=|a.im|/‖1-a‖^2

theorem actual_chiral_abs_dissipation_nonneg(a:ℂ):0≤actualChiralAbsDissipation a:=
  div_nonneg (abs_nonneg _) (sq_nonneg _)

theorem actual_chiral_admittance_small(a:ℂ){σ:ℝ}(σ0:0<σ)
    (H:σ*‖a‖≤|a.im|):
    ‖chiralSlope a‖^2≤(‖a‖/σ)*actualChiralAbsDissipation a:=by
  have B:‖a‖^2≤(‖a‖/σ)*|a.im|:=by
    calc
      _=(‖a‖/σ)*(σ*‖a‖):=by field_simp <;>ring
      _≤_:=mul_le_mul_of_nonneg_left H (by positivity)
  rw [chiralSlope,norm_div,div_pow,actualChiralAbsDissipation,←mul_div_assoc]
  exact div_le_div_of_nonneg_right B (sq_nonneg _)

theorem actual_chiral_admittance_exterior(a:ℂ){σ:ℝ}(σ0:0<σ)(a0:a≠0)(a1:a≠1)
    (H:σ*‖a‖≤|a.im|):
    ‖chiralSlope a+1‖^2≤(‖a‖⁻¹/σ)*actualChiralAbsDissipation a:=by
  have aP:0<‖a‖:=norm_pos_iff.mpr a0
  have B:1≤(‖a‖⁻¹/σ)*|a.im|:=by
    calc
      _=(‖a‖⁻¹/σ)*(σ*‖a‖):=by field_simp <;>ring
      _≤_:=mul_le_mul_of_nonneg_left H (by positivity)
  have E:chiralSlope a+1=1/(1-a):=by
    unfold chiralSlope
    field_simp [sub_ne_zero.mpr a1.symm] <;>ring
  rw [E,norm_div,norm_one,div_pow,one_pow,actualChiralAbsDissipation,←mul_div_assoc]
  exact div_le_div_of_nonneg_right B (sq_nonneg _)

theorem actual_four_orientation_norm_sq(f:Fin 4→ℂ):
    ‖orientationDifference f‖^2≤4*∑a:Fin 4,‖f a‖^2:=by
  have A:‖orientationDifference f‖≤∑a:Fin 4,‖f a‖:=by
    unfold orientationDifference
    rw [Fin.sum_univ_four]
    calc
      _≤‖f 0+f 1-f 2‖+‖f 3‖:=norm_sub_le _ _
      _≤(‖f 0+f 1‖+‖f 2‖)+‖f 3‖:=add_le_add (norm_sub_le _ _) le_rfl
      _≤_:=add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
  have CS:(∑a:Fin 4,‖f a‖)^2≤4*∑a:Fin 4,‖f a‖^2:=by
    simpa using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun a:Fin 4=>‖f a‖)
  exact (pow_le_pow_left₀ (norm_nonneg _) A 2).trans CS

def actualFourSinOrientedMargin(Y:Flavors)(r:ℂ)(σ:ℝ):Prop:=
  actualOrientedChiralSigns Y r∧∀a:Fin 4,σ*‖r‖≤|(normalizedLetter Y r a).im|

theorem actual_four_oriented_dissipation_sum(Y:Flavors)(r:ℂ)(Reg:regular Y r)
    (ny:∀a,Y a≠0)(H:actualOrientedChiralSigns Y r):
    -(tangentEdge Y r).im=∑a:Fin 4,actualChiralAbsDissipation (normalizedLetter Y r a):=by
  rw [actual_oriented_slope_dissipation Y r Reg ny,Fin.sum_univ_four]
  simp only [actualChiralAbsDissipation,Complex.normSq_eq_norm_sq,abs_of_nonpos H.1,abs_of_nonpos H.2.1,
    abs_of_nonneg H.2.2.1,abs_of_nonneg H.2.2.2]

theorem actual_four_chiral_admittance_small(Y:Flavors)(r:ℂ)
    (U:∀a,‖Y a‖=1)(Reg:regular Y r)(ny:∀a,Y a≠0){σ:ℝ}(σ0:0<σ)
    (H:actualFourSinOrientedMargin Y r σ):
    ‖tangentEdge Y r‖^2≤(4*‖r‖/σ)*(-(tangentEdge Y r).im):=by
  let f(a:Fin 4):ℂ:=chiralSlope (normalizedLetter Y r a)
  have M(a:Fin 4):‖f a‖^2≤(‖r‖/σ)*actualChiralAbsDissipation (normalizedLetter Y r a):=by
    dsimp [f]
    have E:=physical_normalized_letter_norm Y r U a
    rw [←E]
    exact actual_chiral_admittance_small _ σ0 (by rw [E];exact H.2 a)
  have EQ:tangentEdge Y r=orientationDifference f:=actual_slope_orientations Y r Reg ny
  calc
    _≤4*∑a:Fin 4,‖f a‖^2:=by rw [EQ];exact actual_four_orientation_norm_sq f
    _≤4*∑a:Fin 4,(‖r‖/σ)*actualChiralAbsDissipation (normalizedLetter Y r a):=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _=>M a) (by norm_num)
    _=(4*‖r‖/σ)*(∑a:Fin 4,actualChiralAbsDissipation (normalizedLetter Y r a)):=by rw [←mul_sum];ring
    _=_:=by rw [←actual_four_oriented_dissipation_sum Y r Reg ny H.1]

theorem actual_four_chiral_admittance_large(Y:Flavors)(r:ℂ)
    (U:∀a,‖Y a‖=1)(Reg:regular Y r)(ny:∀a,Y a≠0)(nr:r≠0){σ:ℝ}(σ0:0<σ)
    (H:actualFourSinOrientedMargin Y r σ):
    ‖tangentEdge Y r‖^2≤(4*‖r‖⁻¹/σ)*(-(tangentEdge Y r).im):=by
  let f(a:Fin 4):ℂ:=chiralSlope (normalizedLetter Y r a)+1
  have M(a:Fin 4):‖f a‖^2≤(‖r‖⁻¹/σ)*actualChiralAbsDissipation (normalizedLetter Y r a):=by
    dsimp [f]
    have E:=physical_normalized_letter_norm Y r U a
    have A0:normalizedLetter Y r a≠0:=norm_pos_iff.mp (E.symm ▸ norm_pos_iff.mpr nr)
    rw [←E]
    exact actual_chiral_admittance_exterior _ σ0 A0 (physical_chiral_letter_clear Y r Reg ny a)
      (by rw [E];exact H.2 a)
  have EQ:tangentEdge Y r=orientationDifference f:=by
    rw [actual_slope_orientations Y r Reg ny]
    dsimp [fourSlope,orientationDifference,f]
    ring
  calc
    _≤4*∑a:Fin 4,‖f a‖^2:=by rw [EQ];exact actual_four_orientation_norm_sq f
    _≤4*∑a:Fin 4,(‖r‖⁻¹/σ)*actualChiralAbsDissipation (normalizedLetter Y r a):=
      mul_le_mul_of_nonneg_left (sum_le_sum fun a _=>M a) (by norm_num)
    _=(4*‖r‖⁻¹/σ)*(∑a:Fin 4,actualChiralAbsDissipation (normalizedLetter Y r a)):=by rw [←mul_sum];ring
    _=_:=by rw [←actual_four_oriented_dissipation_sum Y r Reg ny H.1]

theorem actual_four_chiral_admittance_radial_tail(Y:Flavors)(r:ℂ)
    (U:∀a,‖Y a‖=1)(Reg:regular Y r)(nr:r≠0){σ:ℝ}(σ0:0<σ)
    (H:actualFourSinOrientedMargin Y r σ):
    ‖tangentEdge Y r‖^2≤((4/σ)*min ‖r‖ ‖r‖⁻¹)*(-(tangentEdge Y r).im):=by
  have ny(a:Fin 4):Y a≠0:=by intro h;have e:=U a;rw [h,norm_zero] at e;norm_num at e
  by_cases C:‖r‖≤‖r‖⁻¹
  · rw [min_eq_left C]
    exact (actual_four_chiral_admittance_small Y r U Reg ny σ0 H).trans_eq (by ring)
  · rw [min_eq_right (le_of_not_ge C)]
    exact (actual_four_chiral_admittance_large Y r U Reg ny nr σ0 H).trans_eq (by ring)

def actualLogChiralAdmittanceBudget(l:CoeffPoint N)(σ:ℝ)(i j:Fin N):ℝ:=
  (4/σ)*actualRadialTailWeight l i j

theorem actual_log_chiral_admittance_edges(Y:Flavors)(l:CoeffPoint N)
    (U:∀a,‖Y a‖=1)(Reg:actualLogChartRegular Y l){σ:ℝ}(σ0:0<σ)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ):
    actualEdgeAdmittanceBound Y (actualExpCartanLogPoint l) (actualLogChiralAdmittanceBudget l σ):=by
  let z:=actualExpCartanLogPoint l
  have G(i j:Fin N):actualLogChartRatio l (.inl i) (.inr j)=z (.inr j)/z (.inl i):=
    actual_log_chart_ratio_eq l _ _
  have ny(a:Fin 4):Y a≠0:=by intro h;have e:=U a;rw [h,norm_zero] at e;norm_num at e
  refine ⟨?_,?_,?_⟩
  · intro i j
    change 0≤ -(tangentEdge Y (z (.inr j)/z (.inl i))).im
    rw [←G]
    have R:regular Y (actualLogChartRatio l (.inl i) (.inr j)):=by rw [G];exact Reg.2.2 i j
    exact actual_oriented_slope_nonneg Y _ R ny (H i j).1
  · intro i j
    unfold actualLogChiralAdmittanceBudget actualRadialTailWeight
    exact mul_nonneg (by positivity) (le_min (norm_nonneg _) (inv_nonneg.mpr (norm_nonneg _)))
  · intro i j
    change ‖tangentEdge Y (z (.inr j)/z (.inl i))‖^2≤
      (4/σ*min (actualCandidateRadialModulus l i j) (actualCandidateRadialModulus l i j)⁻¹)*
        (-(tangentEdge Y (z (.inr j)/z (.inl i))).im)
    rw [←G,actualCandidateRadialModulus]
    have R:regular Y (actualLogChartRatio l (.inl i) (.inr j)):=by rw [G];exact Reg.2.2 i j
    exact actual_four_chiral_admittance_radial_tail Y _ U R (Complex.exp_ne_zero _) σ0 (H i j)

def actualShellAdmittanceSumBudget(B σ:ℝ):ℝ:=(4/σ)*(B/(1-Real.exp (-1)))

theorem actual_chiral_admittance_shell_row_bound(l:CoeffPoint N){B σ:ℝ}
    (B0:0≤B)(σ0:0<σ)(H:actualRadialRowShellPopulationBound l B)(u:CoeffIndex N):
    actualEdgeBudgetRowSum (actualLogChiralAdmittanceBudget l σ) u≤actualShellAdmittanceSumBudget B σ:=by
  have W:=actual_radial_row_tail_population_bound l B0 H
  cases u with
  | inl i=>
    change (∑j:Fin N,(4/σ)*actualRadialTailWeight l i j)≤_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (W.1 i) (by positivity)
  | inr j=>
    change (∑i:Fin N,(4/σ)*actualRadialTailWeight l i j)≤_
    rw [←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (W.2 j) (by positivity)

theorem actual_chiral_admittance_shell_full_inverse {k:ℕ}(hk:0<k)(Y:Flavors)(l w:CoeffPoint N)
    (U:∀a,‖Y a‖=1)(Reg:actualLogChartRegular Y l){B σ:ℝ}(B0:0≤B)(σ0:0<σ)
    (H:∀i j,actualFourSinOrientedMargin Y (actualLogChartRatio l (.inl i) (.inr j)) σ)
    (C:actualRadialRowShellPopulationBound l B):
    ‖w‖≤(2/(k:ℝ)+2*(N:ℝ)*actualShellAdmittanceSumBudget B σ/(k:ℝ)^2)*
      ‖actualLogJacobianAction k Y (actualExpCartanLogPoint l) w‖:=by
  have den:0<1-Real.exp (-1):=sub_pos.mpr (by rw [←Real.exp_zero];exact Real.exp_lt_exp.mpr (by norm_num))
  exact actual_admittance_full_log_inverse hk Y (actualExpCartanLogPoint l) w
    (actualLogChiralAdmittanceBudget l σ) (actual_log_chiral_admittance_edges Y l U Reg σ0 H)
    (by unfold actualShellAdmittanceSumBudget;positivity) (actual_chiral_admittance_shell_row_bound l B0 σ0 C)

#print axioms actual_four_chiral_admittance_radial_tail
#print axioms actual_chiral_admittance_shell_full_inverse
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
