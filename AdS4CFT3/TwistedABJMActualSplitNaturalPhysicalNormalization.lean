import AdS4CFT3.TwistedABJMActualSplitNaturalStrip
import AdS4CFT3.TwistedABJMRankTwoReducedCollisionRows
/-! # Every balanced physical split angle quadruple has the natural aggregate kernel

For four strictly positive balanced physical chemical angles set
d=(Δ₀+Δ₁−π)/2. The centered lower pair Δ₀−d,Δ₁−d and upper
pair Δ₂+d,Δ₃+d each add to π. Their respective smaller angles
a,b satisfy 0<a,b≤π/2, and −d lies strictly inside the enlarged
natural aggregate strip −b<δ<a.

The four actual normalized chiral factors combine exactly into
−2exp(s)(sinh s−i sin a) and −2exp(s)(sinh s+i sin b), with
physical ratio exp(s+id). The actual aggregate log therefore
exponentiates to the original microscopic matter (no extra
flavor or source constant) and its true derivative equals the
original tangentEdge. Nonvanishing of individual original
divisors follows from these true products.
-/
noncomputable section
open scoped Classical Topology ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Filter Finset

def actualSplitAngleCenter(θ:Fin 4→ℝ):ℝ:=(θ 0+θ 1-Real.pi)/2
def actualSplitLowerAngle(θ:Fin 4→ℝ):ℝ:=min (θ 0-actualSplitAngleCenter θ) (θ 1-actualSplitAngleCenter θ)
def actualSplitUpperAngle(θ:Fin 4→ℝ):ℝ:=min (θ 2+actualSplitAngleCenter θ) (θ 3+actualSplitAngleCenter θ)

theorem actual_split_centered_complementary(θ:Fin 4→ℝ)(Bal:(∑i:Fin 4,θ i)=2*Real.pi):
    θ 1-actualSplitAngleCenter θ=Real.pi-(θ 0-actualSplitAngleCenter θ)∧
      θ 3+actualSplitAngleCenter θ=Real.pi-(θ 2+actualSplitAngleCenter θ):=by
  unfold actualSplitAngleCenter
  rw [Fin.sum_univ_four] at Bal
  constructor <;>linarith

theorem actual_split_centered_parameters(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:(∑i:Fin 4,θ i)=2*Real.pi):
    actualSplitNaturalParameters (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)∧
    -actualSplitUpperAngle θ< -actualSplitAngleCenter θ∧ -actualSplitAngleCenter θ<actualSplitLowerAngle θ:=by
  obtain ⟨L,U⟩:=actual_split_centered_complementary θ Bal
  have L0:0<θ 0-actualSplitAngleCenter θ:=by unfold actualSplitAngleCenter;linarith [(P 0).1,(P 1).2]
  have L1:0<θ 1-actualSplitAngleCenter θ:=by unfold actualSplitAngleCenter;linarith [(P 1).1,(P 0).2]
  have U0:0<θ 2+actualSplitAngleCenter θ:=by
    unfold actualSplitAngleCenter
    rw [Fin.sum_univ_four] at Bal
    linarith [(P 2).1,(P 3).2]
  have U1:0<θ 3+actualSplitAngleCenter θ:=by
    unfold actualSplitAngleCenter
    rw [Fin.sum_univ_four] at Bal
    linarith [(P 3).1,(P 2).2]
  have A0:0<actualSplitLowerAngle θ:=lt_min L0 L1
  have B0:0<actualSplitUpperAngle θ:=lt_min U0 U1
  have A1:actualSplitLowerAngle θ≤Real.pi/2:=by
    have H0:min (θ 0-actualSplitAngleCenter θ) (θ 1-actualSplitAngleCenter θ)≤θ 0-actualSplitAngleCenter θ:=min_le_left _ _
    have H1:min (θ 0-actualSplitAngleCenter θ) (θ 1-actualSplitAngleCenter θ)≤θ 1-actualSplitAngleCenter θ:=min_le_right _ _
    unfold actualSplitLowerAngle
    linarith
  have B1:actualSplitUpperAngle θ≤Real.pi/2:=by
    have H0:min (θ 2+actualSplitAngleCenter θ) (θ 3+actualSplitAngleCenter θ)≤θ 2+actualSplitAngleCenter θ:=min_le_left _ _
    have H1:min (θ 2+actualSplitAngleCenter θ) (θ 3+actualSplitAngleCenter θ)≤θ 3+actualSplitAngleCenter θ:=min_le_right _ _
    unfold actualSplitUpperAngle
    linarith
  refine ⟨⟨A0,A1,B0,B1⟩,?_,?_⟩
  · have E:actualSplitAngleCenter θ<actualSplitUpperAngle θ:=lt_min (by linarith [(P 2).1]) (by linarith [(P 3).1])
    linarith
  · exact lt_min (by linarith [(P 0).1]) (by linarith [(P 1).1])

theorem actual_split_centered_sin_lower(θ:Fin 4→ℝ)(Bal:(∑i:Fin 4,θ i)=2*Real.pi):
    Real.sin (actualSplitLowerAngle θ)=Real.sin (θ 0-actualSplitAngleCenter θ):=by
  unfold actualSplitLowerAngle
  rcases le_total (θ 0-actualSplitAngleCenter θ) (θ 1-actualSplitAngleCenter θ) with H|H
  · rw [min_eq_left H]
  · rw [min_eq_right H,(actual_split_centered_complementary θ Bal).1,Real.sin_pi_sub]

theorem actual_split_centered_sin_upper(θ:Fin 4→ℝ)(Bal:(∑i:Fin 4,θ i)=2*Real.pi):
    Real.sin (actualSplitUpperAngle θ)=Real.sin (θ 2+actualSplitAngleCenter θ):=by
  unfold actualSplitUpperAngle
  rcases le_total (θ 2+actualSplitAngleCenter θ) (θ 3+actualSplitAngleCenter θ) with H|H
  · rw [min_eq_left H]
  · rw [min_eq_right H,(actual_split_centered_complementary θ Bal).2,Real.sin_pi_sub]

theorem actual_split_exp_complement_sum(α:ℝ):
    Complex.exp (I*(α:ℂ))+Complex.exp (I*((Real.pi-α:ℝ):ℂ))=2*I*(Real.sin α:ℂ):=by
  rw [mul_comm I (α:ℂ),mul_comm I ((Real.pi-α:ℝ):ℂ),Complex.exp_mul_I,Complex.exp_mul_I,
    ←Complex.ofReal_cos,←Complex.ofReal_cos,←Complex.ofReal_sin,←Complex.ofReal_sin,
    Real.cos_pi_sub,Real.sin_pi_sub]
  push_cast
  ring

theorem actual_split_exp_negative_complement_sum(α:ℝ):
    Complex.exp (-(I*(α:ℂ)))+Complex.exp (-(I*((Real.pi-α:ℝ):ℂ)))= -2*I*(Real.sin α:ℂ):=by
  have H:=congrArg conj (actual_split_exp_complement_sum α)
  simp only [map_add,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,map_ofNat,neg_mul] at H
  simpa [neg_mul] using H

theorem actual_split_complement_factor_positive(s:ℂ)(α:ℝ):
    (1-Complex.exp (s+I*(α:ℂ)))*(1-Complex.exp (s+I*((Real.pi-α:ℝ):ℂ)))=
      -2*Complex.exp s*(Complex.sinh s+I*(Real.sin α:ℂ)):=by
  have Q:Complex.exp (I*(α:ℂ))*Complex.exp (I*((Real.pi-α:ℝ):ℂ))= -1:=by
    rw [←Complex.exp_add,show I*(α:ℂ)+I*((Real.pi-α:ℝ):ℂ)=(Real.pi:ℂ)*I by push_cast;ring,Complex.exp_pi_mul_I]
  rw [Complex.exp_add,Complex.exp_add]
  calc
    _=1-Complex.exp s*(Complex.exp (I*(α:ℂ))+Complex.exp (I*((Real.pi-α:ℝ):ℂ)))+
      (Complex.exp s)^2*(Complex.exp (I*(α:ℂ))*Complex.exp (I*((Real.pi-α:ℝ):ℂ))):=by ring
    _=_:=by
      rw [actual_split_exp_complement_sum,Q]
      unfold Complex.sinh
      rw [Complex.exp_neg]
      field_simp [Complex.exp_ne_zero s] <;>ring

theorem actual_split_complement_factor_negative(s:ℂ)(α:ℝ):
    (1-Complex.exp (s-I*(α:ℂ)))*(1-Complex.exp (s-I*((Real.pi-α:ℝ):ℂ)))=
      -2*Complex.exp s*(Complex.sinh s-I*(Real.sin α:ℂ)):=by
  have Q:Complex.exp (-(I*(α:ℂ)))*Complex.exp (-(I*((Real.pi-α:ℝ):ℂ)))= -1:=by
    rw [←Complex.exp_add,show -(I*(α:ℂ)) + -(I*((Real.pi-α:ℝ):ℂ))= -((Real.pi:ℂ)*I) by push_cast;ring,
      Complex.exp_neg,Complex.exp_pi_mul_I]
    simp
  -- Rewrite via exponential addition with the normalized negative letters.
  have E0:Complex.exp (s-I*(α:ℂ))=Complex.exp s*Complex.exp (-(I*(α:ℂ))):=by rw [sub_eq_add_neg,Complex.exp_add]
  have E1:Complex.exp (s-I*((Real.pi-α:ℝ):ℂ))=Complex.exp s*Complex.exp (-(I*((Real.pi-α:ℝ):ℂ))):=by rw [sub_eq_add_neg,Complex.exp_add]
  rw [E0,E1]
  calc
    _=1-Complex.exp s*(Complex.exp (-(I*(α:ℂ)))+Complex.exp (-(I*((Real.pi-α:ℝ):ℂ))))+
      (Complex.exp s)^2*(Complex.exp (-(I*(α:ℂ)))*Complex.exp (-(I*((Real.pi-α:ℝ):ℂ)))):=by
        ring
    _=_:=by
      rw [actual_split_exp_negative_complement_sum,Q]
      unfold Complex.sinh
      rw [Complex.exp_neg]
      field_simp [Complex.exp_ne_zero s] <;>ring

theorem actual_split_physical_lower_product(θ:Fin 4→ℝ)(Bal:(∑i:Fin 4,θ i)=2*Real.pi)(s:ℂ):
    normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 0*
    normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 1=
      -2*Complex.exp s*(Complex.sinh s-I*(Real.sin (actualSplitLowerAngle θ):ℂ)):=by
  let d:=actualSplitAngleCenter θ
  let α:=θ 0-d
  have E0:s+I*(d:ℂ)-I*(θ 0:ℂ)=s-I*(α:ℂ):=by unfold α;push_cast;ring
  have E1:s+I*(d:ℂ)-I*(θ 1:ℂ)=s-I*((Real.pi-α:ℝ):ℂ):=by
    have H:θ 1-d=Real.pi-α:=(actual_split_centered_complementary θ Bal).1
    rw [←H];push_cast;ring
  have H0:normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(d:ℂ))) 0=
      1-Complex.exp (s-I*(α:ℂ)):=by
    unfold normalizedMatterFactor
    rw [←actual_principal_log_letter_normalized]
    change 1-Complex.exp (s+I*(d:ℂ)-I*(θ 0:ℂ))=_
    rw [E0]
  have H1:normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(d:ℂ))) 1=
      1-Complex.exp (s-I*((Real.pi-α:ℝ):ℂ)):=by
    unfold normalizedMatterFactor
    rw [←actual_principal_log_letter_normalized]
    change 1-Complex.exp (s+I*(d:ℂ)-I*(θ 1:ℂ))=_
    rw [E1]
  rw [H0,H1,actual_split_complement_factor_negative,actual_split_centered_sin_lower θ Bal]

theorem actual_split_physical_upper_product(θ:Fin 4→ℝ)(Bal:(∑i:Fin 4,θ i)=2*Real.pi)(s:ℂ):
    normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 2*
    normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) 3=
      -2*Complex.exp s*(Complex.sinh s+I*(Real.sin (actualSplitUpperAngle θ):ℂ)):=by
  let d:=actualSplitAngleCenter θ
  let α:=θ 2+d
  have E0:s+I*(d:ℂ)+I*(θ 2:ℂ)=s+I*(α:ℂ):=by unfold α;push_cast;ring
  have E1:s+I*(d:ℂ)+I*(θ 3:ℂ)=s+I*((Real.pi-α:ℝ):ℂ):=by
    have H:θ 3+d=Real.pi-α:=(actual_split_centered_complementary θ Bal).2
    rw [←H];push_cast;ring
  have H0:normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(d:ℂ))) 2=
      1-Complex.exp (s+I*(α:ℂ)):=by
    unfold normalizedMatterFactor
    rw [←actual_principal_log_letter_normalized]
    change 1-Complex.exp (s+I*(d:ℂ)+I*(θ 2:ℂ))=_
    rw [E0]
  have H1:normalizedMatterFactor (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(d:ℂ))) 3=
      1-Complex.exp (s+I*((Real.pi-α:ℝ):ℂ)):=by
    unfold normalizedMatterFactor
    rw [←actual_principal_log_letter_normalized]
    change 1-Complex.exp (s+I*(d:ℂ)+I*(θ 3:ℂ))=_
    rw [E1]
  rw [H0,H1,actual_split_complement_factor_positive,actual_split_centered_sin_upper θ Bal]

theorem actual_split_physical_matter_regular(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:(∑i:Fin 4,θ i)=2*Real.pi)(s:ℂ)(S:actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s):
    regular (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))):=by
  let Y:=actualPhysicalAngleFugacity θ
  let r:=Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))
  have K:∀i,Y i≠0:=fun _=>Complex.exp_ne_zero _
  have F:=actual_split_natural_factor_nonzero (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
    (actual_split_centered_parameters θ P Bal).1 s S
  have L:normalizedMatterFactor Y r 0*normalizedMatterFactor Y r 1≠0:=by
    rw [actual_split_physical_lower_product θ Bal s]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) F.2
  have U:normalizedMatterFactor Y r 2*normalizedMatterFactor Y r 3≠0:=by
    rw [actual_split_physical_upper_product θ Bal s]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.exp_ne_zero _)) F.1
  have D0:Y 0-r≠0:=by
    intro H
    have X:normalizedMatterFactor Y r 0=0:=by
      change 1-r/Y 0=0
      rw [←sub_eq_zero.mp H,div_self (K _),sub_self]
    exact (mul_ne_zero_iff.mp L).1 X
  have D1:Y 1-r≠0:=by
    intro H
    have X:normalizedMatterFactor Y r 1=0:=by
      change 1-r/Y 1=0
      rw [←sub_eq_zero.mp H,div_self (K _),sub_self]
    exact (mul_ne_zero_iff.mp L).2 X
  exact ⟨U,mul_ne_zero D0 D1⟩

theorem actual_split_physical_log_exp(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:(∑i:Fin 4,θ i)=2*Real.pi)(s:ℂ)(S:actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s):
    Complex.exp (actualSplitNaturalLogEdge (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s)=
      matter (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))):=by
  have A:=(actual_split_centered_parameters θ P Bal).1
  rw [actual_split_natural_exp_ratio _ _ A s S,
    actual_normalized_matter_factorization (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))) (fun _=>Complex.exp_ne_zero _),
    actual_split_physical_lower_product θ Bal s,actual_split_physical_upper_product θ Bal s]
  exact (mul_div_mul_left _ _ (mul_ne_zero (by norm_num) (Complex.exp_ne_zero s))).symm

theorem actual_split_physical_natural_open(θ:Fin 4→ℝ):
    IsOpen {s:ℂ|actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s}:=by
  unfold actualSplitNaturalStrip
  exact (isOpen_lt continuous_const Complex.continuous_im).inter (isOpen_lt Complex.continuous_im continuous_const)

theorem actual_split_complex_deriv_chain (F g:ℂ→ℂ)(a b s:ℂ)
    (A:HasDerivAt F a (g s))(B:HasDerivAt g b s):HasDerivAt (fun t=>F (g t)) (a*b) s:=A.comp s B

attribute [local irreducible] matter in
set_option maxHeartbeats 500000 in
theorem actual_split_physical_tangent_edge(θ:Fin 4→ℝ)(P:∀i,0<θ i∧θ i<Real.pi)
    (Bal:(∑i:Fin 4,θ i)=2*Real.pi)(s:ℂ)(S:actualSplitNaturalStrip (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s):
    actualSplitNaturalSlope (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) s=
      tangentEdge (actualPhysicalAngleFugacity θ) (Complex.exp (s+I*(actualSplitAngleCenter θ:ℂ))):=by
  let Y:=actualPhysicalAngleFugacity θ
  let f(t:ℂ):ℂ:=actualSplitNaturalLogEdge (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) t
  let h(t:ℂ):ℂ:=Complex.exp (t+I*(actualSplitAngleCenter θ:ℂ))
  let r:=h s
  have NR:r≠0:=Complex.exp_ne_zero _
  have NY(i:Fin 4):Y i≠0:=Complex.exp_ne_zero _
  have R:regular Y r:=actual_split_physical_matter_regular θ P Bal s S
  have E:Complex.exp (f s)=matter Y r:=actual_split_physical_log_exp θ P Bal s S
  have H:HasDerivAt h r s:=by
    exact (Complex.hasDerivAt_exp _).comp s ((hasDerivAt_id' s).add_const _)|>.congr_deriv (mul_one _)
  have D1:= (Complex.hasDerivAt_exp (f s)).comp s (actual_split_natural_log_deriv _ _
    (actual_split_centered_parameters θ P Bal).1 s S)
  have D2:HasDerivAt (fun t:ℂ=>matter Y (h t)) (matter Y r*tangentEdge Y r) s:=by
    have F:HasDerivAt (fun t:ℂ=>matter Y (h t)) (matter Y r*tangentEdge Y r/r*r) s:=
      actual_split_complex_deriv_chain (matter Y) h _ _ s (collision_matter_derivative Y r NR NY R) H
    exact F.congr_deriv (div_mul_cancel₀ _ NR)
  have C:(fun t:ℂ=>matter Y (h t))=ᶠ[𝓝 s](fun t=>Complex.exp (f t)):=by
    filter_upwards[(actual_split_physical_natural_open θ).mem_nhds S] with t T
    exact (actual_split_physical_log_exp θ P Bal t T).symm
  have Q:=D2.unique (D1.congr_of_eventuallyEq C)
  rw [←E] at Q
  exact ((mul_right_inj' (Complex.exp_ne_zero (f s))).mp Q).symm

#print axioms actual_split_physical_log_exp
#print axioms actual_split_physical_tangent_edge
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
