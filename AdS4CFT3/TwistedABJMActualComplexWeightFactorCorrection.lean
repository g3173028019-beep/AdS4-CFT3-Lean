import AdS4CFT3.TwistedABJMActualRamondComplexRatioTransport
import AdS4CFT3.TwistedABJMActualComplexRelativeProductBudget
import AdS4CFT3.TwistedABJMActualHandleLogFactorStability
/-! # Complex relative corrections of actual gauge and Ramond products

Bound true ordered vector ratios with N² ordered factors per node.
Bound the physical gauge ratio as the original determinant ratio
divided by the combined vector ratio. For each genuine Ramond
flavor, compatible gauge half-lifts give exact complex pair ratio
exp((Δv−Δu)/2) times center/trial normalized divisor. For log
radius h≤1 and chiral relative bound qC≤1/2, pair error is
bP=(1+2h)(1+2qC)−1, hence each original matter product has
relative error ≤(1+bP)^(N²)−1. These estimates retain the actual
complex phase at the trial and corrected root.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ:ℂ}{Y H:Flavors}

theorem actual_vector_product_complex_ratio(x y:Fin N→ℂ){q:ℝ}(q0:0≤q)
    (Q:actualVectorRelativeErrors x y q):
    ‖vectorWeyl y/vectorWeyl x-1‖≤(1+q)^(N*N)-1:=by
  let b:ℝ:=(1+q)^N-1
  have b0:0≤b:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
  have E(i:Fin N):‖(∏j:Fin N,vectorEntry y i j)/(∏j:Fin N,vectorEntry x i j)-1‖≤b:=by
    have L:=complex_finite_product_ratio (univ:Finset (Fin N)) (vectorEntry y i) (vectorEntry x i) q0 (fun j _=>Q i j)
    simpa [b] using L
  have P:=complex_finite_product_ratio (univ:Finset (Fin N)) (fun i=>∏j:Fin N,vectorEntry y i j)
    (fun i=>∏j:Fin N,vectorEntry x i j) b0 (fun i _=>E i)
  simpa only [vectorWeyl,card_univ,Fintype.card_fin,b,add_sub_cancel,pow_mul] using P

def actualCombinedVectorRelativeBudget(N:ℕ)(q:ℝ):ℝ:=(1+q)^(2*(N*N))-1

theorem actual_combined_vector_complex_ratio(l w:CoeffPoint N){q:ℝ}(q0:0≤q)
    (L:actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint l))
      (lowerTuple (actualExpCartanLogPoint w)) q)
    (U:actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint l))
      (upperTuple (actualExpCartanLogPoint w)) q):
    ‖(vectorWeyl (lowerTuple (actualExpCartanLogPoint w))*vectorWeyl (upperTuple (actualExpCartanLogPoint w)))/
      (vectorWeyl (lowerTuple (actualExpCartanLogPoint l))*vectorWeyl (upperTuple (actualExpCartanLogPoint l)))-1‖≤
      actualCombinedVectorRelativeBudget N q:=by
  let b:ℝ:=(1+q)^(N*N)-1
  have b0:0≤b:=sub_nonneg.mpr (one_le_pow₀ (by linarith))
  rw [mul_div_mul_comm]
  have D:=relative_product_deviation b0 b0 (actual_vector_product_complex_ratio _ _ q0 L)
    (actual_vector_product_complex_ratio _ _ q0 U)
  apply D.trans_eq
  unfold actualCombinedVectorRelativeBudget b
  rw [show 2*(N*N)=N*N+N*N by omega,pow_add]
  ring

def actualGaugeRelativeBudget(N:ℕ)(bJ qW:ℝ):ℝ:=
  (1+bJ)*(1+2*actualCombinedVectorRelativeBudget N qW)-1

theorem actual_gauge_complex_relative_budget(l w:CoeffPoint N){bJ qW:ℝ}(bJ0:0≤bJ)(qW0:0≤qW)
    (J:‖(originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))).det/
      (originalJacobian k τ Y (lowerTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint l))).det-1‖≤bJ)
    (L:actualVectorRelativeErrors (lowerTuple (actualExpCartanLogPoint l)) (lowerTuple (actualExpCartanLogPoint w)) qW)
    (U:actualVectorRelativeErrors (upperTuple (actualExpCartanLogPoint l)) (upperTuple (actualExpCartanLogPoint w)) qW)
    (Bh:actualCombinedVectorRelativeBudget N qW≤1/2):
    ‖physicalGaugeFactor k τ Y (actualExpCartanLogPoint w)/
      physicalGaugeFactor k τ Y (actualExpCartanLogPoint l)-1‖≤actualGaugeRelativeBudget N bJ qW:=by
  unfold physicalGaugeFactor actualGaugeRelativeBudget
  rw [div_div_div_comm]
  exact complex_relative_quotient_deviation bJ0 Bh J (actual_combined_vector_complex_ratio l w qW0 L U)

def actualRamondPairRelativeBudget(h qC:ℝ):ℝ:=(1+2*h)*(1+2*qC)-1
def actualRamondProductRelativeBudget(N:ℕ)(h qC:ℝ):ℝ:=
  (1+actualRamondPairRelativeBudget h qC)^(N*N)-1

theorem actual_ramond_pair_complex_relative_budget(HL:PhysicalHalfLift Y H)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    {h qC:ℝ}(h0:0≤h)(h1:h≤1)(D:‖w-l‖≤h)
    (qC0:0≤qC)(qCh:qC≤1/2)(QC:actualNormalizedChiralRelativeErrors Y l w qC)
    (i j:Fin N)(a:Fin 4):
    ‖liftedRamond H (actualLogLowerHalf w i) (actualLogUpperHalf w j) a/
      liftedRamond H (actualLogLowerHalf l i) (actualLogUpperHalf l j) a-1‖≤actualRamondPairRelativeBudget h qC:=by
  let x:=normalizedMatterFactor Y (actualLogChartRatio w (.inl i) (.inr j)) a
  let y:=normalizedMatterFactor Y (actualLogChartRatio l (.inl i) (.inr j)) a
  let d:ℂ:=((w (.inr j)-l (.inr j))-(w (.inl i)-l (.inl i)))/2
  have dy:‖x/y-1‖≤qC:=QC i j a
  have En:‖d‖≤h:=by
    have L:‖w (.inl i)-l (.inl i)‖≤h:=(norm_le_pi_norm (w-l) (.inl i)).trans D
    have U:‖w (.inr j)-l (.inr j)‖≤h:=(norm_le_pi_norm (w-l) (.inr j)).trans D
    dsimp [d]
    rw [norm_div,norm_ofNat]
    rw [div_le_iff₀ (by norm_num : 0<(2:ℝ))]
    exact (norm_sub_le (w (.inr j)-l (.inr j)) (w (.inl i)-l (.inl i))).trans (by linarith)
  have E:‖Complex.exp d-1‖≤2*h:=(Complex.norm_exp_sub_one_le (En.trans h1)).trans (by linarith)
  have I:‖y/x-1‖≤2*qC:=by
    rw [←inv_div]
    exact (complex_relative_inverse_deviation qCh dy).2
  rw [actual_log_ramond_complex_pair_ratio HL ny l w R W i j a]
  exact relative_product_deviation (by positivity) (by positivity) E I

theorem actual_ramond_product_complex_relative_budget(HL:PhysicalHalfLift Y H)(ny:∀a,Y a≠0)
    (l w:CoeffPoint N)(R:actualLogChartRegular Y l)(W:actualLogChartRegular Y w)
    {h qC:ℝ}(h0:0≤h)(h1:h≤1)(D:‖w-l‖≤h)
    (qC0:0≤qC)(qCh:qC≤1/2)(QC:actualNormalizedChiralRelativeErrors Y l w qC)(a:Fin 4):
    ‖liftedMatterProducts H (actualLogLowerHalf w) (actualLogUpperHalf w) a/
      liftedMatterProducts H (actualLogLowerHalf l) (actualLogUpperHalf l) a-1‖≤
      actualRamondProductRelativeBudget N h qC:=by
  let b:=actualRamondPairRelativeBudget h qC
  have P:1≤1+b:=by dsimp [b,actualRamondPairRelativeBudget];nlinarith [mul_nonneg h0 qC0]
  have b0:0≤b:=by linarith
  let F(i j:Fin N):ℂ:=liftedRamond H (actualLogLowerHalf w i) (actualLogUpperHalf w j) a
  let G(i j:Fin N):ℂ:=liftedRamond H (actualLogLowerHalf l i) (actualLogUpperHalf l j) a
  have E(i j:Fin N):‖F i j/G i j-1‖≤b:=actual_ramond_pair_complex_relative_budget HL ny l w R W h0 h1 D qC0 qCh QC i j a
  have L(i:Fin N):‖(∏j:Fin N,F i j)/(∏j:Fin N,G i j)-1‖≤(1+b)^N-1:=by
    simpa only [card_univ,Fintype.card_fin] using complex_finite_product_ratio (univ:Finset (Fin N)) (F i) (G i) b0 (fun j _=>E i j)
  have Q0:0≤(1+b)^N-1:=sub_nonneg.mpr (one_le_pow₀ P)
  have V:=complex_finite_product_ratio (univ:Finset (Fin N)) (fun i=>∏j:Fin N,F i j) (fun i=>∏j:Fin N,G i j)
    Q0 (fun i _=>L i)
  change ‖(∏i:Fin N,∏j:Fin N,F i j)/(∏i:Fin N,∏j:Fin N,G i j)-1‖≤(1+b)^(N*N)-1
  simpa only [card_univ,Fintype.card_fin,add_sub_cancel,pow_mul] using V

#print axioms actual_gauge_complex_relative_budget
#print axioms actual_ramond_product_complex_relative_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
