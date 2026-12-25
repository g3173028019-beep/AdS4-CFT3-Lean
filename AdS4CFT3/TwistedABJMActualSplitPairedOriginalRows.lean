import AdS4CFT3.TwistedABJMActualSplitPairedCenteredRows
import AdS4CFT3.TwistedABJMActualEqualPairedBetheExistence
/-! # Original split four-flavor Cartan equations from the paired saddle

In the true shifted chart, the physical logarithms are
 wL_i=x_i+i(−π/k−(d+δ_i)/2), wU_i=x_i+i(−π/k+(d+δ_i)/2).
The same gauge node real variable occurs on both sides, while the
original complex pair differences have centered angular average δ.
Using the exact natural strip log with its original matter exponential,
the finite saddle equations give both original integer-labelled Bethe
rows with nL_i=i−N, nU_i=−i−1 at unit topological source.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

def actualSplitPairedCartan(k:ℕ)(d:ℝ)(x δ:ActualPairedRealPoint N):CoeffPoint N:=
  actualEqualPairedCartan k x (fun i=>d+δ i)

theorem actual_split_paired_cartan_shifted_pair(k:ℕ)(θ:Fin 4→ℝ)(x δ:ActualPairedRealPoint N)(i j:Fin N):
    actualSplitShiftedPair θ (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ) i j=
      actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j):=by
  unfold actualSplitShiftedPair actualSplitPairedCartan
  change actualPrincipalPairDifference (actualEqualPairedCartan k x (fun i=>actualSplitAngleCenter θ+δ i)) i j-
    I*(actualSplitAngleCenter θ:ℂ)=_
  rw [actual_equal_paired_cartan_pair]
  unfold actualFixedAngleLogPoint actualPairedAngleAvg
  push_cast
  ring

theorem actual_split_paired_cartan_in_strip(k:ℕ)(θ:Fin 4→ℝ)(x δ:ActualPairedRealPoint N)
    (D:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)):
    actualSplitCartanStrip θ (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ):=by
  intro i j
  rw [actual_split_paired_cartan_shifted_pair,actual_split_allowed_angle_strip]
  exact actual_split_paired_angle_allowed_avg _ _ δ D i j

theorem actual_split_paired_cartan_left(k:ℕ)(d:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):
    ((actualSplitPairedCartan k d x δ (.inl i)).re=x i)∧
    ((actualSplitPairedCartan k d x δ (.inl i)).im= -Real.pi/(k:ℝ)-(d+δ i)/2):=by
  simp [actualSplitPairedCartan,actualEqualPairedCartan,actualFixedAngularCartanLogPoint,
    actualEqualPairedRadialCartan,actualEqualPairedAngularCartan,actualFixedAngleLogPoint,
    Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]

theorem actual_split_paired_cartan_right(k:ℕ)(d:ℝ)(x δ:ActualPairedRealPoint N)(i:Fin N):
    ((actualSplitPairedCartan k d x δ (.inr i)).re=x i)∧
    ((actualSplitPairedCartan k d x δ (.inr i)).im= -Real.pi/(k:ℝ)+(d+δ i)/2):=by
  simp [actualSplitPairedCartan,actualEqualPairedCartan,actualFixedAngularCartanLogPoint,
    actualEqualPairedRadialCartan,actualEqualPairedAngularCartan,actualFixedAngleLogPoint,
    Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im]

theorem actual_split_paired_edge_components(k:ℕ)(θ:Fin 4→ℝ)(x δ:ActualPairedRealPoint N)(i j:Fin N):
    let E:=actualSplitCartanEdges θ (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ) i j
    E.re=actualSplitPairedR (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ i j∧
    E.im= -(2*Real.pi)*actualSplitPairedW (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ i j:=by
  dsimp only
  unfold actualSplitCartanEdges
  rw [actual_split_paired_cartan_shifted_pair]
  constructor
  · rfl
  · unfold actualSplitPairedW actualSplitNaturalOccupancy
    field_simp [Real.pi_ne_zero]

theorem actual_split_paired_full_labels(hk:0<k)(θ:Fin 4→ℝ)(Pos:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(x δ:ActualPairedRealPoint N)
    (D:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
    (Phase:∀i:Fin N,actualSplitPairedPhaseGradient k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ)
      (actualSplitAngleCenter θ) x δ i=0)
    (RealEq:∀i:Fin N,actualSplitPairedRealRow k (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) x δ i=0):
    actualSplitIntegerLabel k 0 θ (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ) (actualTriangularPhaseLabels N):=by
  let A:=actualSplitLowerAngle θ
  let B:=actualSplitUpperAngle θ
  let d:=actualSplitAngleCenter θ
  let w:=actualSplitPairedCartan k d x δ
  let W:=actualSplitPairedW A B x δ
  let R:=actualSplitPairedR A B x δ
  have P:actualSplitNaturalParameters A B:=(actual_split_centered_parameters θ Pos Bal).1
  have K:(k:ℝ)≠0:=by exact_mod_cast hk.ne'
  have WL(i:Fin N):2*(∑j:Fin N,W i j)=(N:ℝ)+actualPairedSplitLinear k d δ i:=by
    have H:=Phase i
    change (N:ℝ)-2*(∑j:Fin N,W i j)+actualPairedSplitLinear k d δ i=0 at H
    linarith
  have WC(i:Fin N):∑j:Fin N,W j i=(N:ℝ)-∑j:Fin N,W i j:=by
    simp_rw [show ∀j:Fin N,W j i=1-W i j from actual_split_paired_W_reciprocal A B P x δ D i,Finset.sum_sub_distrib]
    simp
  have RC(i:Fin N):∑j:Fin N,R j i=∑j:Fin N,R i j:=
    sum_congr rfl (fun j _=>actual_split_paired_R_symmetric A B P x δ D i j)
  have ER(i j:Fin N):(actualSplitCartanEdges θ w i j).re=R i j:=
    (actual_split_paired_edge_components k θ x δ i j).1
  have EI(i j:Fin N):(actualSplitCartanEdges θ w i j).im= -(2*Real.pi)*W i j:=
    (actual_split_paired_edge_components k θ x δ i j).2
  have LabelRe(n:ℤ):((n:ℂ)*(2*(Real.pi:ℂ)*I)).re=0:=by simp [Complex.mul_re,Complex.mul_im]
  have LabelIm(n:ℤ):((n:ℂ)*(2*(Real.pi:ℂ)*I)).im=(n:ℝ)*(2*Real.pi):=by simp [Complex.mul_re,Complex.mul_im]
  intro u
  cases u with
  | inl i=>
    change (k:ℂ)*w (.inl i)+∑j:Fin N,actualSplitCartanEdges θ w i j=
      (actualTriangularPhaseLabels N (.inl i):ℂ)*(2*(Real.pi:ℂ)*I)
    apply Complex.ext
    · rw [LabelRe]
      simp only [Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.re_sum,
        Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,zero_mul,mul_zero,sub_zero]
      rw [(actual_split_paired_cartan_left k d x δ i).1]
      simp_rw [ER]
      exact RealEq i
    · rw [LabelIm]
      simp only [actualTriangularPhaseLabels,Sum.elim_inl,Complex.add_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,Complex.im_sum,
        Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,add_zero,zero_add,Int.cast_sub,Int.cast_natCast]
      rw [(actual_split_paired_cartan_left k d x δ i).2]
      simp_rw [EI,←Finset.mul_sum]
      have H:=WL i
      unfold actualPairedSplitLinear at H
      have Q:Real.pi≠0:=Real.pi_ne_zero
      field_simp [K,Q] at H ⊢
      nlinarith [H]
  | inr i=>
    change 0+((k:ℂ)*w (.inr i)+∑j:Fin N,actualSplitCartanEdges θ w j i)=
      (actualTriangularPhaseLabels N (.inr i):ℂ)*(2*(Real.pi:ℂ)*I)
    apply Complex.ext
    · rw [LabelRe]
      simp only [zero_add,Complex.add_re,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.re_sum,
        Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,zero_mul,mul_zero,sub_zero]
      rw [(actual_split_paired_cartan_right k d x δ i).1]
      simp_rw [ER,RC]
      exact RealEq i
    · rw [LabelIm]
      simp only [actualTriangularPhaseLabels,Sum.elim_inr,zero_add,Complex.add_im,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,Complex.im_sum,
        Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
        Complex.I_im,zero_mul,mul_zero,one_mul,mul_one,add_zero,Int.cast_sub,Int.cast_neg,Int.cast_natCast,Int.cast_one]
      rw [(actual_split_paired_cartan_right k d x δ i).2]
      simp_rw [EI,←Finset.mul_sum,WC]
      have H:=WL i
      unfold actualPairedSplitLinear at H
      have Q:Real.pi≠0:=Real.pi_ne_zero
      field_simp [K,Q] at H ⊢
      nlinarith [H]

#print axioms actual_split_paired_full_labels
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
