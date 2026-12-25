import AdS4CFT3.TwistedABJMActualSplitWeightedAdmittance
import AdS4CFT3.TwistedABJMActualWeightedCSLogDetLower
import AdS4CFT3.TwistedABJMActualSplitPhysicalLogDetUpper
/-!
# Actual paired split logarithmic determinant lower budget at N sqrt N

Select a reference color from the genuine original first moment
and self-wall logarithm budget, not from a hypothetical mesh.
Its radial plus wall cost is at most C sqrt N, and its admittance
and inverse local weight have the corresponding controlled
exponential scale. The exact weighted determinant lower bound
retains the sum of all local logarithmic weights, at most
O(N sqrt N). Thus the actual selected logarithmic CS determinant
has a two-sided bound at the physical pressure scale.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {A B d:ℝ} {N k:ℕ}

lemma actual_log_nat_le_two_sqrt(hN:0<N):Real.log (N:ℝ)≤2*Real.sqrt (N:ℝ):=by
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have H:=Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr n0)
  rw [Real.log_sqrt n0.le] at H
  linarith

lemma actual_split_admittance_constant_pos(A B:ℝ)(P:actualSplitNaturalParameters A B):
    0<actualSplitAdmittanceConstant A B:=
  div_pos (sq_pos_of_pos (actual_split_slope_decay_constant_pos A B P))
    (actual_split_diss_floor_pos A B P)

lemma actual_split_reference_row_exists(hN:0<N)(x δ:ActualPairedRealPoint N)(K:ℝ)
    (H:∑i:Fin N,(|x i| + |actualSplitSelfForce A B δ i|)≤(N:ℝ)*K):
    ∃i:Fin N,|x i| + |actualSplitSelfForce A B δ i|≤K:=by
  by_contra! E
  have Z:(∑i:Fin N,K)<∑i:Fin N,(|x i| + |actualSplitSelfForce A B δ i|):=
    sum_lt_sum_of_nonempty ⟨⟨0,hN⟩,mem_univ _⟩ (fun i _=>E i)
  simp [nsmul_eq_mul] at Z
  linarith

theorem actual_split_paired_reference_log_lower(hk:0<k)(hN:0<N)
    (P:actualSplitNaturalParameters A B)(x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N A B)(i0:Fin N):
    let g:=actualSplitPairedSlope A B x δ
    let Q:=actualSplitDissFloor A B
    let C:=actualSplitAdmittanceConstant A B
    let J:=edgeJacobian (k:ℂ) g
    let L:=1+8/(k:ℝ)^2+16*C/(k:ℝ)^2+12/Q
    let r:=|x i0| + |actualSplitSelfForce A B δ i0|;
    -(4*(∑i:Fin N,(|x i| +4* |actualSplitSelfForce A B δ i|))+
      2*(N:ℝ)*(Real.log L+2*Real.log (N:ℝ)+8*r)) ≤ Real.log (‖J.det‖) := by
  dsimp only
  let g:=actualSplitPairedSlope A B x δ
  let Q:=actualSplitDissFloor A B
  let C:=actualSplitAdmittanceConstant A B
  let p:=actualSplitDetWeight A B x δ
  let J:=edgeJacobian (k:ℂ) g
  let r0:=|actualSplitSelfForce A B δ i0|
  let r:=|x i0| +r0
  let M:ℝ:=(N:ℝ)*C*Real.exp (8*r0)
  let L0:ℝ:=1+8/(k:ℝ)^2+16*C/(k:ℝ)^2+12/Q
  let L:ℝ:=1+8/(k:ℝ)^2+2*(N:ℝ)*(8*M/(k:ℝ)^2+6/(Q*(p i0)^2))
  have Q0:0<Q:=actual_split_diss_floor_pos A B P
  have C0:0<C:=actual_split_admittance_constant_pos A B P
  have k0:0<(k:ℝ):=by exact_mod_cast hk
  have n0:0<(N:ℝ):=by exact_mod_cast hN
  have n1:1≤(N:ℝ):=by exact_mod_cast hN
  have r00:0≤r0:=abs_nonneg _
  have rpos:0≤r:=by unfold r; positivity
  have L0pos:0<L0:=by positivity
  have Mpos:0≤M:=by positivity
  have Lpos:0<L:=by positivity
  have p0(i:Fin N):0<p i:=Real.exp_pos _
  have p1(i:Fin N):p i≤1:=by
    unfold p actualSplitDetWeight
    rw [←Real.exp_zero]
    apply Real.exp_le_exp.mpr
    linarith [abs_nonneg (x i),abs_nonneg (actualSplitSelfForce A B δ i)]
  have D(i j):Q*p i*p j≤ -(g i j).im:=actual_split_paired_weighted_D A B P x δ OK i j
  have Adm:(∑j:Fin N,‖g i0 j‖^2/(-(g i0 j).im))≤M:=by
    calc
      _≤∑j:Fin N,C*Real.exp (8*r0)*Real.exp (-|x j-x i0|):=
        sum_le_sum fun j _=>actual_split_paired_admittance_row A B P x δ OK i0 j
      _≤∑_:Fin N,C*Real.exp (8*r0):=by
        apply sum_le_sum
        intro j _
        have H:Real.exp (-|x j-x i0|)≤1:=by
          rw [←Real.exp_zero]
          exact Real.exp_le_exp.mpr (by linarith [abs_nonneg (x j-x i0)])
        simpa only [mul_one] using mul_le_mul_of_nonneg_left H (show 0≤C*Real.exp (8*r0) by positivity)
      _=M:=by simp [M,nsmul_eq_mul,mul_assoc]
  have Z:=actual_paired_logdet_reference_lower hk i0 g p p0 p1 Q Q0 D M Mpos Adm
  change 4*(∑i:Fin N,Real.log (p i))-2*(N:ℝ)*Real.log L≤Real.log ‖J.det‖ at Z
  have qInv:1/(p i0)^2≤Real.exp (8*r):=by
    have E: (p i0)^2=Real.exp (-2*(|x i0|)-8*r0):=by
      unfold p actualSplitDetWeight
      rw [pow_two,←Real.exp_add]
      congr 1
      unfold r0
      ring
    rw [E,one_div,←Real.exp_neg]
    apply Real.exp_le_exp.mpr
    unfold r
    linarith [abs_nonneg (x i0)]
  have E1:1≤Real.exp (8*r):=by
    rw [←Real.exp_zero]
    exact Real.exp_le_exp.mpr (by positivity)
  have Mbound:M≤(N:ℝ)*C*Real.exp (8*r):=by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.exp_le_exp.mpr (by unfold r;linarith [abs_nonneg (x i0)])
  have V1:2*(N:ℝ)*(8*M/(k:ℝ)^2)≤(16*C/(k:ℝ)^2)*(N:ℝ)^2*Real.exp (8*r):=by
    have E:=mul_le_mul_of_nonneg_left Mbound (show 0≤16*(N:ℝ)/(k:ℝ)^2 by positivity)
    convert E using 1 <;>ring
  have V2:2*(N:ℝ)*(6/(Q*(p i0)^2))≤(12/Q)*(N:ℝ)^2*Real.exp (8*r):=by
    have E:=mul_le_mul_of_nonneg_left qInv (show 0≤12*(N:ℝ)/Q by positivity)
    have H:(12*(N:ℝ)/Q)*Real.exp (8*r)≤(12/Q)*(N:ℝ)^2*Real.exp (8*r):=by
      have X:(N:ℝ)≤(N:ℝ)^2:=by nlinarith
      have Z:=mul_le_mul_of_nonneg_right X (show 0≤(12/Q)*Real.exp (8*r) by positivity)
      convert Z using 1 <;>ring
    convert E.trans H using 1 <;>ring
  have V3:1+8/(k:ℝ)^2≤(1+8/(k:ℝ)^2)*(N:ℝ)^2*Real.exp (8*r):=by
    have T:1≤(N:ℝ)^2*Real.exp (8*r):=by
      have Z:=mul_le_mul (show 1≤(N:ℝ)^2 by nlinarith) E1 (by norm_num) (by positivity)
      simpa using Z
    have E:=mul_le_mul_of_nonneg_left T (show 0≤1+8/(k:ℝ)^2 by positivity)
    rw [mul_one] at E
    convert E using 1 <;>ring
  have LL:L≤L0*(N:ℝ)^2*Real.exp (8*r):=by
    unfold L L0
    linarith only [V1,V2,V3]
  have logL:=Real.log_le_log Lpos LL
  rw [Real.log_mul (mul_pos L0pos (sq_pos_of_pos n0)).ne' (Real.exp_pos _).ne',
    Real.log_mul L0pos.ne' (sq_pos_of_pos n0).ne',Real.log_pow,Real.log_exp] at logL
  have LBound:=mul_le_mul_of_nonneg_left logL (show 0≤2*(N:ℝ) by positivity)
  have logp(i:Fin N):Real.log (p i)= -(|x i| +4* |actualSplitSelfForce A B δ i|):=by
    unfold p actualSplitDetWeight
    rw [Real.log_exp]
    ring
  simp_rw [logp,Finset.sum_neg_distrib] at Z
  change -(4*(∑i:Fin N,(|x i| +4* |actualSplitSelfForce A B δ i|))+
      2*(N:ℝ)*(Real.log L0+2*Real.log (N:ℝ)+8*r))≤Real.log ‖J.det‖
  norm_num at LBound
  linarith only [Z,LBound]

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
