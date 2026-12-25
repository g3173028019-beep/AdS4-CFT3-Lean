import AdS4CFT3.TwistedABJMActualSplitHandleWeylKernel
import AdS4CFT3.TwistedABJMActualSplitDiagonalHandleWall
import AdS4CFT3.TwistedABJMActualAllGenusNormalizedLogFactors
/-!
# Exact original active handle with its isolated double wall factors

The true universal genus-three handle is reduced without
discarding any contribution. In this natural chart let Jbar be
the norm of the original multiplicative determinant divided by
the physical weights 2 Dii. The exact finite identity is

 log |handle| = 2 log Jbar
     + Σ_i log((2 Dii)^2 chiral_ii)
     + Σ_{i≠j} actualSplitShortHandleKernel.

The latter is the genuine four-chiral/two-node Weyl observable.
The diagonal factors obey the separate strict/degenerate wall
identities, not a uniform-in-splitting strict wall approximation.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set Finset
variable {N k:ℕ}

def actualSplitPoleRemovedDet(k:ℕ)(θ:Fin 4→ℝ)(x δ:ActualPairedRealPoint N):ℝ:=
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let z:=actualExpCartanLogPoint w
  ‖(originalJacobian k 1 (actualPhysicalAngleFugacity θ) (lowerTuple z) (upperTuple z)).det‖/
    (∏i:Fin N,2*actualSplitDiagonalDiss (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (δ i))

lemma actual_split_diag_diss_pos(a b v:ℝ)(P:actualSplitNaturalParameters a b)
    (V:v∈actualSplitAllowedAngles a b):0<actualSplitDiagonalDiss a b v:=
  actual_split_natural_slope_strict_dissipation a b P _
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)

lemma actual_split_diag_chiral_pos(a b v:ℝ)(P:actualSplitNaturalParameters a b)
    (V:v∈actualSplitAllowedAngles a b):0<actualSplitDiagonalChiral a b v:=by
  have T:=actual_split_natural_trig a b P (actualFixedAngleLogPoint v 0)
    ((actual_split_allowed_angle_strip a b 0 v).mpr V)
  have SI:(actualFixedAngleLogPoint v 0).im=v:=by simp [actualFixedAngleLogPoint,Complex.mul_im]
  rw [SI] at T
  unfold actualSplitDiagonalChiral
  exact mul_pos (mul_pos (by norm_num) (by linarith [T.2.2])) (by linarith [T.2.1])

lemma actual_split_universal_chiral_diag_eq(a b v:ℝ):
    actualSplitUniversalChiral a b (actualFixedAngleLogPoint v 0)=
      (actualSplitDiagonalChiral a b v:ℂ):=by
  have E:actualFixedAngleLogPoint v 0=(v:ℂ)*I:=by simp [actualFixedAngleLogPoint]
  rw [E]
  unfold actualSplitUniversalChiral actualSplitDiagonalChiral
  rw [Complex.sinh_mul_I,←Complex.ofReal_sin]
  simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_ofNat]
  calc
    _= - (I*I)* (4*((Real.sin a:ℂ)-Real.sin v)*((Real.sin b:ℂ)+Real.sin v)):=by ring
    _=_:=by rw [Complex.I_mul_I,neg_neg,one_mul]

theorem actual_split_full_cartan_normalized_handle(k:ℕ)(θ:Fin 4→ℝ)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)
    (x δ:ActualPairedRealPoint N):
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    let z:=actualExpCartanLogPoint w
    let Y:=actualPhysicalAngleFugacity θ
    handleElement k 1 Y (lowerTuple z) (upperTuple z)=
      (physicalGaugeFactor k 1 Y z)^2*
        (∏i:Fin N,∏j:Fin N,actualSplitUniversalChiral (actualSplitLowerAngle θ)
          (actualSplitUpperAngle θ) (actualFixedAngleLogPoint (actualPairedAngleAvg δ i j)
            (actualPairedRadialDiff x i j))) :=by
  dsimp only
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  have H:handleElement k 1 Y (lowerTuple z) (upperTuple z)=
      (physicalGaugeFactor k 1 Y z)^2*
      ((-1:ℂ)^(N*N)*chiralNumerator Y (lowerTuple z) (upperTuple z)/
        (cartanWeight (lowerTuple z) (upperTuple z))^2):=by
    unfold physicalGaugeFactor handleElement fullDenominator
    simp only [Fintype.card_fin,Nat.pow_two,div_pow,mul_pow]
    ring
  rw [H,show (-1:ℂ)^(N*N)*chiralNumerator Y (lowerTuple z) (upperTuple z)/
        (cartanWeight (lowerTuple z) (upperTuple z))^2=_
      from actual_split_universal_chiral_physical_product θ Bal w]
  change (physicalGaugeFactor k 1 Y z)^2*(∏i:Fin N,∏j:Fin N,actualSplitUniversalChiral (actualSplitLowerAngle θ) (actualSplitUpperAngle θ) (actualSplitShiftedPair θ w i j))=_
  unfold w
  simp_rw [actual_split_paired_cartan_shifted_pair]
  rfl

theorem actual_split_full_short_handle(k:ℕ)(θ:Fin 4→ℝ)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:∑a:Fin 4,θ a=2*Real.pi)
    (x δ:ActualPairedRealPoint N)
    (OK:δ∈actualSplitPairedAllowed N (actualSplitLowerAngle θ) (actualSplitUpperAngle θ))
    (Act:ActiveOriginalVacuum k 1 (actualPhysicalAngleFugacity θ)
      (actualExpCartanLogPoint (actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ))):
    let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
    let z:=actualExpCartanLogPoint w
    let Y:=actualPhysicalAngleFugacity θ
    let a:=actualSplitLowerAngle θ
    let b:=actualSplitUpperAngle θ
    Real.log ‖handleElement k 1 Y (lowerTuple z) (upperTuple z)‖=
      2*Real.log (actualSplitPoleRemovedDet k θ x δ)+
      ∑i:Fin N,Real.log (actualSplitDoubleWallResidue a b (δ i))+
      ∑i:Fin N,∑j∈univ.erase i,actualSplitShortHandleKernel a b
        (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) ((δ j-δ i)/2):=by
  dsimp only
  let w:=actualSplitPairedCartan k (actualSplitAngleCenter θ) x δ
  let z:=actualExpCartanLogPoint w
  let Y:=actualPhysicalAngleFugacity θ
  let a:=actualSplitLowerAngle θ
  let b:=actualSplitUpperAngle θ
  let F(i j:Fin N):ℂ:=actualSplitUniversalChiral a b
    (actualFixedAngleLogPoint (actualPairedAngleAvg δ i j) (actualPairedRadialDiff x i j))
  let wt : Fin N→ℝ := fun i=>2*actualSplitDiagonalDiss a b (δ i)
  let ch : Fin N→ℝ := fun i=>actualSplitDiagonalChiral a b (δ i)
  let J:ℂ:=(originalJacobian k 1 Y (lowerTuple z) (upperTuple z)).det
  let G:=physicalGaugeFactor k 1 Y z
  have Param:actualSplitNaturalParameters a b:=(actual_split_centered_parameters θ P Bal).1
  have WP(i:Fin N):0 < wt i:=mul_pos (by norm_num) (actual_split_diag_diss_pos a b _ Param (OK i))
  have CP(i:Fin N):0 < ch i:=actual_split_diag_chiral_pos a b _ Param (OK i)
  have FN(i j:Fin N):F i j≠0:=actual_split_universal_chiral_nonzero a b Param _
    ((actual_split_allowed_angle_strip a b _ _).mpr (actual_split_paired_angle_allowed_avg a b δ OK i j))
  have JN:J≠0:=by
    intro E
    apply Act.2
    change handleElement k 1 Y (lowerTuple z) (upperTuple z)=0
    unfold handleElement
    rw [show (originalJacobian k 1 Y (lowerTuple z) (upperTuple z)).det=0 from E]
    simp
  have R:actualLogChartRegular Y w:=Act.1.2.2.1
  have X:actualLogChartDistinct w:=⟨Act.1.1,Act.1.2.1⟩
  have GN:G≠0:=active_physicalGaugeFactor_nonzero Act
  have Diag(i:Fin N):Real.log ‖F i i‖=Real.log (ch i):=by
    unfold F
    rw [show actualPairedAngleAvg δ i i=δ i by unfold actualPairedAngleAvg;ring,
      show actualPairedRadialDiff x i i=0 by simp [actualPairedRadialDiff],
      actual_split_universal_chiral_diag_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (CP i)]
  have Dlog:Real.log ‖J‖=Real.log (actualSplitPoleRemovedDet k θ x δ)+∑i:Fin N,Real.log (wt i):=by
    change _=Real.log (‖J‖/(∏i:Fin N,wt i))+_
    rw [Real.log_div (norm_ne_zero_iff.mpr JN) (prod_pos (fun i _=>WP i)).ne',
      Real.log_prod (fun i _=>(WP i).ne')]
    ring
  have CW(i:Fin N):Real.log (actualSplitDoubleWallResidue a b (δ i))=
      2*Real.log (wt i)+Real.log (ch i):=by
    change Real.log ((wt i)^2*ch i)=_
    rw [Real.log_mul (pow_ne_zero _ (WP i).ne') (CP i).ne',Real.log_pow]
    norm_num
  have FC:(∑i:Fin N,∑j:Fin N,Real.log ‖F i j‖)=
      (∑i:Fin N,Real.log (ch i))+(∑i:Fin N,∑j∈univ.erase i,Real.log ‖F i j‖):=by
    have E(i:Fin N):(∑j:Fin N,Real.log ‖F i j‖)=
        Real.log (ch i)+∑j∈univ.erase i,Real.log ‖F i j‖:=by
      rw [←sum_erase_add _ _ (mem_univ i),Diag]
      ring
    simp_rw [E,sum_add_distrib]
  have WeylSplit:
      actualVectorLogSum (lowerTuple z)+actualVectorLogSum (upperTuple z)=
      ∑i:Fin N,∑j∈univ.erase i,Real.log (actualSplitWeylCore (x j-x i) ((δ j-δ i)/2)):=by
    unfold actualVectorLogSum
    have E(t:Fin N→ℂ)(i:Fin N):(∑j:Fin N,Real.log ‖vectorEntry t i j‖)=
        ∑j∈univ.erase i,Real.log ‖vectorEntry t i j‖:=by
      rw [←sum_erase_add _ _ (mem_univ i)]
      simp [vectorEntry]
    simp_rw [E,←sum_add_distrib]
    have L(i:Fin N):(∑j∈univ.erase i,
        (Real.log ‖vectorEntry (lowerTuple z) i j‖+
          Real.log ‖vectorEntry (upperTuple z) i j‖))=
        ∑j∈univ.erase i,((x j-x i)+Real.log (actualSplitWeylCore (x j-x i) ((δ j-δ i)/2))):=by
      exact sum_congr rfl (fun j hj=>actual_split_weyl_pair_log k (actualSplitAngleCenter θ)
        x δ i j (ne_of_mem_erase hj).symm X)
    simp_rw [L,sum_add_distrib]
    rw [actual_split_offdiag_radial_sum,zero_add]
  have Q:Real.log ‖handleElement k 1 Y (lowerTuple z) (upperTuple z)‖=
      2*Real.log ‖G‖+∑i:Fin N,∑j:Fin N,Real.log ‖F i j‖:=by
    rw [actual_split_full_cartan_normalized_handle k θ Bal x δ]
    change Real.log ‖G^2*(∏i:Fin N,∏j:Fin N,F i j)‖=_
    rw [norm_mul,norm_pow,Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr GN))
      (norm_ne_zero_iff.mpr (prod_ne_zero_iff.mpr (fun i _=>prod_ne_zero_iff.mpr (fun j _=>FN i j)))),
      Real.log_pow,complex_log_norm_prod _ _ (fun i _=>prod_ne_zero_iff.mpr (fun j _=>FN i j))]
    congr 1
    exact sum_congr rfl (fun i _=>complex_log_norm_prod _ _ (fun j _=>FN i j))
  change _=2*Real.log (actualSplitPoleRemovedDet k θ x δ)+
    (∑i:Fin N,Real.log (actualSplitDoubleWallResidue a b (δ i)))+
    ∑i:Fin N,∑j∈univ.erase i,actualSplitShortHandleKernel a b
      (actualPairedRadialDiff x i j) (actualPairedAngleAvg δ i j) ((δ j-δ i)/2)
  rw [Q,show Real.log ‖G‖=_
    from actual_gauge_log_modulus_expansion w R X JN,FC]
  change 2*(Real.log ‖J‖-actualVectorLogSum (lowerTuple z)-actualVectorLogSum (upperTuple z))+_ =_
  rw [show Real.log ‖J‖-actualVectorLogSum (lowerTuple z)-actualVectorLogSum (upperTuple z)=
      Real.log ‖J‖-(actualVectorLogSum (lowerTuple z)+actualVectorLogSum (upperTuple z)) by ring,
    WeylSplit,Dlog]
  simp_rw [CW,sum_add_distrib,←mul_sum]
  unfold actualSplitShortHandleKernel
  change _=2*Real.log (actualSplitPoleRemovedDet k θ x δ)+_+
    ∑i:Fin N,∑j∈univ.erase i,(Real.log ‖F i j‖-
      2*Real.log (actualSplitWeylCore (x j-x i) ((δ j-δ i)/2)))
  simp_rw [sum_sub_distrib,←mul_sum]
  ring

#print axioms actual_split_full_short_handle
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
