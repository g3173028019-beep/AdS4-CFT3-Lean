import AdS4CFT3.TwistedABJMActualSplitDissipationRowRatio
import AdS4CFT3.TwistedABJMActualPairedJacobianDissipation
import Mathlib.Analysis.Matrix.PosDef
/-!
# True angular determinant has no remaining wall rate

For the actual split-paired signless block H, extract its
physical diagonal weights w_i=2Dii. The normalized block
is exactly I plus a positive semidefinite off-diagonal
signless block. The newly proved true all-split row ratio
bounds its trace. Thus H.det/prod w_i lies in [1,(1+C N²/2)^N]
without any angular interior or radial clearance premise.
-/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Matrix Complex Finset
variable {N:ℕ}

def pairedOffSlope(g:Fin N→Fin N→ℂ)(i j:Fin N):ℂ:=if i=j then 0 else g i j

def pairedSelfWeight(g:Fin N→Fin N→ℂ)(i:Fin N):ℝ:=2*pairedEdgeD g i i

def pairedSelfScale(g:Fin N→Fin N→ℂ):RealPairMatrix N:=
  diagonal (fun i=>(Real.sqrt (pairedSelfWeight g i))⁻¹)

def pairedNormalizedH(g:Fin N→Fin N→ℂ):RealPairMatrix N:=
  pairedSelfScale g*pairedCSH g*pairedSelfScale g

theorem paired_H_self_off_split(g:Fin N→Fin N→ℂ):
    pairedCSH g=diagonal (pairedSelfWeight g)+pairedCSH (pairedOffSlope g):=by
  have Off(i j:Fin N):pairedEdgeD (pairedOffSlope g) i j=
      if i=j then 0 else pairedEdgeD g i j:=by
    unfold pairedEdgeD pairedOffSlope
    simp only [Matrix.of_apply]
    split_ifs <;>simp_all
  have Row(i:Fin N):(∑j:Fin N,pairedEdgeD g i j)=
      pairedEdgeD g i i+∑j:Fin N,pairedEdgeD (pairedOffSlope g) i j:=by
    rw [←sum_erase_add _ _ (mem_univ i),←sum_erase_add (f:=fun j=>pairedEdgeD (pairedOffSlope g) i j) _ (mem_univ i),
      Off i i,if_pos rfl,add_zero]
    have E:(∑j∈univ.erase i,pairedEdgeD (pairedOffSlope g) i j)=∑j∈univ.erase i,pairedEdgeD g i j:=
      sum_congr rfl (fun j hj=>by rw [Off,if_neg (ne_of_mem_erase hj).symm])
    rw [E]
    ring
  ext i j
  by_cases h:i=j
  · subst j
    simp only [pairedCSH,Matrix.add_apply,Matrix.diagonal_apply_eq,pairedSelfWeight,Row,Off,if_true,add_zero]
    ring
  · simp [pairedCSH,Matrix.add_apply,Matrix.diagonal_apply,h,Off]

theorem paired_H_off_posSemidef(g:Fin N→Fin N→ℂ)
    (P:∀i j,g j i= -star (g i j))(D:∀i j,0<pairedEdgeD g i j):
    (pairedCSH (pairedOffSlope g)).PosSemidef:=by
  have sym(i j:Fin N):pairedOffSlope g j i= -star (pairedOffSlope g i j):=by
    by_cases h:i=j
    · simp [pairedOffSlope,h]
    · rw [pairedOffSlope,if_neg (Ne.symm h),pairedOffSlope,if_neg h,P]
  have pos(i j:Fin N):0≤pairedEdgeD (pairedOffSlope g) i j:=by
    unfold pairedEdgeD pairedOffSlope
    simp only [Matrix.of_apply]
    split_ifs with h
    · simp
    · exact (D i j).le
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨paired_H_hermitian _ sym,?_⟩
  intro v
  change 0≤v ⬝ᵥ (pairedCSH (pairedOffSlope g)*ᵥv)
  rw [paired_H_energy _ sym]
  exact div_nonneg (sum_nonneg (fun i _=>sum_nonneg (fun j _=>mul_nonneg (pos i j) (sq_nonneg _)))) (by norm_num)

theorem paired_H_normalized_split(g:Fin N→Fin N→ℂ)
    (D:∀i j,0<pairedEdgeD g i j):
    pairedNormalizedH g=1+pairedSelfScale g*pairedCSH (pairedOffSlope g)*pairedSelfScale g:=by
  unfold pairedNormalizedH
  rw [paired_H_self_off_split,Matrix.mul_add,Matrix.add_mul]
  have E:pairedSelfScale g*diagonal (pairedSelfWeight g)*pairedSelfScale g=1:=by
    unfold pairedSelfScale
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h:i=j
    · subst j
      simp only [Matrix.diagonal_apply_eq,Pi.mul_apply,Matrix.one_apply_eq]
      have WP:0<pairedSelfWeight g i:=mul_pos (by norm_num) (D i i)
      have SQ:=Real.sq_sqrt WP.le
      field_simp [Real.sqrt_ne_zero'.mpr WP]
      nlinarith
    · simp [Matrix.diagonal_apply,Matrix.one_apply,h]
  rw [E]

theorem paired_H_normalized_factor(g:Fin N→Fin N→ℂ)
    (D:∀i j,0<pairedEdgeD g i j):
    (pairedCSH g).det=(∏i:Fin N,pairedSelfWeight g i)*(pairedNormalizedH g).det:=by
  unfold pairedNormalizedH
  rw [Matrix.det_mul,Matrix.det_mul]
  have E:(∏i:Fin N,pairedSelfWeight g i)*(pairedSelfScale g).det*(pairedSelfScale g).det=1:=by
    unfold pairedSelfScale
    rw [Matrix.det_diagonal,←Finset.prod_mul_distrib,←Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro i _
    have WP:0<pairedSelfWeight g i:=mul_pos (by norm_num) (D i i)
    have SQ:=Real.sq_sqrt WP.le
    field_simp [Real.sqrt_ne_zero'.mpr WP]
    nlinarith
  calc
    _=1*(pairedCSH g).det:=by ring
    _=_:=by rw [←E];ring

private theorem paired_one_plus_det_bound(M:RealPairMatrix N)(H:M.PosSemidef):
    1≤(1+M).det ∧ (1+M).det≤(1+M.trace)^N:=by
  let U:=H.isHermitian.eigenvectorUnitary
  have E:M=Unitary.conjStarAlgAut ℝ _ U (Matrix.diagonal H.isHermitian.eigenvalues):=by
    simpa [U] using H.isHermitian.spectral_theorem
  have P:(1+M).det=∏i:Fin N,(1+H.isHermitian.eigenvalues i):=by
    conv_lhs=>rw [E]
    rw [←map_one (Unitary.conjStarAlgAut ℝ _ U),←map_add]
    rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul,Matrix.det_mul,mul_right_comm,←Matrix.det_mul,
      show (U:RealPairMatrix N)*star (U:RealPairMatrix N)=1 from U.2.2,Matrix.det_one,one_mul,
      ←Matrix.diagonal_one,Matrix.diagonal_add,Matrix.det_diagonal]
  have T:M.trace=∑i:Fin N,H.isHermitian.eigenvalues i:=by simpa using H.isHermitian.trace_eq_sum_eigenvalues
  rw [P,T]
  constructor
  · exact Finset.one_le_prod₀ (fun i _=>by linarith [H.eigenvalues_nonneg i])
  · have Q:(1+∑i:Fin N,H.isHermitian.eigenvalues i)^N=
        ∏i:Fin N,(1+∑j:Fin N,H.isHermitian.eigenvalues j):=by simp
    rw [Q]
    apply prod_le_prod₀
    · intro i _
      linarith [H.eigenvalues_nonneg i]
    · intro i hi
      linarith [single_le_sum (fun j _=>H.eigenvalues_nonneg j) hi]

theorem paired_normalized_angular_polynomial(g:Fin N→Fin N→ℂ)
    (P:∀i j,g j i= -star (g i j))(D:∀i j,0<pairedEdgeD g i j)
    (C:ℝ)(C0:0≤C)(Row:∀i j,pairedEdgeD g i j≤C*pairedEdgeD g i i):
    1≤(pairedNormalizedH g).det∧
      (pairedNormalizedH g).det≤(1+(N:ℝ)^2*C/2)^N:=by
  let S:=pairedSelfScale g
  let M:=S*pairedCSH (pairedOffSlope g)*S
  have Sym:Sᴴ=S:=by
    ext i j
    simp [S,pairedSelfScale,Matrix.diagonal_apply,eq_comm]
    split_ifs <;>simp_all
  have MP:M.PosSemidef:=by
    have H:=(paired_H_off_posSemidef g P D).mul_mul_conjTranspose_same S
    rwa [Sym] at H
  have T:pairedNormalizedH g=1+M:=paired_H_normalized_split g D
  have TR:M.trace≤(N:ℝ)^2*C/2:=by
    unfold M S pairedSelfScale
    rw [Matrix.trace]
    simp only [Matrix.diag_apply,Matrix.diagonal_mul,Matrix.mul_diagonal]
    have Diag(i:Fin N):pairedCSH (pairedOffSlope g) i i=
        ∑j:Fin N,pairedEdgeD (pairedOffSlope g) i j:=by
      simp [pairedCSH,pairedEdgeD,pairedOffSlope]
    have R(i:Fin N):(∑j:Fin N,pairedEdgeD (pairedOffSlope g) i j)≤
        (N:ℝ)*C*pairedEdgeD g i i:=by
      calc
        _≤∑_j:Fin N,C*pairedEdgeD g i i:=by
          apply sum_le_sum
          intro j _
          by_cases h:i=j
          · subst j
            simpa [pairedEdgeD,pairedOffSlope] using mul_nonneg C0 (D i i).le
          · simpa [pairedEdgeD,pairedOffSlope,h] using Row i j
        _=_:=by simp [nsmul_eq_mul];ring
    calc
      _≤∑_i:Fin N,(N:ℝ)*C/2:=by
        apply sum_le_sum
        intro i _
        have WP:0<pairedSelfWeight g i:=mul_pos (by norm_num) (D i i)
        have SQ:=Real.sq_sqrt WP.le
        rw [Diag]
        calc
          _=(∑j:Fin N,pairedEdgeD (pairedOffSlope g) i j)/pairedSelfWeight g i:=by
            field_simp [Real.sqrt_ne_zero'.mpr WP,WP.ne']
            rw [SQ]
            ring
          _≤_:=by
            apply (div_le_iff₀ WP).mpr
            unfold pairedSelfWeight
            nlinarith [R i]
      _=_:=by simp [nsmul_eq_mul];ring
  rw [T]
  obtain ⟨L,U⟩:=paired_one_plus_det_bound M MP
  refine ⟨L,U.trans ?_⟩
  have M0:0≤M.trace:=MP.trace_nonneg
  exact pow_le_pow_left₀ (by linarith) (add_le_add le_rfl TR) _

theorem actual_split_normalized_angular_factor(a b:ℝ)(P:actualSplitNaturalParameters a b)
    (x δ:ActualPairedRealPoint N)(OK:δ∈actualSplitPairedAllowed N a b):
    let g:=actualSplitPairedSlope a b x δ
    (pairedCSH g).det=(∏i:Fin N,pairedSelfWeight g i)*(pairedNormalizedH g).det∧
      1≤(pairedNormalizedH g).det∧
      (pairedNormalizedH g).det≤(1+(N:ℝ)^2*actualSplitAngularRowRatio a b/2)^N:=by
  dsimp only
  have D:∀i j,0<pairedEdgeD (actualSplitPairedSlope a b x δ) i j:=
    actual_split_paired_slope_dissipates a b P x δ OK
  refine ⟨paired_H_normalized_factor _ D,?_⟩
  apply paired_normalized_angular_polynomial _ (actual_split_paired_slope_anti a b x δ) D
      (actualSplitAngularRowRatio a b)
  · unfold actualSplitAngularRowRatio
    have R:0≤max (a/b) (b/a):=(div_nonneg P.1.le P.2.2.1.le).trans (le_max_left ..)
    positivity
  · exact actual_split_dissipation_row_ratio a b P x δ OK

#print axioms actual_split_normalized_angular_factor
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
