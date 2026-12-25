import AdS4CFT3.SpinCartan
/-! Normalize the actual traceless flavor rotation in the real
Killing-spinor metric. Its generator is precisely the unit so(N)
plane in the previously computed unitary supercharge inequalities. -/
noncomputable section
namespace AdS4CFT3.SpinCartanFrame
open HopfClifford HopfSpinCover HopfMajorana SpinCartan SpinTriality
open FockSpinMetric KillingSuperalgebra BivectorLift SphereSpinConnection
open Orthosymplectic InternalKillingBracket BPSSquares Matrix
open scoped ComplexConjugate
def frame (k : ℕ) : Frame (Label k 0) := ![coords k 0 (first k),coords k 0 (second k)]
private theorem low_ne : low≠high := by decide

private theorem first_low (k : ℕ) : (first k).val low=(c:ℂ) := by simp [first,pair,Complex.real_smul]
private theorem second_low (k : ℕ) : (second k).val low=(c:ℂ)*Complex.I := by simp [second,pair,Complex.real_smul]

theorem orthonormal (k : ℕ) : frame k*(frame k).transpose=1 := by
  have mm (u v : RealSpin k 0) : (∑ a,coords k 0 u a*coords k 0 v a)=h u.val v.val:=metric_coords _ _ _ _
  have e:=pair_coords k (first k);have f:=pair_coords k (second k)
  rw [first_low] at e;rw [second_low] at f
  simp only [Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.mul_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one,c_square] at e f
  ext i j; rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply];fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply,frame,mm,e.1,e.2,f.1,f.2]

theorem plane_matrix (k : ℕ) :
    planeCharge (frame k)=wedge (coords k 0 (first k)) (coords k 0 (second k)) := by
  ext i j
  rw [planeCharge,Matrix.mul_apply]; simp only [Fin.sum_univ_two,Matrix.mul_apply,Matrix.transpose_apply]; simp [frame,plane,planeZ,asR,wedge,Matrix.vecMulVec_apply];ring

theorem action_wedge (k : ℕ) (w : RealSpin k 0) :
    lift cartan w.val=h (second k).val w.val • (first k).val-h (first k).val w.val • (second k).val := by
  obtain ⟨he₁,he₂⟩:=pair_coords k w
  obtain ⟨hχ,hJ⟩:=fixed_realWeyl w
  funext s;rw [SpinCartan.action w.val hχ,he₁,he₂]
  change _=((2*c*(w.val low).im:ℝ):ℂ)*((c:ℂ)*pair 1 s)-((2*c*(w.val low).re:ℝ):ℂ)*((c:ℂ)*pair Complex.I s)
  by_cases hl:s=low
  · subst s;simp only [pair,if_pos rfl,if_true,mul_one]
    apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,if_true,mul_zero,zero_mul,mul_one,one_mul,sub_zero,add_zero,zero_add,neg_zero,neg_neg]
    · linear_combination -(w.val low).im*c_square
    · linear_combination (w.val low).re*c_square
  · by_cases hh:s=high
    · subst s;rw [if_neg (Ne.symm low_ne),if_pos rfl,high_coord w.val hJ]
      simp only [pair,if_neg (Ne.symm low_ne),if_pos rfl,if_true,map_one,Complex.conj_I,neg_neg]
      apply Complex.ext <;> simp only [Complex.neg_re,Complex.neg_im,Complex.mul_re,Complex.mul_im,
        Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
        Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,mul_zero,zero_mul,mul_one,
        one_mul,sub_zero,add_zero,zero_add,neg_zero,neg_neg]
      · linear_combination (w.val low).im*c_square
      · linear_combination (w.val low).re*c_square
    · simp [pair,hl,hh]

/-- Exactly the unit-plane observable R entering the positive supercharge
squares, not an arbitrary multiple of the Cartan generator. -/
theorem physical_plane (k : ℕ) (w : RealSpin k 0) :
    lift cartan w.val=((coords k 0).symm (planeCharge (frame k) *ᵥ coords k 0 w)).val := by
  rw [action_wedge,plane_matrix,←coord_wedge,LinearEquiv.symm_apply_apply];rfl

theorem angular_components (x : Vec) (j : Slot) :
    cartan x (j,false)= -speed j*x (j,true) ∧ cartan x (j,true)=speed j*x (j,false) := by
  have a (l : Slot) : TrialityTable.a (planeId l)=(l,false) := by revert l;decide
  have b (l : Slot) : TrialityTable.b (planeId l)=(l,true) := by revert l;decide
  simp only [cartan,LinearMap.sum_apply,LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,BivectorLift.generator,LinearMap.coe_mk,AddHom.coe_mk,a,b,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,unit,Pi.single_apply,Prod.mk.injEq,Bool.false_eq_true,Bool.true_eq_false,and_false,
    and_true,if_false,if_true,mul_ite,mul_one,mul_zero,sub_zero,zero_sub,mul_neg,
    ←Finset.sum_neg_distrib,Finset.sum_ite_eq,Finset.mem_univ,neg_mul]
  simp [Finset.sum_neg_distrib]

end AdS4CFT3.SpinCartanFrame
#print axioms AdS4CFT3.SpinCartanFrame.physical_plane
