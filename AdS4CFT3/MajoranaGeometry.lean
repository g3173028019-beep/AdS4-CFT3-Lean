import AdS4CFT3.ElevenClifford

/-! The invariant charge form in the eleven-dimensional current is
genuinely alternating and nondegenerate on the real spinor fibers,
including every deck-fixed submodule. Its vector bilinear is symmetric
before any symmetrization convention is chosen. -/
noncomputable section
namespace AdS4CFT3.MajoranaGeometry
open Geometry GravitinoClifford HopfClifford SphereSpinConnection FockSpinMetric AdSSymplectic
open ElevenCurrent ElevenClifford Matrix

theorem transpose_form (M : RMat) (U V : FullSpin) : form M U V=form M.transpose V U := by
  unfold form;rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
  apply Finset.sum_congr rfl;intro j _;rw [Matrix.transpose_apply,h_comm]

private theorem neg_form (M : RMat) (U V : FullSpin) : form (-M) U V= -form M U V := by
  simp only [form,Matrix.neg_apply,neg_mul,Finset.sum_neg_distrib]

theorem alternating (n : Ambient) (U V : FullSpin) : majorana n U V= -majorana n V U := by
  rw [majorana,transpose_form (conjugation n),conjugation_skew,neg_form]

private theorem hpos (v : Spinor) : 0≤h v v := Finset.sum_nonneg fun _ _=> real_inner_self_nonneg

private theorem hdef (v : Spinor) (hv : h v v=0) : v=0 := by
  funext s;exact (inner_self_eq_zero (𝕜:=ℝ)).mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun (j : State) (_ : j∈Finset.univ) => real_inner_self_nonneg (x:=v j))).mp hv s (Finset.mem_univ s))

private theorem euclidean (U V : FullSpin) : form 1 U V=∑ i,h (U i) (V i) := by
  simp [form,Matrix.one_apply,ite_mul]

private theorem transposed (M : RMat) (U V : FullSpin) : form M U V=form 1 (act M.transpose U) V := by
  rw [transpose_form (1:RMat),Matrix.transpose_one,form_act,Matrix.one_mul,←transpose_form M]

/-- An explicit inverse; no unproved invertibility of the charge
matrix, nor a positivity hypothesis on the Lorentzian form, is used. -/
def cinv (n : Ambient) : RMat := -(AdSSpinConnection.slash n*Ω)

theorem cinv_right (n : Ambient) (hn : B n n= -1) : conjugation n*cinv n=1 := by
  simp only [conjugation,cinv,Matrix.neg_mul,Matrix.mul_neg,neg_neg]
  calc (Ω*AdSSpinConnection.slash n)*(AdSSpinConnection.slash n*Ω)=
          Ω*(AdSSpinConnection.slash n*AdSSpinConnection.slash n)*Ω := by simp only [Matrix.mul_assoc]
       _ = _ := by rw [AdSSpinConnection.slash_square,hn,neg_one_smul,Matrix.mul_neg,Matrix.mul_one,Matrix.neg_mul,omega_square,neg_neg]

/-- Nondegenerate on any of the true Spin(8) real submodules; in
particular take W to be the Majorana-Weyl fiber or its deck-invariant
Killing spinor subspace. -/
theorem nondegenerate (n : Ambient) (hn : B n n= -1) (W : Submodule ℝ Spinor) (U : FullSpin)
    (hU : ∀ i,U i∈W) (hz : ∀ V : FullSpin,(∀ j,V j∈W)→majorana n U V=0) : U=0 := by
  let V:=act (conjugation n).transpose U
  have hv (j : Fiber) : V j∈W := Submodule.sum_mem W (fun i _=>W.smul_mem _ (hU i))
  have hh:=hz V hv
  change form (conjugation n) U V=0 at hh
  rw [transposed,euclidean] at hh
  have hv0 : V=0 := by
    funext i;apply hdef;exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _=>hpos (V j))).mp hh i (Finset.mem_univ i)
  have he:=congrArg (fun X:FullSpin => L (cinv n).transpose X) hv0
  change (L (cinv n).transpose*L (conjugation n).transpose) U=L (cinv n).transpose 0 at he
  rw [←L_mul,←Matrix.transpose_mul,cinv_right n hn,Matrix.transpose_one,L_one,map_zero] at he
  exact he

theorem external_symmetry (n x : Ambient) (hx : B n x=0) :
    (Ω*AdSSpinConnection.effective n x).transpose=Ω*AdSSpinConnection.effective n x := by
  calc _= (AdSSpinConnection.slash x).transpose*((AdSSpinConnection.slash n).transpose*Ω) := by
         simp only [AdSSpinConnection.effective,Matrix.mul_neg,Matrix.transpose_neg,Matrix.transpose_mul,
           omega_skew,Matrix.mul_neg,neg_neg,Matrix.mul_assoc]
       _=Ω*(AdSSpinConnection.slash x*AdSSpinConnection.slash n) := by
         rw [sympl_self,←Matrix.mul_assoc,sympl_self,Matrix.mul_assoc]
       _=_ := by rw [AdSSpinConnection.effective_flux n x hx]

theorem vector_symmetric (n : Ambient) (hn : B n n= -1) (m : Vec) (x : Ambient) (hx : B n x=0)
    (y : Vec) (hy : dot m y=0) (U V : FullSpin) :
    majorana n U (ElevenCurrent.gamma n m x y V)=majorana n V (ElevenCurrent.gamma n m x y U) := by
  rw [clifford_split n hn,clifford_split n hn]
  exact congrArg₂ (·+·) ((transpose_form (Ω*AdSSpinConnection.effective n x) U V).trans
    (congrArg (fun M=>form M V U) (external_symmetry n x hx)))
    (ElevenCurrent.internal_symmetric m y hy V U)

/-- The usual unaveraged Majorana vector current of any two supersymmetry parameters. -/
theorem unaveraged_current (n : Ambient) (hn : B n n= -1) (m : Vec) (x : Ambient) (hx : B n x=0)
    (y : Vec) (hy : dot m y=0) (U V : FullSpin) :
    current n m x y U V=majorana n U (ElevenCurrent.gamma n m x y V) := by
  rw [current,vector_symmetric n hn m x hx y hy V U];ring

end AdS4CFT3.MajoranaGeometry
#print axioms AdS4CFT3.MajoranaGeometry.nondegenerate
#print axioms AdS4CFT3.MajoranaGeometry.unaveraged_current
