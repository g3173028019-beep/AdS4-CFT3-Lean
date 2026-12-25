import AdS4CFT3.S3CoulombSaddle
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Matrix.Normed
/-! # Root-pair determinant of the actual unitary Cartan-orbit change of variables
The slice coordinates use real diagonal entries and Re/Im for each strictly
upper entry. This proves a *local* real Jacobian, not an absolute quotient
Haar volume or a global change-of-variables theorem. -/
noncomputable section
namespace AdS4CFT3.OneLoop.Weyl
open AdS4CFT3.OneLoop.BPS Matrix Complex NormedSpace
open scoped Matrix Matrix.Norms.Operator
abbrev Root (n:ℕ):=Σi:Fin n,{j:Fin n // i<j}
abbrev Ax (n:ℕ):=Fin n ⊕ (Root n ⊕ Root n)
abbrev Co (n:ℕ):=Ax n→ℝ
def up {n:ℕ} (z:Co n) (r:Root n):ℂ:=(z (.inr (.inl r)):ℂ)+Complex.I*z (.inr (.inr r))
def skew {n:ℕ}(z:Co n):CM n := fun i j=>
  if h : i < j then up z ⟨i,j,h⟩ else if g : j < i then -star (up z ⟨j,i,g⟩) else 0
theorem skew_real {n:ℕ}(z:Co n):(skew z)ᴴ= -skew z := by
  apply Matrix.ext;intro i j
  rcases lt_trichotomy i j with h|rfl|h
  · simp [skew,Matrix.conjTranspose_apply,h,h.not_gt]
  · simp [skew,Matrix.conjTranspose_apply]
  · simp [skew,Matrix.conjTranspose_apply,h,h.not_gt]
def dmat {n:ℕ} (s:Fin n→ℝ):CM n:=Matrix.diagonal (fun i=>(s i:ℂ))
def cart {n:ℕ} (z:Co n):CM n:=dmat (fun i=>z (.inl i))
def read {n:ℕ}(A:CM n):Co n
  | .inl i => (A i i).re
  | .inr (.inl r)=> (A r.1 r.2.val).re
  | .inr (.inr r)=> (A r.1 r.2.val).im
def skewL (n:ℕ):Co n→ₗ[ℝ]CM n where
  toFun:=skew
  map_add' x y:=by
    apply Matrix.ext;intro i j
    change skew (x+y) i j=skew x i j+skew y i j
    unfold skew;split_ifs <;> simp [up,add_mul,mul_add] <;> ring
  map_smul' a x:=by
    apply Matrix.ext;intro i j
    change skew (a • x) i j=(a:ℂ)*skew x i j
    unfold skew;split_ifs <;> simp [up,Complex.real_smul] <;> ring
def cartL (n:ℕ):Co n→ₗ[ℝ]CM n where
  toFun:=cart
  map_add' x y:=by
    apply Matrix.ext;intro i j
    by_cases h:i=j <;> simp [cart,dmat,Matrix.diagonal_apply,h]
  map_smul' a x:=by
    apply Matrix.ext;intro i j
    by_cases h:i=j <;> simp [cart,dmat,Matrix.diagonal_apply,h,Complex.real_smul]
def readL (n:ℕ):CM n→ₗ[ℝ]Co n where
  toFun:=read
  map_add' x y:=by funext i;rcases i with i|⟨i,j⟩|⟨i,j⟩ <;> rfl
  map_smul' a x:=by funext i;rcases i with i|⟨i,j⟩|⟨i,j⟩ <;> simp [read,Complex.real_smul]
def gap {n:ℕ}(s:Fin n→ℝ)(r:Root n):ℝ:=s r.2.val-s r.1
def scale {n:ℕ}(s:Fin n→ℝ):Ax n→ℝ
  | .inl _=>1
  | .inr (.inl r)=>gap s r
  | .inr (.inr r)=>gap s r
theorem root_velocities {n:ℕ}(s:Fin n→ℝ)(z:Co n):
    read (skew z*dmat s-dmat s*skew z+cart z)=fun i=>scale s i*z i := by
  funext b
  rcases b with j|⟨i,j,h⟩|⟨i,j,h⟩
  · simp [read,scale,cart,dmat,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm]
  all_goals simp [read,scale,gap,cart,dmat,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.diagonal_apply,
    h.ne,skew,h,up,Complex.mul_re,Complex.mul_im] <;> ring
/-- Genuine exponential conjugation chart in ordered Cartan coordinates. -/
def chart {n:ℕ}(s:Fin n→ℝ)(z:Co n):Co n:=
  read (NormedSpace.exp (skew z)*(dmat s+cart z)*NormedSpace.exp (-skew z))
local instance (n : ℕ) : ContinuousStar (CM n) := ⟨continuous_id.matrix_conjTranspose⟩
theorem chart_is_unitary {n:ℕ}(z:Co n):NormedSpace.exp (skew z)∈unitary (CM n):=
  by
    apply Unitary.mem_iff.mpr
    change (NormedSpace.exp (skew z))ᴴ*NormedSpace.exp (skew z)=1 ∧
      NormedSpace.exp (skew z)*(NormedSpace.exp (skew z))ᴴ=1
    rw [←Matrix.exp_conjTranspose,skew_real,←Matrix.exp_add_of_commute _ _ (Commute.refl (skew z)).neg_left,
      ←Matrix.exp_add_of_commute _ _ (Commute.refl (skew z)).neg_right,neg_add_cancel,add_neg_cancel,NormedSpace.exp_zero]
    exact ⟨rfl,rfl⟩
theorem chart_is_conjugation {n:ℕ}(s:Fin n→ℝ)(z:Co n):
    chart s z=read (NormedSpace.exp (skew z)*(dmat s+cart z)*(NormedSpace.exp (skew z))ᴴ):=by
  rw [show (NormedSpace.exp (skew z))ᴴ=NormedSpace.exp (-skew z) by
    change star (NormedSpace.exp (skew z))=_
    rw [NormedSpace.star_exp];exact congrArg _ (skew_real z)]
  rfl
private theorem exp_at0 {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {n:ℕ}
    (U:V→L[ℝ]CM n):HasFDerivAt (fun z=>NormedSpace.exp (U z)) U 0:=by
  have e:HasFDerivAt NormedSpace.exp (1:CM n→L[ℝ]CM n) (U 0):=by rw [map_zero];exact hasFDerivAt_exp_zero
  have hh := e.comp 0 U.hasFDerivAt
  have hU : (1:CM n→L[ℝ]CM n).comp U = U := by ext1 x; rfl
  change HasFDerivAt _ ((1:CM n→L[ℝ]CM n).comp U) 0 at hh
  rw [hU] at hh
  exact hh
set_option maxHeartbeats 700000 in
theorem chart_fderiv {n:ℕ}(s:Fin n→ℝ)(v:Co n):
    fderiv ℝ (chart s) 0 v=fun i=>scale s i*v i := by
  let X:Co n→L[ℝ]CM n:=(skewL n).toContinuousLinearMap
  let H:Co n→L[ℝ]CM n:=(cartL n).toContinuousLinearMap
  let C:CM n→L[ℝ]Co n:=(readL n).toContinuousLinearMap
  have hD:HasFDerivAt (fun z=>dmat s+H z) H 0:=H.hasFDerivAt.const_add _
  have e:=(exp_at0 X).mul' hD
  have f:= e.mul' (exp_at0 (-X))
  have g:=C.hasFDerivAt.comp 0 f
  change HasFDerivAt (chart s) _ 0 at g
  rw [g.fderiv]
  change read _=_
  convert root_velocities s v using 2
  change (NormedSpace.exp (X 0)*(dmat s+H 0))*((-X) v) +
    (NormedSpace.exp (X 0)*H v+X v*(dmat s+H 0))*NormedSpace.exp ((-X) 0) =
    X v*dmat s-dmat s*X v+H v
  simp only [map_zero,NormedSpace.exp_zero,one_mul,mul_one,add_zero]
  change dmat s * (-(X v)) + (H v + X v*dmat s) = X v*dmat s-dmat s*X v+H v
  rw [Matrix.mul_neg];abel
theorem root_product {n:ℕ}(s:Fin n→ℝ) :
    (∏r:Root n,gap s r)=AdS4CFT3.QuantumGas.pairProd (fun i j=>s j-s i) := by
  rw [Fintype.prod_sigma];unfold AdS4CFT3.QuantumGas.pairProd
  apply Finset.prod_congr rfl;intro i _
  exact (Finset.prod_subtype (p:=fun j:Fin n=>i<j) (Finset.univ.filter (i < ·)) (by simp) (fun j=>s j-s i)).symm
theorem chart_det {n:ℕ}(s:Fin n→ℝ):
    LinearMap.det (fderiv ℝ (chart s) 0).toLinearMap=(AdS4CFT3.QuantumGas.pairProd (fun i j=>s j-s i))^2 := by
  have HM:LinearMap.toMatrix' (fderiv ℝ (chart s) 0).toLinearMap=Matrix.diagonal (scale s) := by
    apply Matrix.ext;intro i j
    rw [LinearMap.toMatrix'_apply]
    change fderiv ℝ (chart s) 0 (Pi.single j 1) i=_
    rw [chart_fderiv]
    by_cases h:i=j <;> simp [Matrix.diagonal_apply,Pi.single_apply,h,eq_comm]
  rw [←LinearMap.det_toMatrix',HM,Matrix.det_diagonal,Fintype.prod_sum_type,Fintype.prod_sum_type]
  simp only [scale,Finset.prod_const_one,one_mul,root_product,pow_two]
#print axioms chart_is_conjugation
#print axioms chart_det
end AdS4CFT3.OneLoop.Weyl
