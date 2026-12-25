import AdS4CFT3.BulkScalarKillingConservation
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Conservation of the true AdS disk current on a regulated spacetime box

This is an integrated Ward identity, not a restatement of a local
equation. The time-face charges and the six spatial-face energy fluxes
are computed from the same densitized true KG stress. A finite positive
UV depth ensures that the noncompact AdS boundary is never silently
discarded. Homogeneous or static data are not assumed.
-/
noncomputable section
open Real Set MeasureTheory
namespace AdS4CFT3.ScalarModularCurrent
open BulkDiskModular

def currentField (φ : Vec→ℝ) (L M R : ℝ) (X : Vec) : Vec := current L M R (φ X) X (grad φ X)
def faceDomain (a b : Vec) (i : Fin 4) := Icc (a ∘ Fin.succAbove i) (b ∘ Fin.succAbove i)
def faceCharge (F : Vec→Vec) (a b : Vec) (i : Fin 4) (c : ℝ) :=
  ∫q in faceDomain a b i,F (i.insertNth c q) i
def outward (F : Vec→Vec) (a b : Vec) (i : Fin 4) := faceCharge F a b i (b i)-faceCharge F a b i (a i)
def geometricSource (φ : Vec→ℝ) (L M R : ℝ) (X : Vec) :=
  -(conformal L X)*residual M (φ X) X (grad φ X) (hess φ X)*pairing (grad φ X) (boost R X)

theorem basis_as_single (i : Fin 4) : basis i=Pi.single i (1:ℝ) := by
  ext j; by_cases eq : i=j
  · subst j; simp [basis]
  · simp [basis,eq,Pi.single_eq_of_ne (Ne.symm eq)]

theorem grad_smooth {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (i : Fin 4) :
    ContDiff ℝ 1 (fun X=>grad φ X i) :=
  (C.fderiv_right (m:=1) (by norm_num)).clm_apply contDiff_const

theorem hess_continuous {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (i j : Fin 4) :
    Continuous (fun X=>hess φ X i j) := by
  have T:=(C.fderiv_right (m:=1) (by norm_num)).continuous_fderiv (by norm_num)
  exact (T.clm_apply continuous_const).clm_apply continuous_const

theorem boost_smooth (R : ℝ) (i : Fin 4) : ContDiff ℝ 1 (fun X=>boost R X i) := by
  fin_cases i <;> simp [boost,v4,radiusSq] <;> fun_prop

theorem current_smooth_at {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ) (X : Vec) (Z : 0<X 3) :
    DifferentiableAt ℝ (currentField φ L M R) X := by
  apply differentiableAt_pi.mpr; intro i
  have G (k:Fin 4) := (grad_smooth C k).differentiable one_ne_zero X
  have K (k:Fin 4) := (boost_smooth R k).differentiable one_ne_zero X
  have P:=C.differentiable (by norm_num) X
  unfold currentField current conformal massLag mink pairing
  fun_prop (disch := positivity)

theorem source_continuous_at {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ) (X : Vec) (Z : 0<X 3) :
    ContinuousAt (geometricSource φ L M R) X := by
  have G (k:Fin 4) := (grad_smooth C k).continuous.continuousAt (x:=X)
  have H (i j:Fin 4) := (hess_continuous C i j).continuousAt (x:=X)
  have K (k:Fin 4) := (boost_smooth R k).continuous.continuousAt (x:=X)
  have P:=C.continuous.continuousAt (x:=X)
  have z : ContinuousAt (fun Y:Vec=>Y 3) X := (continuous_apply 3).continuousAt
  have z2 : (X 3)^2≠0 := pow_ne_zero 2 Z.ne'
  have tr:=(((H 0 0).neg.add (H 1 1)).add (H 2 2)).add (H 3 3)
  have r:=(tr.sub (((G 3).const_mul 2).div z Z.ne')).sub ((P.const_mul M).div (z.pow 2) z2)
  have k:=((((G 0).mul (K 0)).add ((G 1).mul (K 1))).add ((G 2).mul (K 2))).add ((G 3).mul (K 3))
  exact (((continuousAt_const.div (z.pow 2) z2).neg.mul r).mul k)

theorem trace_current_source {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ) (X : Vec) (Z : 0<X 3) :
    (∑i:Fin 4,fderiv ℝ (currentField φ L M R) X (Pi.single i 1) i)=geometricSource φ L M R X := by
  have J (i:Fin 4) := (current_smooth_at C L M R X Z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_tangent X (basis i)) (line_zero ..).symm
  have eq (i:Fin 4) : fderiv ℝ (currentField φ L M R) X (Pi.single i 1) i=
      deriv (fun s=>currentField φ L M R (line X (basis i) s) i) 0 := by
    rw [←basis_as_single]; exact (hasDerivAt_pi.mp (J i) i).deriv.symm
  simp_rw [eq]; rw [Fin.sum_univ_four]
  exact off_shell C L M R X Z

theorem spacetime_balance {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ)
    (a b : Vec) (ab : a≤b) (depth : 0<a 3) :
    (∫X in Icc a b,geometricSource φ L M R X)=∑i:Fin 4,outward (currentField φ L M R) a b i := by
  let F:=currentField φ L M R
  have Z (X:Vec) (hX:X∈Icc a b) : 0<X 3 := depth.trans_le (hX.1 3)
  have E : EqOn (fun X=>∑i:Fin 4,fderiv ℝ F X (Pi.single i 1) i) (geometricSource φ L M R) (Icc a b) :=
    fun X hX=>trace_current_source C L M R X (Z X hX)
  have Q : ContinuousOn (geometricSource φ L M R) (Icc a b) :=
    fun X hX=>(source_continuous_at C L M R X (Z X hX)).continuousWithinAt
  have A : ContinuousOn F (Icc a b) :=
    fun X hX=>(current_smooth_at C L M R X (Z X hX)).continuousAt.continuousWithinAt
  have T:=integral_divergence_of_hasFDerivAt_off_countable a b ab F (fderiv ℝ F) ∅ countable_empty A
    (fun X hX=>(current_smooth_at C L M R X (depth.trans (hX.1 3 (mem_univ _)).1)).hasFDerivAt)
    ((Q.congr (fun _ h=>E h)).integrableOn_compact isCompact_Icc)
  rw [←setIntegral_congr_fun measurableSet_Icc E]; exact T

theorem time_slice_transport {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ)
    (a b : Vec) (ab : a≤b) (depth : 0<a 3)
    (KG : ∀X∈Icc a b,residual M (φ X) X (grad φ X) (hess φ X)=0) :
    let F:=currentField φ L M R
    faceCharge F a b 0 (b 0)-faceCharge F a b 0 (a 0)=
      -(outward F a b 1+outward F a b 2+outward F a b 3) := by
  have E : EqOn (geometricSource φ L M R) (fun _=>0) (Icc a b) := by
    intro X h; unfold geometricSource; rw [KG X h]; ring
  have H:=spacetime_balance C L M R a b ab depth
  rw [setIntegral_congr_fun measurableSet_Icc E,integral_zero,Fin.sum_univ_four] at H
  change outward (currentField φ L M R) a b 0=_
  linarith only [H]

theorem reflecting_box {φ : Vec→ℝ} (C : ContDiff ℝ 2 φ) (L M R : ℝ)
    (a b : Vec) (ab : a≤b) (depth : 0<a 3)
    (KG : ∀X∈Icc a b,residual M (φ X) X (grad φ X) (hess φ X)=0)
    (wall : ∀i:Fin 4,i≠0 → outward (currentField φ L M R) a b i=0) :
    faceCharge (currentField φ L M R) a b 0 (b 0)=faceCharge (currentField φ L M R) a b 0 (a 0) := by
  have H:=time_slice_transport C L M R a b ab depth KG
  dsimp only [] at H; rw [wall 1 (by decide),wall 2 (by decide),wall 3 (by decide)] at H
  linarith

#print axioms spacetime_balance
#print axioms time_slice_transport
end AdS4CFT3.ScalarModularCurrent
