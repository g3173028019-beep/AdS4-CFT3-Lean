import AdS4CFT3.ThermalHairPolarIngoingChartJet
import AdS4CFT3.ThermalHairPolarIngoingSeedRows
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Interior uniqueness in the short ingoing chart

The determinant may be known nonzero only on the short mother interval.
Consequently the comparison uses a compact *subinterval* bounded away
from the singular tip, enclosing both the matching point and the requested
point. No Lipschitz bound at the horizon is needed.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Set Filter
open scoped Topology NNReal

def quadLinear (r d s Z p V U mix γ lam z : ℂ) : Quad→ₗ[ℂ]Quad where
  toFun:=chartDynamics r d s Z p V U mix γ lam z
  map_add' x y:=by
    funext i;fin_cases i <;> dsimp [chartDynamics] <;>
      simp only [separated_columns,Pi.add_apply] <;> ring
  map_smul' a x:=by
    funext i;fin_cases i <;> dsimp [chartDynamics] <;>
      simp only [separated_columns,Pi.smul_apply,smul_eq_mul] <;> ring

def chartColumn (i : Fin 4) : Quad→L[ℂ](Quad→L[ℂ]Quad) :=
  ContinuousLinearMap.smulRightL ℂ ℂ ℂ Quad Quad (ContinuousLinearMap.proj i)

def chartOperator (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) : Quad→L[ℂ]Quad :=
  ∑i:Fin 4,(chartColumn i) (chartOn g γ lam D S φ z r (Pi.single i 1))

theorem chartOperator_apply (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) (q : Quad) :
    chartOperator g γ lam D S φ z r q=chartOn g γ lam D S φ z r q := by
  let P:=actualPoint g D S φ r
  let E:=quadLinear (P 0) (P 1) (P 2) (P 3) (P 4) (P 5) (P 6) (P 7) γ lam z
  have h:(∑ i:Fin 4,q i • Pi.single i (1:ℂ):Quad)=q:=by funext j;simp [Pi.single_apply]
  change (ContinuousLinearMap.apply ℂ Quad q) (∑ i:Fin 4,(chartColumn i) (E (Pi.single i 1)))=E q
  rw [map_sum]
  change (∑ i:Fin 4,q i • E (Pi.single i 1))=E q
  calc
    _ = E (∑ i:Fin 4,q i • Pi.single i (1:ℂ)):=by simp
    _ = E q:=by rw [h]

theorem chart_vector_continuous {g γ R k d v p lam : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ}
    (M : Mother g γ R k d v p lam D S φ τ z) (A : QPolarBackData g γ R D S φ)
    (P : ∀ t,R<t → DifferentiableAt ℝ φ t) (PP : ∀ t,R<t → DifferentiableAt ℝ (deriv φ) t) (q : Quad) :
    ContinuousOn (fun r=>chartOn g γ lam D S φ z r q) (Ioo R M.right) := by
  intro r e
  have Q:ContinuousAt (actualPoint g D S φ) r:=(actual_point_continuous A P PP).continuousAt (Ioi_mem_nhds e.1)
  let t:=actualPoint g D S φ
  have slots (i : Fin 8) : ContinuousAt (fun r=>t r i) r := (continuous_apply i).continuousAt.comp Q
  have rn:t r 0≠0:=Complex.ofReal_ne_zero.mpr (A.radius.trans e.1).ne'
  have sn:t r 2≠0:=Complex.ofReal_ne_zero.mpr (A.speed r e.1).ne'
  have en:=M.regular r ⟨e.1,e.2.le⟩
  have col (i : Fin 3) (j : Fin 2) := row_continuous (q:=t r) rn (γ:=(γ:ℂ)) (lam:=(lam:ℂ)) (z:=z) en i j
  have src (i : Fin 3):ContinuousAt (fun r=>sourceAmp γ lam z (t r) (q 0) (q 1) (q 2) (q 3) i) r:=by
    have a (j : Fin 2):=((col i j).1.comp Q)
    have f (j : Fin 2):=((col i j).2.comp Q)
    have h:=(((a 0).mul_const (q 0)).add ((a 1).mul_const (q 1))).add
      ((slots 2).mul (((f 0).mul_const (q 2)).add ((f 1).mul_const (q 3))))
    apply h.congr_of_eventuallyEq
    exact Filter.Eventually.of_forall (fun x=>separated_columns ..)
  have sp:ContinuousAt (fun x=>Hamilton.dSpeed (t x 0) (t x 2) (t x 3) (t x 4) γ) r :=
    (slots 3).sub (((((slots 0).const_mul (γ:ℂ)).mul ((slots 4).pow 2)).mul (slots 2)))
  have sh:=((sp.const_mul 2).add ((((slots 2).mul_const (γ:ℂ)).mul (slots 0)).mul ((slots 4).pow 2))).add_const (2*z)
  have kg:=(sp.add (((slots 2).const_mul 2).div (slots 0) rn)).add_const (2*z)
  apply ContinuousAt.continuousWithinAt;apply continuousAt_pi.mpr;intro j;fin_cases j
  · exact src 0
  · exact continuousAt_const
  · exact ((src 2).sub (sh.mul_const (q 2))).div (slots 2) sn
  · exact (((src 1).div ((slots 0).pow 2) (pow_ne_zero _ rn)).sub (kg.mul_const (q 3))).div (slots 2) sn

theorem chart_unique {g γ R k d v p lam b c : ℝ} {D S φ τ : ℝ→ℝ} {z : ℂ}
    (M : Mother g γ R k d v p lam D S φ τ z) (A : QPolarBackData g γ R D S φ)
    (P : ∀ t,R<t → DifferentiableAt ℝ φ t) (PP : ∀ t,R<t → DifferentiableAt ℝ (deriv φ) t) (cut : b≤M.right)
    (hc : c∈Ioo R b) {y w : ℝ→Quad}
    (L : ∀ t∈Ioo R b,HasDerivAt y (chartOn g γ lam D S φ z t (y t)) t)
    (G : ∀ t∈Ioo R b,HasDerivAt w (chartOn g γ lam D S φ z t (w t)) t) (initial : y c=w c) :
    EqOn y w (Ioo R b) := by
  intro x e
  obtain ⟨lo,lr,lt⟩:=exists_between (lt_min hc.1 e.1)
  obtain ⟨hi,ht,hb⟩:=exists_between (max_lt hc.2 e.2)
  have ci:c∈Ioo lo hi:=⟨lt.trans_le (min_le_left ..),(le_max_left ..).trans_lt ht⟩
  have xi:x∈Ioo lo hi:=⟨lt.trans_le (min_le_right ..),(le_max_right ..).trans_lt ht⟩
  have ss:Icc lo hi⊆Ioo R b:=fun t h=>⟨lr.trans_le h.1,h.2.trans_lt hb⟩
  have contin:ContinuousOn (chartOperator g γ lam D S φ z) (Ioo R M.right):=by
    apply continuousOn_finsetSum;intro i _
    exact (chartColumn i).continuous.comp_continuousOn (chart_vector_continuous M A P PP _)
  obtain ⟨K,B⟩:=isCompact_Icc.bddAbove_image (contin.norm.mono (fun _ e=>⟨(ss e).1,(ss e).2.trans_le cut⟩))
  let N:ℝ≥0:=⟨max 0 K,le_max_left ..⟩
  have bound (t : ℝ) (h : t∈Ioo lo hi):LipschitzOnWith N (chartOn g γ lam D S φ z t) univ:=by
    have bnd:‖chartOperator g γ lam D S φ z t‖≤max 0 K:=(B ⟨t,Ioo_subset_Icc_self h,rfl⟩).trans (le_max_right ..)
    have H:LipschitzOnWith N (chartOperator g γ lam D S φ z t) univ:=((chartOperator g γ lam D S φ z t).lipschitzWith.weaken (show ‖chartOperator g γ lam D S φ z t‖₊≤N from bnd)).lipschitzOnWith (s:=univ)
    intro x hx y hy
    rw [←chartOperator_apply g γ lam D S φ z t x,←chartOperator_apply g γ lam D S φ z t y]
    exact H hx hy
  exact ODE_solution_unique_of_mem_Ioo (s:=fun _=>univ) bound ci
    (fun t h=>⟨L t (ss (Ioo_subset_Icc_self h)),mem_univ _⟩)
    (fun t h=>⟨G t (ss (Ioo_subset_Icc_self h)),mem_univ _⟩) initial xi

#print axioms chart_unique
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
