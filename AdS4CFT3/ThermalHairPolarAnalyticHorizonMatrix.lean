import AdS4CFT3.ThermalHairPolarSpectralDrives
import AdS4CFT3.ThermalHairPolarAnalyticAffinePencil
import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Frequency-analytic coupled three-path horizon matrix

There are four regular field inputs, but only three unknown normal
paths (B,u,Y): C=C_H+∫B and v=V_H+∫u. We insert the true Schur loads
into these four slots, apply the frozen scalar and shift inverses, and
assemble the resulting three-by-three bounded operator. Every factor is
analytic **in operator norm** on a common closed radial slab.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter
open scoped Topology ContDiff

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
abbrev Read (X : Type*) [TopologicalSpace X] [CompactSpace X] := Three X →L[ℂ] Path X

def observe (i : Fin 3) : Read X := ContinuousLinearMap.proj i
def insertAt (i : Fin 3) : Path X →L[ℂ] Three X :=
  ContinuousLinearMap.single ℂ (fun _ : Fin 3=>Path X) i
def propagateField (I : Op (Path X)) (j : Fin 4) : Read X :=
  ![I.comp (observe 0),I.comp (observe 1),observe 2,observe 1] j

def rowOperator (H : MatterChart X) (I : Op (Path X)) (γ lam z : ℂ) (i : Fin 3) : Read X :=
  ∑ j : Fin 4,(ContinuousLinearMap.mul ℂ (Path X) (geometricColumn H γ lam z i j)).comp (propagateField I j)

def normalOp (U Y : ℂ→Op (Path X)) (z : ℂ) (i : Fin 3) : Op (Path X) :=
  ![1,U z,Y z] i

def horizonOperator (H : MatterChart X) (I : Op (Path X)) (U Y : ℂ→Op (Path X)) (γ lam z : ℂ) : Op (Three X) :=
  ∑ i : Fin 3,(insertAt i).comp ((normalOp U Y z i).comp (rowOperator H I γ lam z i))

def imposed (C V : ℂ) : Four X := ![lift C,lift V,0,0]
def horizonForce (H : MatterChart X) (U Y : ℂ→Op (Path X)) (γ lam C V z : ℂ) : Three X :=
  fun i=>normalOp U Y z i (physicalLoads H γ lam z (imposed C V) i)

def chartFields (I : Op (Path X)) (C V : ℂ) (u : Three X) : Four X :=
  ![lift C+I (u 0),lift V+I (u 1),u 2,u 1]

theorem op_at_component (H : MatterChart X) (I : Op (Path X)) (U Y : ℂ→Op (Path X))
    (γ lam z : ℂ) (q : Three X) (i : Fin 3) :
    horizonOperator H I U Y γ lam z q i=normalOp U Y z i (rowOperator H I γ lam z i q) := by
  unfold horizonOperator;rw [Fin.sum_univ_three]
  fin_cases i <;> simp [insertAt,ContinuousLinearMap.single_apply,Pi.single_apply,ContinuousLinearMap.comp_apply]

theorem affine_true_update (H : MatterChart X) (I : Op (Path X)) (U Y : ℂ→Op (Path X))
    (γ lam C V z : ℂ) (q : Three X) (i : Fin 3) :
    horizonForce H U Y γ lam C V z i+horizonOperator H I U Y γ lam z q i=
    normalOp U Y z i (physicalLoads H γ lam z (chartFields I C V q) i) := by
  rw [op_at_component]
  unfold horizonForce;rw [←map_add]
  congr 1
  rw [represented_by_columns H γ lam z (imposed C V),represented_by_columns H γ lam z (chartFields I C V q)]
  dsimp only [rowOperator];rw [Fin.sum_univ_four]
  simp [propagateField,observe,chartFields,imposed,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.mul_apply',ContinuousLinearMap.proj_apply] <;> ring

theorem row_operator_analytic {H : MatterChart X} (I : Op (Path X)) {γ lam z₀ : ℂ}
    (n : ∀x,schur H.toChart γ lam z₀ x≠0) (i : Fin 3) :
    AnalyticAt ℂ (fun z=>rowOperator H I γ lam z i) z₀ := by
  unfold rowOperator
  apply Finset.analyticAt_fun_sum
  intro j _
  have E:=geometricColumn_analytic n i j
  have M:AnalyticAt ℂ (fun z=>ContinuousLinearMap.mul ℂ (Path X) (geometricColumn H γ lam z i j)) z₀:=
    ((ContinuousLinearMap.mul ℂ (Path X)).analyticAt _).comp E
  exact (M.contDiffAt.clm_comp contDiffAt_const).analyticAt

theorem normal_op_analytic {U Y : ℂ→Op (Path X)} {z₀ : ℂ} (u : AnalyticAt ℂ U z₀) (y : AnalyticAt ℂ Y z₀)
    (i : Fin 3) : AnalyticAt ℂ (fun z=>normalOp U Y z i) z₀ := by
  fin_cases i
  · exact analyticAt_const
  · exact u
  · exact y

theorem horizon_operator_analytic {H : MatterChart X} (I : Op (Path X)) {γ lam z₀ : ℂ}
    (n : ∀x,schur H.toChart γ lam z₀ x≠0) {U Y : ℂ→Op (Path X)}
    (u : AnalyticAt ℂ U z₀) (y : AnalyticAt ℂ Y z₀) :
    AnalyticAt ℂ (horizonOperator H I U Y γ lam) z₀ := by
  unfold horizonOperator
  apply Finset.analyticAt_fun_sum
  intro i _
  have h:ContDiffAt ℂ ω (fun z=>(normalOp U Y z i).comp (rowOperator H I γ lam z i)) z₀:=
    (normal_op_analytic u y i).contDiffAt.clm_comp (row_operator_analytic I n i).contDiffAt
  exact (contDiffAt_const.clm_comp h).analyticAt

theorem horizon_force_analytic {H : MatterChart X} {γ lam z₀ : ℂ} (n : ∀x,schur H.toChart γ lam z₀ x≠0)
    {U Y : ℂ→Op (Path X)} (u : AnalyticAt ℂ U z₀) (y : AnalyticAt ℂ Y z₀) (C V : ℂ) :
    AnalyticAt ℂ (horizonForce H U Y γ lam C V) z₀ := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  exact (normal_op_analytic u y i).contDiffAt.clm_apply
    (load_analytic (q:=fun _=>imposed C V) n (fun _=>analyticAt_const) i).contDiffAt

theorem genuine_coupled_slab_analytic {H : MatterChart X} (I : Op (Path X)) {γ lam z₀ : ℂ}
    (n : ∀x,schur H.toChart γ lam z₀ x≠0) {U Y : ℂ→Op (Path X)}
    (u : AnalyticAt ℂ U z₀) (y : AnalyticAt ℂ Y z₀) (C V : ℂ)
    (small : ‖horizonOperator H I U Y γ lam z₀‖<1) :
    ∃ q : ℂ→Three X,AnalyticAt ℂ q z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      (∀i,q z i=normalOp U Y z i (physicalLoads H γ lam z (chartFields I C V (q z)) i)) ∧
      (∀v : Three X,(∀i,v i=normalOp U Y z i (physicalLoads H γ lam z (chartFields I C V v) i)) → v=q z) := by
  let T:=horizonOperator H I U Y γ lam;let f:=horizonForce H U Y γ lam C V
  have t:AnalyticAt ℂ T z₀:=horizon_operator_analytic I n u y
  have a:AnalyticAt ℂ f z₀:=horizon_force_analytic n u y C V
  refine ⟨selected T f,analytic_selected t a (IsUnit.one_sub_of_norm_lt_one small),?_⟩
  filter_upwards [center_bound_window t small] with z k
  constructor
  · intro i;exact (congrFun (resolves_equation k (f z)) i).trans (affine_true_update H I U Y γ lam C V z _ i)
  · intro v e
    apply no_other_fixed k
    funext i;exact (e i).trans (affine_true_update H I U Y γ lam C V z _ i).symm

#print axioms horizon_operator_analytic
#print axioms genuine_coupled_slab_analytic
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
