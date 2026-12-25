import AdS4CFT3.ThermalHairPolarUVSubleading
import AdS4CFT3.ThermalHairPolarUVLyapunov

/-!
# A uniform operator bound on the genuine AdS Euler remainder

Entrywise asymptotics of fixed basis fields yield an operator-norm
estimate valid simultaneously for every solution, including states whose
direction changes with radius. The bound is taken after the physical
Jordan change of variables, so it directly controls the dissipative energy.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.UV
open Set Filter Hamilton
open scoped Topology

def jordanLinear : Vec→ₗ[ℂ]Vec where
  toFun:=jordan
  map_add' a b:=by funext i;fin_cases i <;> dsimp [jordan] <;> ring
  map_smul' k a:=by funext i;fin_cases i <;> dsimp [jordan] <;> ring

def restoreLinear : Vec→ₗ[ℂ]Vec where
  toFun:=restore
  map_add' a b:=by funext i;fin_cases i <;> dsimp [restore] <;> ring
  map_smul' k a:=by funext i;fin_cases i <;> dsimp [restore] <;> ring

def dampLinear : Vec→ₗ[ℂ]Vec where
  toFun:=damp
  map_add' a b:=by funext i;fin_cases i <;> dsimp [damp] <;> ring
  map_smul' k a:=by funext i;fin_cases i <;> dsimp [damp] <;> ring

def eulerLinear (x d s n b V U γ lam z : ℂ) : Vec→ₗ[ℂ]Vec where
  toFun:=euler x d s n b V U γ lam z
  map_add' a b:=by funext i;fin_cases i <;> dsimp [euler,slope] <;> ring
  map_smul' k a:=by funext i;fin_cases i <;> dsimp [euler,slope] <;> ring

def radiusLinear (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) :=
  eulerLinear (r:ℂ)⁻¹ (D r) ((S r:ℂ)/(r:ℂ)^2) ((qOrbitSlope D S r:ℂ)/(r:ℂ))
    ((r:ℂ)*(deriv φ r:ℝ)) (qPotentialD g (φ r)) (profileMass g (φ r)) γ lam z

def remainder (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) : Vec→ₗ[ℂ]Vec :=
  jordanLinear.comp ((radiusLinear g γ lam D S φ z r).comp restoreLinear)-dampLinear

theorem remainder_identity (g γ lam : ℝ) (D S φ : ℝ→ℝ) (z : ℂ) (r : ℝ) (v : Vec) :
    remainder g γ lam D S φ z r (jordan v)=jordan (radiusEuler g γ lam D S φ z r v)-jordan (lead v) := by
  change jordan (radiusEuler _ _ _ _ _ _ _ _ (restore (jordan v)))-damp (jordan v)=_
  rw [(restore_jordan v).1,jordan_relations];rfl

def assemble (f : Vec→Vec) : Vec→L[ℂ]Vec :=
  ∑ i : Fin 5,column i (f (Pi.single i 1))

theorem assemble_apply (E : Vec→ₗ[ℂ]Vec) (w : Vec) : assemble E w=E w := by
  have b:(∑ i : Fin 5,w i • Pi.single i (1:ℂ):Vec)=w:=by funext j;simp [Pi.single_apply]
  change (ContinuousLinearMap.apply ℂ Vec w) (∑i:Fin 5,(column i) (E (Pi.single i 1)))=E w
  rw [map_sum]
  change (∑i:Fin 5,w i • E (Pi.single i 1))=E w
  simpa only [map_sum,map_smul] using congrArg E b

theorem remainder_first {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (z : ℂ) (y : Vec) :
    Tendsto (fun r : ℝ=>(r:ℂ) • remainder g γ lam D S φ z r y) atTop (𝓝 (jordan (firstCorrection z (restore y)))) := by
  let v:=restore y
  have H:Tendsto (fun r : ℝ=>(r:ℂ) • (radiusEuler g γ lam D S φ z r v-lead v)) atTop
      (𝓝 (firstCorrection z v)):=tendsto_pi_nhds.mpr (fun i=>(physical_first_correction A F lam z v i).rate)
  have CL:=((assemble jordanLinear).continuous.tendsto _).comp H
  apply (show Tendsto (fun r : ℝ=>jordanLinear ((r:ℂ) • (radiusEuler g γ lam D S φ z r v-lead v))) atTop
      (𝓝 (jordanLinear (firstCorrection z v))) by simpa only [Function.comp_def,assemble_apply] using CL).congr'
  filter_upwards with r
  rw [map_smul,map_sub]
  apply congrArg (fun b : Vec=>(r:ℂ) • b)
  exact (remainder_identity g γ lam D S φ z r v).symm.trans (congrArg (remainder g γ lam D S φ z r) (restore_jordan y).2)

theorem remainder_operator_bound {g γ R lam : ℝ} {D S φ : ℝ→ℝ} (A : QPolarBackData g γ R D S φ)
    (F : Rates D S φ) (z : ℂ) :
    ∃ K : ℝ,0≤K ∧ ∃ c : ℝ,R<c ∧ ∀ r,c<r → ∀ y : Vec,‖remainder g γ lam D S φ z r y‖≤K/r*‖y‖ := by
  let op:=fun r : ℝ=>assemble (((r:ℂ) • remainder g γ lam D S φ z r) : Vec→ₗ[ℂ]Vec)
  let b:=assemble (fun y=>jordan (firstCorrection z (restore y)))
  have L:Tendsto op atTop (𝓝 b):=by
    apply tendsto_finsetSum;intro i _
    exact ((column i).continuous.tendsto _).comp (remainder_first A F z (Pi.single i 1))
  obtain ⟨c,bc⟩:=eventually_atTop.mp (L.norm.eventually (Iio_mem_nhds (lt_add_one ‖b‖)))
  let t:=max (R+1) c
  refine ⟨‖b‖+1,by positivity,t,(lt_add_one R).trans_le (le_max_left ..),?_⟩
  intro r hr y
  have pos:0<r:=A.radius.trans ((lt_add_one R).trans_le ((le_max_left _ _).trans hr.le))
  have h:=((op r).le_opNorm y).trans (mul_le_mul_of_nonneg_right (bc r ((le_max_right ..).trans hr.le)).le (norm_nonneg y))
  change ‖assemble (((r:ℂ) • remainder g γ lam D S φ z r) : Vec→ₗ[ℂ]Vec) y‖≤_ at h
  rw [assemble_apply] at h
  change ‖(r:ℂ) • remainder g γ lam D S φ z r y‖≤_ at h
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos] at h
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ pos).mpr
  convert h using 1 <;> ring

#print axioms remainder_operator_bound
end AdS4CFT3.Scalar.Thermal.Polar.UV
