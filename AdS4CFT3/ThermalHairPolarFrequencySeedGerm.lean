import AdS4CFT3.ThermalHairPolarFrequencySeedODE

/-!
# A unique holomorphic two-amplitude ingoing EKG germ

At the chosen center only, require existence and uniqueness of the two
bounded normal inverses and the center short-slab estimate. No
frequency-parametric inverse kernel, incoming ansatz derivative, or
prescribed analytic wave is required. The result concerns the actual
advanced differential equations, with both free horizon amplitudes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology ContDiff

variable {R b : ℝ}

structure AnalyticSeedAt (S : ℂ→Seed R b) (z₀ : ℂ) : Prop where
  area : AnalyticAt ℂ (fun z=>(S z).area) z₀
  scalar : AnalyticAt ℂ (fun z=>(S z).scalar) z₀
  metric : AnalyticAt ℂ (fun z=>(S z).metric) z₀
  areaNormal : AnalyticAt ℂ (fun z=>(S z).areaNormal) z₀
  scalarNormal : AnalyticAt ℂ (fun z=>(S z).scalarNormal) z₀
  shift : AnalyticAt ℂ (fun z=>(S z).shift) z₀

theorem analytic_components {q : ℂ→Three (Domain R b)} {z₀ : ℂ} (a : AnalyticAt ℂ q z₀) (i : Fin 3) :
    AnalyticAt ℂ (fun z=>q z i) z₀ :=
  ((observe i : Read (Domain R b)).analyticAt _).comp a

theorem realized_seed_germ {rb : R≤b} {H : SlabChart R b} {γ lam C V z₀ : ℂ}
    (n : ∀x,schur H.toChart γ lam z₀ x≠0)
    {q : ℂ→Three (Domain R b)} (aq : AnalyticAt ℂ q z₀) :
    AnalyticSeedAt (fun z=>realizeSeed rb H γ lam C V z (q z)) z₀ := by
  have hs (i : Fin 3) (c : ℂ) : AnalyticAt ℂ (fun z=>totalPrimitive rb c (q z i)) z₀:=
    analyticAt_const.add (((integralOp rb).analyticAt _).comp (analytic_components aq i))
  have J:=physical_chart_spectral_analytic n (hs 0 C) (hs 1 V) (analytic_components aq 2) (analytic_components aq 1)
  exact ⟨hs 0 C,hs 1 V,J.1,analytic_components aq 0,analytic_components aq 1,analytic_components aq 2⟩

def inverseGerm (N : NormalData R b) (z₀ : ℂ) (A : Op (SlabPath R b)) : ℂ→Op (SlabPath R b) :=
  transfer A (multiplyPath N.weight) z₀

theorem inverseGerm_analytic (N : NormalData R b) (z₀ : ℂ) (A : Op (SlabPath R b)) :
    AnalyticAt ℂ (inverseGerm N z₀ A) z₀ := transfer_analytic (by simp)

theorem inverseGerm_valid {N : NormalData R b} {z₀ : ℂ} {A : Op (SlabPath R b)} (j : Represents N z₀ A) :
    ∀ᶠ z in 𝓝 z₀,Represents N z (inverseGerm N z₀ A z) :=
  (frozen_unit_near A (multiplyPath N.weight) z₀).mono (fun _ w=>represents_transfer j w)

theorem regular_ingoing_spectral_germ {rb : R<b} {H : SlabChart R b} {d s : ℝ→ℝ} {k : ℝ}
    {γ lam z₀ : ℂ} (C V : ℂ) (n : ∀x,schur H.toChart γ lam z₀ x≠0)
    {A B : Op (SlabPath R b)} (a : Represents (scalarNormal rb s k) z₀ A) (h : Represents (shiftNormal rb d s k) z₀ B)
    (small : ‖horizonOperator H (integralOp rb.le) (fun _=>A) (fun _=>B) γ lam z₀‖<1) :
    ∃ S : ℂ→Seed R b,AnalyticSeedAt S z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      SeedODE rb H d s k γ lam z C V (S z) ∧ ∀ T,SeedODE rb H d s k γ lam z C V T → T=S z := by
  let U:=inverseGerm (scalarNormal rb s k) z₀ A
  let Y:=inverseGerm (shiftNormal rb d s k) z₀ B
  have u:AnalyticAt ℂ U z₀:=inverseGerm_analytic ..
  have y:AnalyticAt ℂ Y z₀:=inverseGerm_analytic ..
  have e : horizonOperator H (integralOp rb.le) U Y γ lam z₀=
      horizonOperator H (integralOp rb.le) (fun _=>A) (fun _=>B) γ lam z₀:=by
    simp [horizonOperator,normalOp,U,Y,inverseGerm]
  obtain ⟨q,aq,f⟩:=genuine_coupled_slab_analytic (integralOp rb.le) n u y C V (e ▸ small)
  refine ⟨fun z=>realizeSeed rb.le H γ lam C V z (q z),realized_seed_germ n aq,?_⟩
  filter_upwards [f,chart_window n,inverseGerm_valid a,inverseGerm_valid h] with z qz nz uz yz
  refine ⟨physical_rows_of_update uz yz nz _ qz.1,?_⟩
  intro T p
  have uq:=qz.2 (seedNormals T) (p.normal_update uz yz nz)
  exact (p.reconstruct nz).trans (congrArg (realizeSeed rb.le H γ lam C V z) uq)

theorem analytic_evaluation {f : ℂ→SlabPath R b} {z₀ : ℂ} (a : AnalyticAt ℂ f z₀) (x : Domain R b) :
    AnalyticAt ℂ (fun z=>f z x) z₀ :=
  ((ContinuousMap.evalCLM ℂ x : SlabPath R b→L[ℂ]ℂ).analyticAt (f z₀)).comp a

theorem AnalyticSeedAt.finite_radius_jet {S : ℂ→Seed R b} {z₀ : ℂ} (A : AnalyticSeedAt S z₀) (x : Domain R b) :
    AnalyticAt ℂ (fun z=>(S z).area x) z₀ ∧ AnalyticAt ℂ (fun z=>(S z).scalar x) z₀ ∧
    AnalyticAt ℂ (fun z=>(S z).metric x) z₀ ∧ AnalyticAt ℂ (fun z=>(S z).areaNormal x) z₀ ∧
    AnalyticAt ℂ (fun z=>(S z).scalarNormal x) z₀ ∧ AnalyticAt ℂ (fun z=>(S z).shift x) z₀ :=
  ⟨analytic_evaluation A.area x,analytic_evaluation A.scalar x,analytic_evaluation A.metric x,
    analytic_evaluation A.areaNormal x,analytic_evaluation A.scalarNormal x,analytic_evaluation A.shift x⟩

#print axioms regular_ingoing_spectral_germ
#print axioms AnalyticSeedAt.finite_radius_jet
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
