import AdS4CFT3.DiskBlackBraneCanonical
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# A regular Cauchy problem at the AdS boundary

The autonomous chart has coordinates (angular ray, log radius, finite
radial momentum). We prove regularity on its full open phase domain
and local existence and germ uniqueness there. The boundary itself lies
in that domain for *every* finite shooting momentum and mass. This is a
local Cauchy result, not a claim that a regular cap is selected.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskThermal.BlackBrane

abbrev Phase := ℝ × ℝ × ℝ

def phaseDomain (m : ℝ) : Set Phase := {x | load m x.1 x.2.1 < 1 ∧
  0 < ang x.1 ∧ 0 < margin x.1 (load m x.1 x.2.1) x.2.2}

def phaseField (m : ℝ) (x : Phase) : Phase :=
  (1,velocity x.1 (load m x.1 x.2.1) x.2.2,pressure m x.1 x.2.1 x.2.2)

theorem phase_boundary (m U P : ℝ) : (0,U,P) ∈ phaseDomain m := by
  norm_num [phaseDomain,load,ang,margin,coeffA,taper]

private theorem phaseLoad_smooth (m : ℝ) (x : Phase) :
    ContDiffAt ℝ 1 (fun y : Phase=> load m y.1 y.2.1) x := by
  unfold load; fun_prop

private theorem phaseAng_smooth (x : Phase) :
    ContDiffAt ℝ 1 (fun y : Phase=> ang y.1) x := by
  unfold ang; fun_prop

theorem phaseA_smooth {m : ℝ} {x : Phase} (hk : load m x.1 x.2.1 < 1) :
    ContDiffAt ℝ 1 (fun y : Phase=>coeffA y.1 (load m y.1 y.2.1)) x := by
  have k := phaseLoad_smooth m x
  have a := phaseAng_smooth x
  apply (a.mul (contDiffAt_const.sub (a.mul k))).div (contDiffAt_const.sub k)
  exact (sub_pos.mpr hk).ne'

private theorem phaseB_smooth {m : ℝ} {x : Phase} (hk : load m x.1 x.2.1 < 1) :
    ContDiffAt ℝ 1 (fun y : Phase=>coeffB y.1 (load m y.1 y.2.1)) x := by
  have k := phaseLoad_smooth m x
  have a := phaseAng_smooth x
  apply ((a.mul (show ContDiffAt ℝ 1 (fun y : Phase => y.1) x by fun_prop)).mul k).div
    (contDiffAt_const.sub k)
  exact (sub_pos.mpr hk).ne'

private theorem phaseMargin_smooth {m : ℝ} {x : Phase} (hk : load m x.1 x.2.1 < 1) :
    ContDiffAt ℝ 1 (fun y : Phase=>margin y.1 (load m y.1 y.2.1) y.2.2) x := by
  apply (phaseA_smooth hk).sub
  fun_prop

theorem phaseDomain_mem {m : ℝ} {x : Phase} (h : x ∈ phaseDomain m) :
    phaseDomain m ∈ 𝓝 x := by
  have k := (phaseLoad_smooth m x).continuousAt.eventually_lt continuousAt_const h.1
  have a := continuousAt_const.eventually_lt (phaseAng_smooth x).continuousAt h.2.1
  have d := continuousAt_const.eventually_lt (phaseMargin_smooth h.1).continuousAt h.2.2
  exact (k.and (a.and d))

theorem phaseDomain_open (m : ℝ) : IsOpen (phaseDomain m) :=
  isOpen_iff_mem_nhds.mpr fun _ h => phaseDomain_mem h

private theorem phaseA_pos {m : ℝ} {x : Phase} (h : x ∈ phaseDomain m) :
    0 < coeffA x.1 (load m x.1 x.2.1) := by
  have M := h.2.2
  unfold margin at M
  linarith [sq_nonneg (x.1^2*x.2.2)]

private theorem phaseDual_pos {m : ℝ} {x : Phase} (h : x ∈ phaseDomain m) :
    0 < dualGram x.1 (load m x.1 x.2.1) x.2.2 :=
  div_pos (div_pos h.2.1 (sub_pos.mpr h.1)) h.2.2

theorem phaseDual_smooth {m : ℝ} {x : Phase} (h : x ∈ phaseDomain m) :
    ContDiffAt ℝ 1 (fun y : Phase=> dualGram y.1 (load m y.1 y.2.1) y.2.2) x := by
  exact ((phaseAng_smooth x).div (contDiffAt_const.sub (phaseLoad_smooth m x))
    (sub_pos.mpr h.1).ne').div (phaseMargin_smooth h.1) h.2.2.ne'

private theorem phaseVelocity_smooth {m : ℝ} {x : Phase} (h : x ∈ phaseDomain m) :
    ContDiffAt ℝ 1 (fun y : Phase=>velocity y.1 (load m y.1 y.2.1) y.2.2) x := by
  have R := (phaseDual_smooth h).sqrt (phaseDual_pos h).ne'
  have Y : ContDiffAt ℝ 1 (fun y : Phase=> y.1^2*y.2.2) x := by fun_prop
  exact ((Y.mul R).sub (phaseB_smooth h.1)).div (phaseA_smooth h.1) (phaseA_pos h).ne'

theorem phaseField_smooth {m : ℝ} {x : Phase} (h : x ∈ phaseDomain m) :
    ContDiffAt ℝ 1 (phaseField m) x := by
  have R := (phaseDual_smooth h).sqrt (phaseDual_pos h).ne'
  have V := phaseVelocity_smooth h
  have T : ContDiffAt ℝ 1 (fun y : Phase=>y.1) x := by fun_prop
  have C : ContDiffAt ℝ 1 (fun y : Phase=>3*m*y.1*exp (3*y.2.1)) x := by fun_prop
  have one : ContDiffAt ℝ 1 (fun _ : Phase=>(1:ℝ)) x := contDiffAt_const
  have two : ContDiffAt ℝ 1 (fun _ : Phase=>(2:ℝ)) x := contDiffAt_const
  have N := (C.mul (phaseAng_smooth x)).mul ((one.add (T.mul V)).pow 2)
  have D := (two.mul ((one.sub (phaseLoad_smooth m x)).pow 2)).mul R
  have HS : ContDiffAt ℝ 1 (fun y : Phase=>pressure m y.1 y.2.1 y.2.2) x := by
    apply N.div D
    exact (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr h.1)))
      (sqrt_pos.mpr (phaseDual_pos h))).ne'
  exact contDiffAt_const.prodMk (V.prodMk HS)

/-- Local canonical trajectories before projecting the clock coordinate. -/
theorem exists_phase_path {m : ℝ} {x : Phase} (hx : x ∈ phaseDomain m) :
    ∃ γ : ℝ → Phase, γ x.1=x ∧ ∃ e>0, ∀ t ∈ Ioo (x.1-e) (x.1+e),
      HasDerivAt γ (phaseField m (γ t)) t :=
  (phaseField_smooth hx).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ x.1

theorem phase_path_unique {m : ℝ} {γ η : ℝ → Phase} {s : ℝ}
    (h : γ s ∈ phaseDomain m) (h0 : γ s=η s)
    (dγ : ∀ᶠ t in 𝓝 s, HasDerivAt γ (phaseField m (γ t)) t)
    (dη : ∀ᶠ t in 𝓝 s, HasDerivAt η (phaseField m (η t)) t) :
    γ =ᶠ[𝓝 s] η := by
  obtain ⟨K,U,hU,hLip⟩ := (phaseField_smooth h).exists_lipschitzOnWith
  have cγ := dγ.self_of_nhds.continuousAt
  have cη := dη.self_of_nhds.continuousAt
  have mγ : ∀ᶠ t in 𝓝 s, γ t∈U := cγ.tendsto hU
  have mη : ∀ᶠ t in 𝓝 s, η t∈U := cη.tendsto (h0 ▸ hU)
  exact ODE_solution_unique_of_eventually (v:=fun _=>phaseField m) (s:=fun _=>U)
    (Eventually.of_forall fun _=>hLip) (dγ.and mγ) (dη.and mη) h0

private theorem phase_time {γ : ℝ → Phase} {t : ℝ} {v : Phase}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s=>(γ s).1) v.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h

private theorem phase_log_radius {γ : ℝ → Phase} {t : ℝ} {v : Phase}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s=>(γ s).2.1) v.2.1 t :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h)

private theorem phase_momentum {γ : ℝ → Phase} {t : ℝ} {v : Phase}
    (h : HasDerivAt γ v t) : HasDerivAt (fun s=>(γ s).2.2) v.2.2 t :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t h)

/-- Local equations are stated for arbitrary coordinate functions, not a
formal series. They hold on a two-sided neighborhood of the initial ray. -/
structure CanonicalGerm (m s : ℝ) (u P : ℝ → ℝ) : Prop where
  flow : ∀ᶠ t in 𝓝 s, (t,u t,P t) ∈ phaseDomain m ∧
    HasDerivAt u (velocity t (load m t (u t)) (P t)) t ∧
    HasDerivAt P (pressure m t (u t) (P t)) t

theorem exists_canonical_germ {m s U P₀ : ℝ} (h : (s,U,P₀) ∈ phaseDomain m) :
    ∃ u P : ℝ→ℝ, u s=U ∧ P s=P₀ ∧ CanonicalGerm m s u P := by
  obtain ⟨γ,hγ,e,he,D⟩ := exists_phase_path h
  let I := Ioo (s-e) (s+e)
  have hs : s ∈ I := ⟨by linarith,by linarith⟩
  have dclock (t : ℝ) (ht : t∈I) : HasDerivAt (fun x=>(γ x).1) 1 t := phase_time (D t ht)
  have clock : EqOn (fun x=>(γ x).1) (fun x=>x) I :=
    isOpen_Ioo.eqOn_of_deriv_eq isPreconnected_Ioo
      (fun t ht=>(dclock t ht).differentiableAt.differentiableWithinAt) differentiableOn_id
      (fun t ht=>(dclock t ht).deriv.trans (hasDerivAt_id' t).deriv.symm) hs (by rw [hγ])
  have T : ∀ᶠ t in 𝓝 s, γ t ∈ phaseDomain m :=
    (D s hs).continuousAt.tendsto (by simpa only [hγ] using phaseDomain_mem h)
  refine ⟨fun t=>(γ t).2.1,fun t=>(γ t).2.2,congrArg (fun z:Phase=>z.2.1) hγ,
    congrArg (fun z:Phase=>z.2.2) hγ,⟨?_⟩⟩
  filter_upwards [T,Ioo_mem_nhds hs.1 hs.2] with t ht hI
  have c := clock hI
  change (γ t).1=t at c
  have du := phase_log_radius (D t hI)
  have dp := phase_momentum (D t hI)
  simp only [phaseField] at du dp
  rw [c] at du dp
  have eq : (t,(γ t).2.1,(γ t).2.2) = γ t := Prod.ext c.symm rfl
  exact ⟨eq ▸ ht,du,dp⟩

theorem canonical_germ_unique {m s : ℝ} {u P v Q : ℝ→ℝ}
    (h : CanonicalGerm m s u P) (g : CanonicalGerm m s v Q) (hu : u s=v s) (hP : P s=Q s) :
    (fun t => (u t,P t)) =ᶠ[𝓝 s] fun t=>(v t,Q t) := by
  let lift (a b : ℝ→ℝ) (t : ℝ) : Phase := (t,a t,b t)
  have derivLift {a b : ℝ → ℝ} (d : CanonicalGerm m s a b) :
      ∀ᶠ t in 𝓝 s, HasDerivAt (lift a b) (phaseField m (lift a b t)) t := by
    filter_upwards [d.flow] with t ht
    exact (hasDerivAt_id' t).prodMk (ht.2.1.prodMk ht.2.2)
  have K := phase_path_unique (γ:=lift u P) (η:=lift v Q) h.flow.self_of_nhds.1
    (by simp [lift,hu,hP]) (derivLift h) (derivLift g)
  filter_upwards [K] with t ht
  exact congrArg Prod.snd ht

#print axioms exists_canonical_germ
#print axioms canonical_germ_unique
end AdS4CFT3.DiskThermal.BlackBrane
