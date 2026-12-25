import AdS4CFT3.ThermalQuotientEuclideanAction

/-! Classification of the minimizing Euclidean probe fields, not just
Euclidean-time-independent or angularly constant candidates. Full-support
volume and continuity upgrade fibrewise rigidity to a single global sign
on the connected thermal-circle/quotient factor. -/
namespace AdS4CFT3.Scalar.Thermal
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

variable {X:Type*}[MeasurableSpace X][TopologicalSpace X]{ν:Measure X}[Measure.IsOpenPosMeasure ν]
lemma qUniform_upgrade {v:X→ℝ→ℝ}{h:ℝ→ℝ}(C:∀u∈Icc (0:ℝ) 1,Continuous (fun p=>v p u))
    (W:∀ᵐ p ∂ν,EqOn (v p) h (Icc 0 1)):∀p,EqOn (v p) h (Icc 0 1):=by
  intro p u U;exact congrFun (Measure.eq_of_ae_eq (W.mono (fun _ E=>E U)) (C u U) continuous_const) p
lemma qUniform_sign [PreconnectedSpace X]{r:X→ℝ}(C:Continuous r)(S:∀p,r p^2=1):(∀p,r p=1) ∨ (∀p,r p= -1):=by
  by_cases A:∀p,r p=1
  · exact Or.inl A
  push Not at A;obtain ⟨b,B⟩:=A;have M:r b= -1:=(sq_eq_one_iff.mp (S b)).resolve_left B
  right;intro p;rcases sq_eq_one_iff.mp (S p) with P|P
  · obtain ⟨y,_,V⟩:=isPreconnected_univ.intermediate_value (mem_univ b) (mem_univ p) C.continuousOn (show (0:ℝ)∈Icc (r b) (r p) by rw[M,P];constructor <;> norm_num)
    have Z:=S y;rw[V] at Z;norm_num at Z
  · exact P
lemma qUniform_dichotomy [PreconnectedSpace X]{v:X→ℝ→ℝ}{h:ℝ→ℝ}(A:h 0≠0)
    (C:∀u∈Icc (0:ℝ) 1,Continuous (fun p=>v p u))
    (W:∀ᵐ p ∂ν,EqOn (v p) h (Icc 0 1) ∨ EqOn (v p) (-h) (Icc 0 1)):
    (∀p,EqOn (v p) h (Icc 0 1)) ∨ (∀p,EqOn (v p) (-h) (Icc 0 1)):=by
  let r:=fun p=>v p 0/h 0;have U:(0:ℝ)∈Icc 0 1:=left_mem_Icc.mpr zero_le_one
  have V:Continuous r:=(C 0 U).div_const _
  have E:(fun p=>r p^2)=ᵐ[ν](fun _=>1):=by
    filter_upwards[W] with p P;rcases P with P|P
    · change (v p 0/h 0)^2=1;rw[P U,div_self A];norm_num
    · change (v p 0/h 0)^2=1;have N:v p 0= -h 0:=P U;rw[N,neg_div,div_self A];norm_num
  have Q:=Measure.eq_of_ae_eq E (V.pow 2) continuous_const
  obtain L|L:=qUniform_sign V (congrFun Q)
  · left;apply qUniform_upgrade (ν:=ν) C;filter_upwards[W] with p P
    rcases P with P|P
    · exact P
    · have B:v p 0= -h 0:=P U;have Z:v p 0=h 0:=(div_eq_one_iff_eq A).mp (L p);exact (A (by linarith)).elim
  · right;apply qUniform_upgrade (ν:=ν) C;filter_upwards[W] with p P
    rcases P with P|P
    · have B:=P U;have Z:v p 0= -1*h 0:=(div_eq_iff A).mp (L p);exact (A (by linarith)).elim
    · exact P
variable [IsProbabilityMeasure ν] {c:QFrame X}
/-- Rigidity with no selected sign other than that of the external source. -/
theorem euclidean_unique_source (μ:ℝ){g j:ℝ}(G:0<g)(S:|j|∈Ioo (0:ℝ) (qCriticalSource g (qAEnd g))){v:X→ℝ→ℝ}
    (F:QEuclideanAdmissible ν c μ (qCritical μ) g j v)(C:∀u∈Icc (0:ℝ) 1,Continuous (fun p=>v p u)):
    let h:=qRatioField (qSignedOrder g j) (g*(qSignedOrder g j)^2)
    qGibbs μ g j≤qEuclideanEnergy ν c μ (qCritical μ) g j v ∧
    (qEuclideanEnergy ν c μ (qCritical μ) g j v=qGibbs μ g j ↔ ∀p,EqOn (v p) h (Icc 0 1)):=by
  let h:=qRatioField (qSignedOrder g j) (g*(qSignedOrder g j)^2)
  have R:=euclidean_slicing F (fun k K=>(critical_source_equilibrium μ G S K).1)
  refine ⟨R.1,?_,?_⟩
  · intro E;apply qUniform_upgrade (ν:=ν) C;filter_upwards[R.2 E,F.fibre] with p V P using (critical_source_equilibrium μ G S P).2.mp V
  · intro E;rw[qEuclidean_congr ν c μ (qCritical μ) g j E,qEuclidean_const];rfl
theorem euclidean_disordered (μ:ℝ){κ g:ℝ}(G:0<g)(K:qCritical μ≤κ){v:X→ℝ→ℝ}
    (F:QEuclideanAdmissible ν c μ κ g 0 v)(C:∀u∈Icc (0:ℝ) 1,Continuous (fun p=>v p u)):
    0≤qEuclideanEnergy ν c μ κ g 0 v ∧ (qEuclideanEnergy ν c μ κ g 0 v=0 ↔ ∀p,EqOn (v p) 0 (Icc 0 1)):=by
  have R:=euclidean_slicing F (L:=0) (fun k D=>by simpa[qDrivenEnergy] using (disordered_unique_minimum G K D).1)
  refine ⟨R.1,?_,?_⟩
  · intro E;apply qUniform_upgrade (ν:=ν) C;filter_upwards[R.2 E,F.fibre] with p V P
    exact (disordered_unique_minimum G K P).2.mp (by simpa[qDrivenEnergy] using V)
  · intro E;rw[qEuclidean_congr ν c μ κ g 0 E,qEuclidean_const];simp[qDrivenEnergy,qEnergy,qLocalAction,qKinetic,qPot]
theorem euclidean_condensed [PreconnectedSpace X]{μ κ g α:ℝ}(G:0<g)(A:α≠0)(T:qSmall (g*α^2))(B:qBeta μ α (g*α^2)=κ*α){v:X→ℝ→ℝ}
    (F:QEuclideanAdmissible ν c μ κ g 0 v)(C:∀u∈Icc (0:ℝ) 1,Continuous (fun p=>v p u)):
    let h:=qRatioField α (g*α^2)
    qProbeEnergy μ κ g α≤qEuclideanEnergy ν c μ κ g 0 v ∧ (qEuclideanEnergy ν c μ κ g 0 v=qProbeEnergy μ κ g α ↔
      (∀p,EqOn (v p) h (Icc 0 1)) ∨ (∀p,EqOn (v p) (-h) (Icc 0 1))):=by
  let h:=qRatioField α (g*α^2)
  have R:=euclidean_slicing F (fun k D=>by simpa[qDrivenEnergy] using robin_global_probe_minimum G A T B D)
  refine ⟨R.1,?_,?_⟩
  · intro E;apply qUniform_dichotomy (ν:=ν) (show h 0≠0 by simpa[h,qRatio_zero] using A) C
    filter_upwards[R.2 E,F.fibre] with p V P using (condensed_minimizer_iff G A T B P).mp (by simpa[qDrivenEnergy] using V)
  · rintro (E|E)
    · rw[qEuclidean_congr ν c μ κ g 0 E,qEuclidean_const];simp[qDrivenEnergy,h,qEnergy_branch]
    · rw[qEuclidean_congr ν c μ κ g 0 E,qEuclidean_const];simp[qDrivenEnergy,h,qEnergy_neg,qEnergy_branch]
#print axioms euclidean_unique_source
#print axioms euclidean_condensed
#print axioms euclidean_disordered
end
end AdS4CFT3.Scalar.Thermal
