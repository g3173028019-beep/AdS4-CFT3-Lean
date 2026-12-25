import AdS4CFT3.DiskQESAngularPhaseMeasuredMode

/-!
# Actual finite phase-resolved physical disk graph

Independent phases give every finite real Fourier graph rather
than only reflection-symmetric cosine graphs. Derivatives
are the literal finite sums of the true radial and angular
mode jets, and the full disk finite-energy and UV trace
contracts follow from each physical phase mode. The correcting
graph may have noncompact generated sources; no uniform
pointwise energy estimate beyond the physical integrability
contract is imposed on it.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def phaseFiniteGraph (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ) (t φ : ℝ) :=
  ∑i∈s,u i t*cos ((n i:ℝ)*φ+α i)

theorem phase_finite_graph_radial (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)) {t : ℝ} (T : t∈Ioo (0:ℝ) 1) (φ : ℝ):
    graphRadial (phaseFiniteGraph s n α u) t φ=
      ∑i∈s,phaseModeR (n i) (α i) (u i) (t,φ) := by
  have D (i : ι) (I : i∈s):HasDerivAt (fun x=>u i x*cos ((n i:ℝ)*φ+α i))
      (deriv (u i) t*cos ((n i:ℝ)*φ+α i)) t:=(((U i I) t T).1.hasDerivAt).mul_const _
  exact (HasDerivAt.fun_sum D).deriv

theorem phase_finite_graph_angular (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ) (t φ : ℝ):
    graphAngular (phaseFiniteGraph s n α u) t φ=
      ∑i∈s,phaseModeA (n i) (α i) (u i) (t,φ) := by
  have D (i : ι) (I : i∈s):HasDerivAt (fun φ=>u i t*cos ((n i:ℝ)*φ+α i))
      (-(n i:ℝ)*u i t*sin ((n i:ℝ)*φ+α i)) φ:=by
    apply ((((hasDerivAt_id' φ).const_mul (n i:ℝ)).add_const (α i)).cos.const_mul (u i t)).congr_deriv;ring
  exact (HasDerivAt.fun_sum D).deriv

theorem phase_finite_graph_jets (s : Finset ι) (n : ι→ℕ) (α : ι→ℝ) (u : ι→ℝ→ℝ)
    (U : ∀i∈s,radialC2 (u i)):InteriorGraphJets (phaseFiniteGraph s n α u) := by
  constructor
  · intro t T φ
    exact DifferentiableAt.fun_sum (fun i I=>((U i I) t T).1.mul_const _)
  · intro t T φ;unfold phaseFiniteGraph
    exact DifferentiableAt.fun_sum (fun i I=>by fun_prop)
  · intro t T φ
    have D:DifferentiableAt ℝ (fun t=>∑i∈s,phaseModeR (n i) (α i) (u i) (t,φ)) t:=by
      apply DifferentiableAt.fun_sum
      intro i I
      change DifferentiableAt ℝ (fun a=>deriv (u i) a*cos ((n i:ℝ)*φ+α i)) t
      exact ((U i I) t T).2.mul_const _
    apply D.congr_of_eventuallyEq
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    exact phase_finite_graph_radial s n α u U X φ
  · intro t T φ
    have D:DifferentiableAt ℝ (fun t=>∑i∈s,phaseModeA (n i) (α i) (u i) (t,φ)) t:=by
      apply DifferentiableAt.fun_sum
      intro i I
      change DifferentiableAt ℝ (fun a=>-(n i:ℝ)*u i a*sin ((n i:ℝ)*φ+α i)) t
      exact (((U i I) t T).1.const_mul (-(n i:ℝ))).mul_const _
    apply D.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>phase_finite_graph_angular s n α u x φ
  · intro t T φ
    have D:DifferentiableAt ℝ (fun φ=>∑i∈s,phaseModeR (n i) (α i) (u i) (t,φ)) φ:=by
      apply DifferentiableAt.fun_sum
      intro i I
      change DifferentiableAt ℝ (fun x=>deriv (u i) t*cos ((n i:ℝ)*x+α i)) φ
      fun_prop
    apply D.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>phase_finite_graph_radial s n α u U T x
  · intro t T φ
    have D:DifferentiableAt ℝ (fun φ=>∑i∈s,phaseModeA (n i) (α i) (u i) (t,φ)) φ:=by
      apply DifferentiableAt.fun_sum
      intro i I
      change DifferentiableAt ℝ (fun x=>-(n i:ℝ)*u i t*sin ((n i:ℝ)*x+α i)) φ
      fun_prop
    apply D.congr_of_eventuallyEq
    exact Eventually.of_forall fun x=>phase_finite_graph_angular s n α u t x

theorem phase_finite_graph_uniform_cubic (s : Finset ι) (q : ι→ℕ) (α : ι→ℝ) (f u : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedPhysicalModeResponse (q i) (f i) (u i)):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|phaseFiniteGraph s q α u t φ|≤C*t^3 := by
  classical
  let C : ι→ℝ:=fun i=>if I:i∈s then Classical.choose (S i I).uvCubic else 0
  have C0 (i:ι) (I:i∈s):0≤C i:=by unfold C;rw [dif_pos I];exact (Classical.choose_spec (S i I).uvCubic).1
  have H (i:ι) (I:i∈s) (t:ℝ) (T:t∈Icc (0:ℝ) 1):|u i t|≤C i*t^3:=by
    unfold C;rw [dif_pos I];exact (Classical.choose_spec (S i I).uvCubic).2 t T
  refine ⟨∑i∈s,C i,Finset.sum_nonneg C0,?_⟩
  intro t T φ
  unfold phaseFiniteGraph
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro i I
  rw [abs_mul]
  calc
    _≤|u i t| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    _≤C i*t^3:=by rw [mul_one];exact H i I t T

theorem phase_finite_physical_graph (s : Finset ι) (q : ι→ℕ) (α : ι→ℝ) (f u : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedPhysicalModeResponse (q i) (f i) (u i)):
    PhysicalFiniteGraph (phaseFiniteGraph s q α u) := by
  let A:=fun i=>phaseModeR (q i) (α i) (u i)
  let B:=fun i=>phaseModeA (q i) (α i) (u i)
  have U:∀i∈s,radialC2 (u i):=fun i I=>(S i I).equation.jets
  have MA(i:ι) (I:i∈s):Measurable (A i):=(phase_mode_measurable (S i I) (α i)).1
  have MB(i:ι) (I:i∈s):Measurable (B i):=(phase_mode_measurable (S i I) (α i)).2
  have MR:=Finset.measurable_sum s MA
  have MQ:=Finset.measurable_sum s MB
  have E:∀ᵐx ∂diskMeasure,measuredGraphR (phaseFiniteGraph s q α u) x=∑i∈s,A i x:=by
    filter_upwards [ae_actual_depth] with x X
    exact phase_finite_graph_radial s q α u U X x.2
  have G:∀ᵐx ∂diskMeasure,measuredGraphA (phaseFiniteGraph s q α u) x=∑i∈s,B i x:=
    ae_of_all _ fun x=>phase_finite_graph_angular s q α u x.1 x.2
  refine ⟨phase_finite_graph_jets s q α u U,?_,MR.aemeasurable.congr (Filter.EventuallyEq.symm E),MQ.aemeasurable.congr (Filter.EventuallyEq.symm G),?_,
    phase_finite_graph_uniform_cubic s q α f u S⟩
  · unfold measuredGraphHeight phaseFiniteGraph
    apply Finset.measurable_sum
    intro i I
    have H:Measurable (u i):=(S i I).heightMeasured
    exact (H.comp measurable_fst).mul (measurable_cos.comp ((measurable_const.mul measurable_snd).add measurable_const))
  · apply (finite_measured_quad s A B MA MB (fun i I=>phase_mode_measured_energy (S i I) (α i))).congr
    filter_upwards [E,G] with x X Y
    unfold fullQuad;rw [X,Y]

#print axioms phase_finite_graph_jets
#print axioms phase_finite_physical_graph
end AdS4CFT3.DiskQES.Angular
