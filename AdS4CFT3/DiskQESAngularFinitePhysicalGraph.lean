import AdS4CFT3.DiskQESAngularMixedPhysicalResponse

/-!
# True physical measured graph of finitely many actual output responses

The proper mode-specific physical response supplies measured height,
finite two-dimensional quadratic energy and a uniform cubic UV trace
for each output. Finite sums retain those properties, with cross
energy controlled nonlinearly by the positive quadratic bound; the
actual graph derivatives agree with sums of modal jets almost
everywhere on the physical disk. This is the finite-regulator
contract for the mixed nonlinear correction graph.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology BigOperators
namespace AdS4CFT3.DiskQES.Angular
open Harmonic
variable {ι : Type*}

def measuredGraphR (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) := graphRadial h x.1 x.2
def measuredGraphA (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) := graphAngular h x.1 x.2
def measuredGraphHeight (h : ℝ→ℝ→ℝ) (x : ℝ×ℝ) := h x.1 x.2

structure PhysicalFiniteGraph (h : ℝ→ℝ→ℝ) : Prop where
  jets : InteriorGraphJets h
  measuredHeight : Measurable (measuredGraphHeight h)
  measuredR : AEMeasurable (measuredGraphR h) diskMeasure
  measuredA : AEMeasurable (measuredGraphA h) diskMeasure
  finiteQuad : Integrable (fullQuad (measuredGraphR h) (measuredGraphA h)) diskMeasure
  uvCubic : ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|h t φ|≤C*t^3

theorem finite_measured_quad (s : Finset ι) (A B : ι→ℝ×ℝ→ℝ)
    (MA : ∀i∈s,Measurable (A i)) (MB : ∀i∈s,Measurable (B i))
    (I : ∀i∈s,Integrable (fullQuad (A i) (B i)) diskMeasure):
    Integrable (fullQuad (fun x=>∑i∈s,A i x) (fun x=>∑i∈s,B i x)) diskMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have E:fullQuad (fun _=>0) (fun _=>0)=(fun _=>0):=by funext x;unfold fullQuad quadratic;ring
    rw [E];exact integrable_zero _ _ _
  | @insert i s hi IH =>
    have A0:=MA i (Finset.mem_insert_self _ _)
    have B0:=MB i (Finset.mem_insert_self _ _)
    have I0:=I i (Finset.mem_insert_self _ _)
    have A1:=Finset.measurable_sum s (fun k K=>MA k (Finset.mem_insert_of_mem K))
    have B1:=Finset.measurable_sum s (fun k K=>MB k (Finset.mem_insert_of_mem K))
    have I1:=IH (fun k K=>MA k (Finset.mem_insert_of_mem K)) (fun k K=>MB k (Finset.mem_insert_of_mem K))
      (fun k K=>I k (Finset.mem_insert_of_mem K))
    have G:=corrected_quad_integrable A0.aemeasurable B0.aemeasurable A1.aemeasurable B1.aemeasurable I0 I1 1
    apply G.congr
    apply ae_of_all;intro x
    simp only [Finset.sum_insert hi,one_pow,one_mul]

theorem finite_graph_uniform_cubic (s : Finset ι) (q : ι→ℕ) (f u : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedPhysicalModeResponse (q i) (f i) (u i)):
    ∃C≥0,∀t∈Icc (0:ℝ) 1,∀φ,|finiteGraph s (fun i=>(q i:ℝ)) u t φ|≤C*t^3 := by
  classical
  let C : ι→ℝ:=fun i=>if I:i∈s then Classical.choose (S i I).uvCubic else 0
  have C0 (i:ι) (I:i∈s):0≤C i:=by unfold C;rw [dif_pos I];exact (Classical.choose_spec (S i I).uvCubic).1
  have H (i:ι) (I:i∈s) (t:ℝ) (T:t∈Icc (0:ℝ) 1):|u i t|≤C i*t^3:=by
    unfold C;rw [dif_pos I];exact (Classical.choose_spec (S i I).uvCubic).2 t T
  refine ⟨∑i∈s,C i,Finset.sum_nonneg C0,?_⟩
  intro t T φ
  unfold finiteGraph
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro i I
  rw [abs_mul]
  calc
    _≤|u i t| * 1:=mul_le_mul_of_nonneg_left (abs_cos_le_one _) (abs_nonneg _)
    _≤C i*t^3:=by rw [mul_one];exact H i I t T

theorem finite_physical_graph (s : Finset ι) (q : ι→ℕ) (f u : ι→ℝ→ℝ)
    (S : ∀i∈s,MixedPhysicalModeResponse (q i) (f i) (u i)):
    PhysicalFiniteGraph (finiteGraph s (fun i=>(q i:ℝ)) u) := by
  let n:=fun i=>(q i:ℝ)
  let A:=fun i=>harmonicJetR (n i) (deriv (u i))
  let B:=fun i=>harmonicJetA (n i) (u i)
  have U:∀i∈s,radialC2 (u i):=fun i I=>(S i I).equation.jets
  have MA(i:ι) (I:i∈s):Measurable (A i):=by
    have D:=measurable_deriv (u i)
    unfold A harmonicJetR wave;fun_prop
  have MB(i:ι) (I:i∈s):Measurable (B i):=by
    have D:=(S i I).heightMeasured
    unfold B harmonicJetA waveFlux wave;fun_prop
  have MR:=Finset.measurable_sum s MA
  have MQ:=Finset.measurable_sum s MB
  have E:∀ᵐx ∂diskMeasure,measuredGraphR (finiteGraph s n u) x=∑i∈s,A i x:=by
    filter_upwards [ae_actual_depth] with x X
    unfold measuredGraphR;rw [finite_graph_radial s n u U X x.2]
    unfold finiteRadialJet A harmonicJetR wave
    simp only [zero_mul,add_zero]
  have G:∀ᵐx ∂diskMeasure,measuredGraphA (finiteGraph s n u) x=∑i∈s,B i x:=by
    filter_upwards [ae_actual_depth] with x X
    unfold measuredGraphA;rw [finite_graph_angular s n u]
    unfold finiteAngularJet B harmonicJetA waveFlux wave
    rw [←Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl;intro i I;ring
  refine ⟨finite_graph_jets s n u U,?_,MR.aemeasurable.congr (Filter.EventuallyEq.symm E),MQ.aemeasurable.congr (Filter.EventuallyEq.symm G),?_,
    finite_graph_uniform_cubic s q f u S⟩
  · unfold measuredGraphHeight finiteGraph
    apply Finset.measurable_sum
    intro i I
    have H:Measurable (u i):=(S i I).heightMeasured
    exact (H.comp measurable_fst).mul (measurable_cos.comp (measurable_const.mul measurable_snd))
  · apply (finite_measured_quad s A B MA MB (fun i I=>(S i I).finiteEnergy)).congr
    filter_upwards [E,G] with x X Y
    unfold fullQuad;rw [X,Y]

#print axioms finite_graph_uniform_cubic
#print axioms finite_physical_graph
end AdS4CFT3.DiskQES.Angular
