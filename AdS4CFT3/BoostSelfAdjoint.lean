import AdS4CFT3.BoostClosure

/-! # The actual closed operator and its Mathlib adjoint
The infinitesimal polynomial boost is essentially skew-adjoint; i times
the closed boost is a self-adjoint observable in the unbounded-operator API. -/
namespace AdS4CFT3.BoostSelfAdjoint
open HilbertPackets BoostUnitary BoostDeficiency BoostClosure Set
open scoped Topology InnerProductSpace ComplexConjugate LinearPMap
noncomputable section

def raw (d : Dimension) (i : Fin 3) (a : ℂ) : H d →ₗ.[ℂ] H d := (G0 d i a).toLinearPMap
def closed (d : Dimension) (i : Fin 3) (a : ℂ) : H d →ₗ.[ℂ] H d := (G d i a).toLinearPMap

theorem raw_graph (d : Dimension) (i : Fin 3) (a : ℂ) : (raw d i a).graph=G0 d i a := by
  apply Submodule.toLinearPMap_graph_eq
  rintro _ ⟨p,rfl⟩ h
  change (↑p:H d)=0 at h
  have hp : p=0 := (UniformSpace.Completion.toComplₗᵢ (𝕜:=ℂ)).injective (by simpa using h)
  subst p;change j d (T d i a 0)=0;rw [map_zero,map_zero]

theorem closed_graph (d : Dimension) (i : Fin 3) (a : ℂ) : (closed d i a).graph=G d i a := by
  apply Submodule.toLinearPMap_graph_eq
  intro z hz hx
  apply UniformSpace.Completion.denseRange_coe.eq_zero_of_inner_left ℂ
  intro p
  have h:=weak_of_mem d i a hz p
  rw [hx,inner_zero_left,neg_zero] at h
  exact h

theorem closable (d : Dimension) (i : Fin 3) (a : ℂ) : (raw d i a).IsClosable :=
  ⟨closed d i a,by rw [raw_graph,closed_graph]⟩

theorem closure_eq (d : Dimension) (i : Fin 3) (a : ℂ) : (raw d i a).closure=closed d i a := by
  apply LinearPMap.eq_of_eq_graph
  rw [←(closable d i a).graph_closure_eq_closure_graph,raw_graph,closed_graph]

theorem domain_dense (d : Dimension) (i : Fin 3) (a : ℂ) : Dense ((closed d i a).domain:Set (H d)) := by
  apply UniformSpace.Completion.denseRange_coe.mono
  rintro _ ⟨p,rfl⟩;exact ⟨(j d p,j d (T d i a p)),core_mem d i a p,rfl⟩

private theorem flip {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {x y z w : V}
    (h : inner ℂ x y=inner ℂ z w) : inner ℂ y x=inner ℂ w z := by
  simpa only [inner_conj_symm] using congrArg (starRingEnd ℂ) h

theorem mem_graph_adjoint (d : Dimension) (i : Fin 3) (a : ℂ) (x y : H d) :
    (x,y)∈(closed d i a).adjoint.graph ↔ ∀ p : Boundary d,inner ℂ y (j d p)=inner ℂ x (j d (T d i a p)) := by
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint (domain_dense d i a),closed_graph,Submodule.mem_adjoint_iff]
  constructor
  · intro h p;exact flip (sub_eq_zero.mp (h _ _ (core_mem d i a p))).symm
  · intro h u v huv
    change inner ℂ v x-inner ℂ u y=0
    have hc : IsClosed {w:F d | inner ℂ w.2 x-inner ℂ w.1 y=0} :=
      isClosed_eq ((continuous_snd.inner continuous_const).sub (continuous_fst.inner continuous_const)) continuous_const
    apply closure_minimal (s:=((G0 d i a):Set (F d))) _ hc huv
    rintro _ ⟨p,rfl⟩;exact sub_eq_zero.mpr (flip (h p)).symm

private theorem neg_graph {V : Type*} [AddCommGroup V] [Module ℂ V] (A : V →ₗ.[ℂ] V) (x y : V) :
    (x,y)∈(-A).graph ↔ (x,-y)∈A.graph := by
  simp only [LinearPMap.mem_graph_iff,LinearPMap.neg_apply,neg_eq_iff_eq_neg];rfl

/-- The closure of the core has *exactly* negative adjoint, including domains. -/
theorem adjoint_eq_neg (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) :
    (raw d i a).closure.adjoint= -(raw d i a).closure := by
  rw [closure_eq];apply LinearPMap.eq_of_eq_graph;ext ⟨x,y⟩
  rw [mem_graph_adjoint,neg_graph,closed_graph,graph_iff d i ha]
  unfold Weak;simp only [inner_neg_left,neg_inj]

/-- The graph of the imaginary multiple is the graph of the real generator
rotated in its output coordinate, including the domain. -/
theorem observable_graph (d : Dimension) (i : Fin 3) (a : ℂ) (x y : H d) :
    (x,y)∈(Complex.I • closed d i a).graph ↔ (x,(-Complex.I) • y)∈G d i a := by
  rw [←closed_graph,LinearPMap.mem_graph_iff,LinearPMap.mem_graph_iff]
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨q,hq,?_⟩
    change Complex.I • closed d i a q=y at h
    rw [←h,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
  · rintro ⟨q,hq,h⟩;refine ⟨q,hq,?_⟩
    change Complex.I • closed d i a q=y
    rw [h,smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul]

theorem obs_weak (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (x y : H d) :
    (x,y)∈(Complex.I • closed d i a).graph ↔
      ∀ p : Boundary d, inner ℂ (j d p) y=inner ℂ (Complex.I • j d (T d i a p)) x := by
  rw [observable_graph,graph_iff d i ha]
  unfold Weak
  constructor
  · intro h p;apply flip
    have hh:=h p
    simp only [inner_smul_left,map_neg,Complex.conj_I,neg_neg] at hh
    change Complex.I*inner ℂ y (j d p)= -inner ℂ x (j d (T d i a p)) at hh
    have he : inner ℂ y (j d p)=Complex.I*inner ℂ x (j d (T d i a p)) := by
      linear_combination -Complex.I * hh + (inner ℂ y (j d p)) * Complex.I_sq
    rw [←inner_smul_right] at he
    exact he
  · intro h p
    have hh:=flip (h p)
    rw [inner_smul_right] at hh
    simp only [inner_smul_left,map_neg,Complex.conj_I,neg_neg]
    change Complex.I*inner ℂ y (j d p)= -inner ℂ x (j d (T d i a p))
    rw [hh,←mul_assoc,Complex.I_mul_I,neg_one_mul]

theorem observable_selfadjoint (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) :
    IsSelfAdjoint (Complex.I • (raw d i a).closure) := by
  rw [closure_eq,LinearPMap.isSelfAdjoint_def];apply LinearPMap.eq_of_eq_graph
  ext ⟨x,y⟩
  let O := Complex.I • closed d i a
  have hden : Dense (O.domain:Set (H d)) := domain_dense d i a
  rw [LinearPMap.adjoint_graph_eq_graph_adjoint hden,Submodule.mem_adjoint_iff,obs_weak d i ha x y]
  constructor
  · intro h p
    have hp : (j d p,Complex.I • j d (T d i a p))∈O.graph := by
      rw [show O=Complex.I • closed d i a from rfl,observable_graph,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul]
      exact core_mem d i a p
    exact (sub_eq_zero.mp (h _ _ hp)).symm
  · intro h u v huv
    have hk := (observable_graph d i a u v).mp huv
    have hc : IsClosed {w:F d | inner ℂ (Complex.I • w.2) x-inner ℂ w.1 y=0} :=
      isClosed_eq (((continuous_snd.const_smul Complex.I).inner continuous_const).sub (continuous_fst.inner continuous_const)) continuous_const
    have he : (u,(-Complex.I) • v)∈{w:F d | inner ℂ (Complex.I • w.2) x-inner ℂ w.1 y=0} := by
      apply closure_minimal (s:=((G0 d i a):Set (F d))) _ hc hk
      rintro _ ⟨p,rfl⟩;exact sub_eq_zero.mpr (h p).symm
    change inner ℂ (Complex.I • ((-Complex.I) • v)) x-inner ℂ u y=0 at he
    simpa only [smul_smul,mul_neg,Complex.I_mul_I,neg_neg,one_smul] using he

#print axioms adjoint_eq_neg
#print axioms observable_selfadjoint
end
end AdS4CFT3.BoostSelfAdjoint
