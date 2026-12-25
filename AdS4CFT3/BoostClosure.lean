import AdS4CFT3.BoostDeficiency
import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Topology.MetricSpace.Antilipschitz

/-! # Essential skew-adjointness on the polynomial domain
The graph closure of the actual core boost is computed, not stipulated.
The graph resolvent x+Tx is bounded below in graph norm; its range is
closed and contains a previously proved dense range. -/
namespace AdS4CFT3.BoostClosure
open HilbertPackets BoostAnalytic BoostUnitary BoostDeficiency Set
open scoped BigOperators InnerProductSpace Topology
noncomputable section

abbrev F (d : Dimension) := H d × H d

def emb (d : Dimension) (i : Fin 3) (a : ℂ) : Boundary d →ₗ[ℂ] F d :=
  (j d).prod ((j d).comp (T d i a))
def G0 (d : Dimension) (i : Fin 3) (a : ℂ) : Submodule ℂ (F d) := LinearMap.range (emb d i a)
abbrev G (d : Dimension) (i : Fin 3) (a : ℂ) := (G0 d i a).topologicalClosure

theorem core_mem (d : Dimension) (i : Fin 3) (a : ℂ) (p : Boundary d) :
    (j d p,j d (T d i a p))∈G d i a := (G0 d i a).le_topologicalClosure ⟨p,rfl⟩

theorem graph_norm (d : Dimension) (i : Fin 3) (a : ℂ) (z : F d) (hz : z∈G d i a) :
    ‖z.1+z.2‖^2=‖z.1‖^2+‖z.2‖^2 := by
  have hclosed : IsClosed {w:F d | ‖w.1+w.2‖^2=‖w.1‖^2+‖w.2‖^2} :=
    isClosed_eq ((continuous_fst.add continuous_snd).norm.pow _) ((continuous_fst.norm.pow _).add (continuous_snd.norm.pow _))
  apply closure_minimal (t:={w:F d | ‖w.1+w.2‖^2=‖w.1‖^2+‖w.2‖^2}) (s:=((G0 d i a):Set (F d))) _ hclosed hz
  rintro _ ⟨p,rfl⟩
  change ‖(↑p:H d)+(↑(T d i a p):H d)‖^2=‖(↑p:H d)‖^2+‖(↑(T d i a p):H d)‖^2
  rw [norm_add_sq (𝕜:=ℂ),UniformSpace.Completion.inner_coe]
  have hh:=congrArg RCLike.re (skew d i a p p)
  rw [inner_re_symm (T d i a p) p,map_neg] at hh
  linarith

def plus (d : Dimension) (i : Fin 3) (a : ℂ) : G d i a →L[ℂ] H d :=
  ((ContinuousLinearMap.fst ℂ (H d) (H d))+(ContinuousLinearMap.snd ℂ (H d) (H d))).comp (G d i a).subtypeL

theorem below (d : Dimension) (i : Fin 3) (a : ℂ) (z : G d i a) : ‖z‖≤‖plus d i a z‖ := by
  have h:=graph_norm d i a z.val z.property
  change max ‖z.val.1‖ ‖z.val.2‖≤‖z.val.1+z.val.2‖
  apply max_le <;> nlinarith [norm_nonneg (z.val.1+z.val.2),norm_nonneg z.val.1,norm_nonneg z.val.2,
    sq_nonneg ‖z.val.1‖,sq_nonneg ‖z.val.2‖]

theorem onto (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) : Function.Surjective (plus d i a) := by
  let f := plus d i a
  have hanti : AntilipschitzWith 1 f := by
    apply AntilipschitzWith.of_le_mul_dist;intro x y
    simpa only [NNReal.coe_one,one_mul,dist_eq_norm,map_sub] using below d i a (x-y)
  have hc := hanti.isClosed_range f.uniformContinuous
  have dense := dense_shift d i ha (r:=-1) (by norm_num)
  have hsub : Set.range (shifted d i a (-1))⊆Set.range f := by
    rintro _ ⟨p,rfl⟩;refine ⟨⟨_,core_mem d i a p⟩,?_⟩
    change j d p+j d (T d i a p)=j d (T d i a p)-((-1:ℝ):ℂ) • j d p
    simp [add_comm]
  intro x
  exact closure_minimal hsub hc (dense x)

/-- Weak graph-adjoint identity tested only on independent polynomials. -/
def Weak (d : Dimension) (i : Fin 3) (a : ℂ) (z : F d) :=
  ∀ p : Boundary d,inner ℂ z.2 (j d p)= -inner ℂ z.1 (j d (T d i a p))

theorem weak_of_mem (d : Dimension) (i : Fin 3) (a : ℂ) {z : F d} (hz : z∈G d i a) :
    Weak d i a z := by
  intro p
  have hc : IsClosed {w:F d | inner ℂ w.2 (j d p)= -inner ℂ w.1 (j d (T d i a p))} :=
    isClosed_eq (continuous_snd.inner continuous_const) (continuous_fst.inner continuous_const).neg
  apply closure_minimal (s:=((G0 d i a):Set (F d))) _ hc hz
  rintro _ ⟨q,rfl⟩;exact (by
    change inner ℂ (↑(T d i a q):H d) (↑p:H d)= -inner ℂ (↑q:H d) (↑(T d i a p):H d)
    simp only [UniformSpace.Completion.inner_coe];exact skew d i a q p)

/-- Exact maximal graph equality; in particular, no extension parameter
or undetermined boundary condition remains. -/
theorem graph_iff (d : Dimension) (i : Fin 3) {a : ℂ} (ha : ‖a‖≤1) (z : F d) :
    z∈G d i a ↔ Weak d i a z := by
  refine ⟨weak_of_mem d i a,fun h=>?_⟩
  obtain ⟨u,hu⟩ := onto d i ha (z.1+z.2)
  change u.val.1+u.val.2=z.1+z.2 at hu
  have h2 : z.2-u.val.2= -(z.1-u.val.1) := by abel_nf at hu ⊢;linear_combination (norm:=abel) -hu
  have hw : Weak d i a u.val := weak_of_mem _ _ _ u.property
  have eqx : z.1-u.val.1=0 := no_defect d i ha (r:=1) one_ne_zero _ (fun p=>by
    have hv := congrArg (fun w:H d=>inner ℂ w (j d p)) h2
    change inner ℂ (z.2-u.val.2) (j d p)=inner ℂ (-(z.1-u.val.1)) (j d p) at hv
    rw [inner_sub_left,inner_neg_left,h p,hw p] at hv
    simp only [inner_sub_left,Complex.ofReal_one,one_mul] at hv ⊢
    linear_combination -hv)
  have hx:=sub_eq_zero.mp eqx
  have hy:=sub_eq_zero.mp (h2.trans (by rw [eqx,neg_zero]))
  exact (Prod.ext hx hy) ▸ u.property

#print axioms graph_iff
end
end AdS4CFT3.BoostClosure
