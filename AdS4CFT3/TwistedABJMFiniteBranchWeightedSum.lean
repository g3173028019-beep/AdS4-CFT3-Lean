import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Basic
/-! # Finite moving-spectrum signed sum criterion
For a family of finite physical spectra, a fixed finite collection
of persistent pairwise distinct branches can be separated from extra
points. If the number of all points is locally bounded and every
extra point has uniformly vanishing weight, then the full complex
sum converges to the sum of the limiting branch weights. No positive
weight or phase assumption is required. -/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Filter Finset
variable {P X A:Type*}[Fintype A]
variable {F:Filter P}

theorem finite_moving_signed_sum_limit
    (S:P→Finset X)(G:A→P→X)(w:P→X→ℂ)(w₀:A→ℂ)(C:ℕ)
    (I:∀ᶠp in F,Function.Injective (fun a=>G a p))
    (M:∀ᶠp in F,∀a,G a p∈S p)
    (B:∀ᶠp in F,(S p).card≤C)
    (T:∀a,Tendsto (fun p=>w p (G a p)) F (𝓝 (w₀ a)))
    (R:∀ε:ℝ,0<ε→∀ᶠp in F,∀x∈S p,(∀a,x≠G a p)→‖w p x‖<ε):
    Tendsto (fun p=>∑x∈S p,w p x) F (𝓝 (∑a:A,w₀ a)):=by
  classical
  let K(p:P):Finset X:=univ.image (fun a:A=>G a p)
  let E(p:P):Finset X:=S p\K p
  have Ebound:∀ᶠp in F,(E p).card≤C:=B.mono (fun p h=>
    (card_le_card (sdiff_subset (s:=S p) (t:=K p))).trans h)
  have extra:Tendsto (fun p=>∑x∈E p,w p x) F (𝓝 0):=by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero]
    apply Metric.tendsto_nhds.mpr
    intro ε ep
    have scale:0<ε/((C:ℝ)+1):=div_pos ep (by positivity)
    filter_upwards [Ebound,R _ scale] with p HB HR
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _)]
    calc
      ‖∑x∈E p,w p x‖≤∑x∈E p,‖w p x‖:=norm_sum_le _ _
      _≤∑_x∈E p,ε/((C:ℝ)+1):=sum_le_sum (fun x HX=>by
        have h:=mem_sdiff.mp HX
        exact (HR x h.1 (fun a eq=>h.2 (mem_image.mpr ⟨a,mem_univ _,eq.symm⟩))).le)
      _=(E p).card*(ε/((C:ℝ)+1)):=by simp
      _≤(C:ℝ)*(ε/((C:ℝ)+1)):=mul_le_mul_of_nonneg_right (by exact_mod_cast HB) scale.le
      _<ε:=by
        rw [←mul_div_assoc]
        exact (div_lt_iff₀ (by positivity:0<(C:ℝ)+1)).mpr (by nlinarith)
  have keep:Tendsto (fun p=>∑a:A,w p (G a p)) F (𝓝 (∑a:A,w₀ a)):=
    tendsto_finsetSum univ (fun a _=>T a)
  have eq:∀ᶠp in F,(∑x∈S p,w p x)=(∑a:A,w p (G a p))+∑x∈E p,w p x:=by
    filter_upwards [I,M] with p hi hm
    have sub:K p⊆S p:=by
      intro x hx
      obtain ⟨a,_,rfl⟩:=mem_image.mp hx
      exact hm a
    calc
      _=(∑x∈K p,w p x)+∑x∈E p,w p x:=by
        rw [add_comm]
        exact (sum_sdiff sub).symm
      _=_:=by rw [show (∑x∈K p,w p x)=∑a:A,w p (G a p) from
        sum_image (fun a _ b _ h=>hi h)]
  simpa only [add_zero] using ((keep.add extra).congr' (eq.mono (fun p H=>H.symm)))

#print axioms finite_moving_signed_sum_limit
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
