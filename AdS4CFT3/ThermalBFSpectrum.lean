import AdS4CFT3.ThermalBFMonotone
import Mathlib.Analysis.PSeries

/-! The renormalized saturated-BF Euclidean response is a strict
decreasing bijection from positive growth rate onto its open response
half-line at every H² momentum. A harmonic-scale digamma estimate
establishes unboundedness; a nonconstant real-analytic germ upgrades
monotonicity even at complex Matsubara arguments. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Set Filter
open scoped Topology
noncomputable section

lemma bfZ_time_analytic (k g:ℝ):AnalyticAt ℝ (bfZ k) g:=by
  unfold bfZ vertical
  apply AnalyticAt.add _ analyticAt_const
  exact (Complex.ofRealCLM.analyticAt _).comp (x:=g) (f:=fun v:ℝ=>(1+v)/2) (by fun_prop)
lemma bfEuclid_analytic (k:ℝ){g:ℝ}(G: -1<g):AnalyticAt ℝ (bfEuclid k) g:=by
  have X:0<(bfZ k g).re:=by rw[bfZ_re];linarith
  have Q:=((dg_analytic X).restrictScalars (𝕜:=ℝ)).comp (x:=g) (f:=bfZ k) (bfZ_time_analytic k g)
  exact analyticAt_const.sub ((Complex.reCLM.analyticAt _).comp Q)
/-- A nonconstant analytically continued monotone function cannot develop
a flat interval. The recurrence explicitly witnesses nonconstancy. -/
theorem bf_time_strict (k:ℝ):StrictAntiOn (bfEuclid k) (Ici 0):=by
  intro x X y Y H;have V:bfEuclid k y≤bfEuclid k x:=bf_time_anti k X Y H.le
  apply lt_of_le_of_ne V;intro E
  let t:=(x+y)/2;have XT:x<t:=by unfold t;linarith
  have TY:t<y:=by unfold t;linarith
  have T:0<t:=lt_of_le_of_lt X XT
  have A:AnalyticOnNhd ℝ (bfEuclid k) (Ioi (-1:ℝ)):=fun z Z=>bfEuclid_analytic k Z
  have F:bfEuclid k =ᶠ[𝓝 t] fun _=>bfEuclid k x:=by
    filter_upwards [Ioo_mem_nhds XT TY] with q Q
    have G:0≤q:=(show 0≤x from X).trans Q.1.le
    exact le_antisymm (bf_time_anti k X G Q.1.le) (E ▸ bf_time_anti k G Y Q.2.le)
  have J:=A.eqOn_of_preconnected_of_eventuallyEq (fun _ _=>analyticAt_const) isPreconnected_Ioi (show t∈Ioi (-1:ℝ) by change -1<t;linarith) F
  have L:=J (show t+2∈Ioi (-1:ℝ) by change -1<t+2;linarith)
  have R:=J (show t∈Ioi (-1:ℝ) by change -1<t;linarith)
  dsimp only at L R;linarith only[L,R,bfEuclid_shift k T.le,bfStride_pos k T.le]

lemma bf_stride_harmonic (k:ℝ)(n:ℕ):1/(1+k^2)*(1/((n:ℝ)+1))≤bfStride k (2*n):=by
  let x:=1+2*(n:ℝ);have X:1≤x:=by unfold x;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have XP:0<x:=by linarith
  have A:0<1+k^2:=by positivity
  have B:0<(n:ℝ)+1:=by positivity
  have C:0<x^2+k^2:=by positivity
  have Z:1≤x*(x+1):=by nlinarith only[X,sq_nonneg (x-1)]
  have V:=mul_le_mul_of_nonneg_left Z (sq_nonneg k)
  change 1/(1+k^2)*(1/((n:ℝ)+1))≤2*x/(x^2+k^2)
  rw[one_div_mul_one_div];apply (div_le_div_iff₀ (mul_pos A B) C).mpr
  have W:2*((n:ℝ)+1)=x+1:=by unfold x;ring
  calc 1*(x^2+k^2)≤x*(x+1)*(1+k^2):=by nlinarith only[V,XP]
       _=_:=by rw[←W];ring
lemma bf_harmonic_bound (k:ℝ)(n:ℕ):
    bfEuclid k (2*n)≤bfEuclid k 0-1/(1+k^2)*(∑i∈Finset.range n,1/((i:ℝ)+1)):=by
  induction n with
  | zero=>simp
  | succ n H=>
    rw[Nat.cast_succ,show 2*((n:ℝ)+1)=2*n+2 by ring,Finset.sum_range_succ]
    have V:=bfEuclid_shift k (show 0≤2*(n:ℝ) by positivity)
    linarith only[H,V,bf_stride_harmonic k n]
theorem bf_time_top (k:ℝ):Tendsto (bfEuclid k) atTop atBot:=by
  let c:=1/(1+k^2);have C:0<c:=by unfold c;positivity
  have L:=Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop C
  apply tendsto_atBot.mpr;intro b
  obtain ⟨n,N⟩:=(L.eventually_gt_atTop (bfEuclid k 0-b)).exists
  filter_upwards [eventually_ge_atTop (2*(n:ℝ))] with g G
  have X:0≤2*(n:ℝ):=by positivity
  apply (bf_time_anti k X (X.trans G) G).trans
  have J:=bf_harmonic_bound k n;change bfEuclid k 0-b<c*∑i∈Finset.range n,1/((i:ℝ)+1) at N;unfold c at N;linarith

/-- The physical eigenvalue equation B_μ=κ has exactly one growing
imaginary frequency at k precisely below the momentum-dependent threshold.
No self-adjointness assumption and no gamma-ratio endpoint substitution. -/
theorem bf_imaginary_root {k μ κ:ℝ}(M:0<μ):
    (∃!g:ℝ,0<g ∧ bfScheme k (imaginaryMode g) μ=(κ:ℂ)) ↔ κ<bfEuclid k 0+Real.log μ:=by
  have E(g:ℝ): bfScheme k (imaginaryMode g) μ=(κ:ℂ) ↔ bfEuclid k g=κ-Real.log μ:=by rw[bfScheme,bf_imaginary,←Complex.ofReal_add,Complex.ofReal_inj];constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨g,⟨G,F⟩,_⟩;have V:bfEuclid k g<bfEuclid k 0:=bf_time_strict k (show 0∈Ici (0:ℝ) from le_refl (0:ℝ)) G.le G
    linarith [(E _).mp F]
  · intro H;obtain ⟨p,P,V⟩:=((eventually_gt_atTop (0:ℝ)).and ((bf_time_top k).eventually_lt_atBot (κ-Real.log μ))).exists
    obtain ⟨q,Q,J⟩:=intermediate_value_Icc' P.le (f:=bfEuclid k) (fun g G=>(bfEuclid_analytic k (by linarith [G.1])).continuousAt.continuousWithinAt) (show κ-Real.log μ∈Icc (bfEuclid k p) (bfEuclid k 0) from ⟨V.le,by linarith⟩)
    have T:0<q:=lt_of_le_of_ne Q.1 (by rintro rfl;linarith)
    refine ⟨q,⟨T,(E _).mpr J⟩,?_⟩;rintro t ⟨R,F⟩;exact (bf_time_strict k).injOn R.le T.le (((E _).mp F).trans J.symm)
#print axioms bf_imaginary_root
end
end AdS4CFT3.Scalar.Thermal
