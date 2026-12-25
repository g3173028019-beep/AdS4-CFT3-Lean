import AdS4CFT3.TwistedFlavorFourCurvature
/-! # Finite physical Bethe minimax with wall-saturating test phases -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent
open scoped Topology
def closedBox {N:ℕ}(p:Region)(a:Fin N→ℝ):Prop:=∀i,a i∈Icc (lower p/2) (upper p/2)
theorem closed_pairs {N:ℕ}{p:Region}{a:Fin N→ℝ}(A:closedBox p a)(i j:Fin N):a i+a j∈Icc (lower p) (upper p):=by
  refine ⟨?_,?_⟩ <;>linarith [(A i).1,(A j).1,(A i).2,(A j).2]
theorem path_cont {N:ℕ}(p:Region)(k:ℕ)(η:ℝ)(r:Fin N→ℝ)(R:Antitone r)(b:ℝ→Fin N→ℝ)(C:∀i,Continuous (fun s=>b s i)):
    Continuous (fun s=>energy p k η r (b s)):=by
  have P(i j:Fin N):Continuous (fun s=>pair p r (b s) i j):=by
    unfold pair;rw [ordered_dist R];exact (V_angle_cont p (abs_nonneg _)).comp ((C i).add (C j))
  have L:Continuous (fun s=>∑i:Fin N,r i*(b s i-η/2)):=continuous_finsetSum _ (fun i _=>continuous_const.mul ((C i).sub continuous_const))
  have J:Continuous (fun s=>∑i:Fin N,∑j:Fin N,pair p r (b s) i j):=continuous_finsetSum _ (fun i _=>continuous_finsetSum _ (fun j _=>P i j))
  exact (continuous_const.mul L).add (J.div_const 2)
theorem saddle_max_closed {N k:ℕ}{p:Region}{η:ℝ}(hk:0<k){w:Point N}(S:Baryonic.State p (levelTime k hk) η w){b:Fin N→ℝ}(B:closedBox p b):
    energy p k η (rpart w) b≤energy p k η (rpart w) (apart w):=by
  let c:=(lower p+upper p)/4
  have cent:c∈Ioo (lower p/2) (upper p/2):=by dsimp [c];constructor <;>linarith [window_pos p]
  let β:=fun (τ:ℝ)(i:Fin N)=>(1-τ)*c+τ*b i
  let A:={τ:ℝ|energy p k η (rpart w) (β τ)≤energy p k η (rpart w) (apart w)}
  have close:IsClosed A:=isClosed_le (path_cont p k η (rpart w) (strict_order hk S).antitone β (fun i=>by unfold β;fun_prop)) continuous_const
  have sub:Ioo (0:ℝ) 1⊆A:=by
    intro τ hτ;apply saddle_max hk S
    intro i;change _<(1-τ)*c+τ*b i ∧ (1-τ)*c+τ*b i<_
    have p0:0<1-τ:=sub_pos.mpr hτ.2
    constructor
    · nlinarith only [mul_lt_mul_of_pos_left cent.1 p0,mul_le_mul_of_nonneg_left (B i).1 hτ.1.le]
    · nlinarith only [mul_lt_mul_of_pos_left cent.2 p0,mul_le_mul_of_nonneg_left (B i).2 hτ.1.le]
  have one:(1:ℝ)∈closure (Ioo (0:ℝ) 1):=by rw [closure_Ioo (by norm_num)];exact ⟨zero_le_one,le_rfl⟩
  have endp:=close.closure_subset_iff.mpr sub one
  change energy p k η (rpart w) (β 1)≤_ at endp
  simpa [β] using endp
#print axioms saddle_max_closed
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
