import AdS4CFT3.ThermalRobinStrip

/-! At the critical real Robin coupling the lowest near-static *actual
retarded pole* enters the lower half-plane with ω(ξ)=−iD ξ²+o(ξ²), D>0.
No hydrodynamics or assumed pole ansatz is used. Here ξ labels the H²
spectral edge, so this is critical relaxation, not a conserved translation
current or a proof of ordinary spatial heat diffusion on flat space. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

lemma parabola_above {s m:ℝ}(S:0<s)(U:s<1)(M:m< -relaxD s):
    ∀ᶠ t:ℝ in 𝓝[≠]0, criticalRobin s<euclidRobin s t (m*t^2):=by
  have B:0< -horizonSlope s 0 0*(m+relaxD s):=mul_pos_of_neg_of_neg (neg_neg_of_pos (horizonSlope_pos S U 0 0)) (by linarith)
  filter_upwards [(critical_scaling S U m).eventually_const_lt B,self_mem_nhdsWithin] with t H T
  rw[lt_div_iff₀ (sq_pos_of_ne_zero (show t≠0 from T)),zero_mul] at H;exact sub_pos.mp H
lemma parabola_below {s m:ℝ}(S:0<s)(U:s<1)(M: -relaxD s<m):
    ∀ᶠ t:ℝ in 𝓝[≠]0,euclidRobin s t (m*t^2)<criticalRobin s:=by
  have B: -horizonSlope s 0 0*(m+relaxD s)<0:=mul_neg_of_neg_of_pos (neg_neg_of_pos (horizonSlope_pos S U 0 0)) (by linarith)
  filter_upwards [(critical_scaling S U m).eventually_lt_const B,self_mem_nhdsWithin] with t H T
  rw[div_lt_iff₀ (sq_pos_of_ne_zero (show t≠0 from T)),zero_mul] at H;exact sub_neg.mp H
lemma quad_small (m:ℝ){e:ℝ}(E:0<e):∀ᶠ t:ℝ in 𝓝[≠]0,|m*t^2|<e:=by
  have F:Continuous (fun t:ℝ=>|m*t^2|):=by fun_prop
  exact (F.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds |>.eventually_lt_const (by simpa only[zero_pow (by norm_num:2≠0),mul_zero,abs_zero] using E)
lemma id_small {e:ℝ}(E:0<e):∀ᶠ t:ℝ in 𝓝[≠]0,|t|<e:=(continuous_abs.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds |>.eventually_lt_const (abs_zero (α:=ℝ) ▸ E)

def poleNear (s e k:ℝ):ℝ:=open Classical in if h:∃y:ℝ, |y|<e ∧ euclidRobin s k y=criticalRobin s then h.choose else 0
lemma poleNear_spec {s e k:ℝ}(H:∃y:ℝ,|y|<e ∧ euclidRobin s k y=criticalRobin s):|poleNear s e k|<e ∧ euclidRobin s k (poleNear s e k)=criticalRobin s:=by
  classical
  unfold poleNear;rw[dif_pos H];exact H.choose_spec
private lemma small_bracket {s e:ℝ}(S:0<s)(U:s<1)(E:0<e)
    (B:∀k g:ℝ,|k|<e→|g|<e→0<abscissa s g ∧ -1<g ∧ deriv (euclidRobin s k) g<0):
    ∀ᶠ t:ℝ in 𝓝[≠]0,|poleNear s e t|<e ∧ euclidRobin s t (poleNear s e t)=criticalRobin s:=by
  let a:= -relaxD s-1;let b:= -relaxD s+1
  have A:a< -relaxD s:=by unfold a;linarith
  have C: -relaxD s<b:=by unfold b;linarith
  filter_upwards [parabola_above S U A,parabola_below S U C,quad_small a E,quad_small b E,id_small E] with t H J I K T
  have L:a*t^2≤b*t^2:=mul_le_mul_of_nonneg_right (A.trans C).le (sq_nonneg t)
  have Q(v:ℝ)(V:v∈Icc (a*t^2) (b*t^2)):|v|<e:=abs_lt.mpr ⟨(abs_lt.mp I).1.trans_le V.1,V.2.trans_lt (abs_lt.mp K).2⟩
  obtain ⟨g,F,R⟩:=intermediate_value_Icc' L (f:=euclidRobin s t)
    (fun y Y=>(euclid_cr_deriv (xi:=t) S (B t y T (Q y Y)).1).continuousAt.continuousWithinAt)
    (show criticalRobin s∈Icc (euclidRobin s t (b*t^2)) (euclidRobin s t (a*t^2)) from ⟨J.le,H.le⟩)
  exact poleNear_spec ⟨g,Q g F,R⟩

theorem critical_relaxation {s:ℝ}(S:0<s)(U:s<1):
    ∃γ:ℝ→ℝ,γ 0=0 ∧ Tendsto (fun k=>γ k/k^2) (𝓝[≠]0) (𝓝 (-relaxD s)) ∧
      0<relaxD s ∧ ∀ᶠ k:ℝ in 𝓝[≠]0,γ k<0 ∧
        meromorphicOrderAt (mixedThermalGreen s (criticalRobin s) k) (imaginaryMode (γ k))= -1:=by
  obtain ⟨e,E,B⟩:=local_thermal_box S U
  have M(k:ℝ)(K:|k|<e):StrictAntiOn (euclidRobin s k) (Ioo (-e) e):=by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro g G;exact (euclid_cr_deriv (xi:=k) S (B k g K (abs_lt.mpr G)).1).continuousAt.continuousWithinAt
    · intro g G;exact (B k g K (abs_lt.mpr (interior_subset G))).2.2
  let r:=poleNear s e
  have Z:euclidRobin s 0 0=criticalRobin s:=euclid_edge s 0
  have E0:|(0:ℝ)|<e:=by rwa[abs_zero]
  have J:=poleNear_spec (s:=s) (e:=e) (k:=0) ⟨0,E0,Z⟩
  have R:r 0=0:=(M 0 E0).injOn (abs_lt.mp J.1) (abs_lt.mp E0) (J.2.trans Z.symm)
  have H:∀ᶠ t:ℝ in 𝓝[≠]0,|r t|<e ∧ euclidRobin s t (r t)=criticalRobin s:=small_bracket S U E B
  have T:Tendsto (fun k=>r k/k^2) (𝓝[≠]0) (𝓝 (-relaxD s)):=by
    apply tendsto_order.mpr;constructor
    · intro m L;filter_upwards [H,parabola_above S U L,quad_small m E,id_small E,self_mem_nhdsWithin] with k J V A K N
      rw[lt_div_iff₀ (sq_pos_of_ne_zero (show k≠0 from N))];by_contra! F
      have C:=(M k K).antitoneOn (abs_lt.mp J.1) (abs_lt.mp A) F
      exact V.not_ge (C.trans J.2.le)
    · intro m L;filter_upwards [H,parabola_below S U L,quad_small m E,id_small E,self_mem_nhdsWithin] with k J V A K N
      rw[div_lt_iff₀ (sq_pos_of_ne_zero (show k≠0 from N))];by_contra! F
      have C:=(M k K).antitoneOn (abs_lt.mp A) (abs_lt.mp J.1) F
      exact V.not_ge (J.2.ge.trans C)
  refine ⟨r,R,T,relaxD_pos S U,?_⟩
  filter_upwards [H,T.eventually_lt_const (neg_neg_of_pos (relaxD_pos S U)),id_small E,self_mem_nhdsWithin] with k J N K Q
  rw[div_lt_iff₀ (sq_pos_of_ne_zero (show k≠0 from Q)),zero_mul] at N
  have F:=B k (r k) K J.1
  exact ⟨N,near_pole_simple S F.2.1 F.2.2.ne J.2⟩

#print axioms critical_relaxation
end
end AdS4CFT3.Scalar.Thermal
