import AdS4CFT3.ThermalBFScaling
import AdS4CFT3.ThermalBFStrip

/-! A true pole of the *continued* BF propagator in the critical crossover
κ=κc−a k². Its sign changes across a=7 ζ(3)/4. The result is from the
Euler/digamma response plus a uniform sign box, not an effective pole ansatz. -/
namespace AdS4CFT3.Scalar.Thermal
open Complex Real Filter Set
open scoped Topology
noncomputable section

def bfDrift (a:ℝ):ℝ:=4*a/Real.pi^2-bfRelaxD
def bfCrossTarget (a k:ℝ):ℝ:=bfEuclid 0 0-a*k^2
lemma bf_cross_scaling (a m:ℝ):Tendsto (fun k:ℝ=>(bfEuclid k (m*k^2)-bfCrossTarget a k)/k^2)
    (𝓝[≠]0) (𝓝 (-(Real.pi^2/4)*(m-bfDrift a))):=by
  have H:-(Real.pi^2/4)*(m+bfRelaxD)+a= -(Real.pi^2/4)*(m-bfDrift a):=by unfold bfDrift;field_simp [Real.pi_ne_zero] <;> ring
  rw[←H];apply ((bf_parabolic_scaling m).add_const a).congr'
  filter_upwards [self_mem_nhdsWithin] with k K;have N:k≠0:=K
  unfold bfCrossTarget;field_simp [N] <;> ring
lemma bf_cross_above {a m:ℝ}(M:m<bfDrift a):
    ∀ᶠ k:ℝ in 𝓝[≠]0,bfCrossTarget a k<bfEuclid k (m*k^2):=by
  have P:0< -(Real.pi^2/4)*(m-bfDrift a):=mul_pos_of_neg_of_neg (neg_neg_of_pos (by positivity [Real.pi_pos])) (sub_neg.mpr M)
  filter_upwards [(bf_cross_scaling a m).eventually_const_lt P,self_mem_nhdsWithin] with k H K
  rw[lt_div_iff₀ (sq_pos_of_ne_zero (show k≠0 from K)),zero_mul] at H;exact sub_pos.mp H
lemma bf_cross_below {a m:ℝ}(M:bfDrift a<m):
    ∀ᶠ k:ℝ in 𝓝[≠]0,bfEuclid k (m*k^2)<bfCrossTarget a k:=by
  have P: -(Real.pi^2/4)*(m-bfDrift a)<0:=mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity [Real.pi_pos])) (sub_pos.mpr M)
  filter_upwards [(bf_cross_scaling a m).eventually_lt_const P,self_mem_nhdsWithin] with k H K
  rw[div_lt_iff₀ (sq_pos_of_ne_zero (show k≠0 from K)),zero_mul] at H;exact sub_neg.mp H

def bfCrossPole (e a k:ℝ):ℝ:=open Classical in if h:∃g:ℝ, |g|<e ∧ bfEuclid k g=bfCrossTarget a k then h.choose else 0
lemma bfCrossPole_spec {e a k:ℝ}(H:∃g:ℝ, |g|<e ∧ bfEuclid k g=bfCrossTarget a k):
    |bfCrossPole e a k|<e ∧ bfEuclid k (bfCrossPole e a k)=bfCrossTarget a k:=by
  classical
  unfold bfCrossPole;rw[dif_pos H];exact H.choose_spec
private lemma bf_cross_root (a:ℝ){e:ℝ}(E:0<e)
    (B:∀k g:ℝ,|k|<e→|g|<e→ -1<g ∧ bfTimeSlope (k,g)<0):
    ∀ᶠ t:ℝ in 𝓝[≠]0, |bfCrossPole e a t|<e ∧ bfEuclid t (bfCrossPole e a t)=bfCrossTarget a t:=by
  let l:=bfDrift a-1;let r:=bfDrift a+1
  have L:l<bfDrift a:=by unfold l;linarith
  have R:bfDrift a<r:=by unfold r;linarith
  filter_upwards [bf_cross_above L,bf_cross_below R,quad_small l E,quad_small r E,id_small E] with t H J I K T
  have V:l*t^2≤r*t^2:=mul_le_mul_of_nonneg_right (L.trans R).le (sq_nonneg t)
  have Q(y:ℝ)(Y:y∈Icc (l*t^2) (r*t^2)):|y|<e:=abs_lt.mpr ⟨(abs_lt.mp I).1.trans_le Y.1,Y.2.trans_lt (abs_lt.mp K).2⟩
  obtain ⟨g,F,A⟩:=intermediate_value_Icc' V (f:=bfEuclid t)
    (fun y Y=>(bfEuclid_jet t (B t y T (Q y Y)).1).continuousAt.continuousWithinAt)
    (show bfCrossTarget a t∈Icc (bfEuclid t (r*t^2)) (bfEuclid t (l*t^2)) from ⟨J.le,H.le⟩)
  exact bfCrossPole_spec ⟨g,Q g F,A⟩

theorem saturated_critical_crossover (a:ℝ):
    ∃e:ℝ,0<e ∧ ∃γ:ℝ→ℝ,γ 0=0 ∧ Tendsto (fun k=>γ k/k^2) (𝓝[≠]0) (𝓝 (bfDrift a)) ∧
      ∀ᶠ k:ℝ in 𝓝[≠]0, |γ k|<e ∧ bfEuclid k (γ k)=bfCrossTarget a k ∧
        (∀g:ℝ, |g|<e→bfEuclid k g=bfCrossTarget a k→g=γ k) ∧
        ∀μ>0,meromorphicOrderAt (bfMixed k (bfCrossTarget a k+Real.log μ) μ) (imaginaryMode (γ k))= -1:=by
  obtain ⟨e,E,B⟩:=bf_local_box
  have M(k:ℝ)(K:|k|<e):StrictAntiOn (bfEuclid k) (Ioo (-e) e):=by
    apply strictAntiOn_of_deriv_neg (convex_Ioo _ _)
    · intro g G;exact (bfEuclid_jet k (B k g K (abs_lt.mpr G)).1).continuousAt.continuousWithinAt
    · intro g G;have F:=B k g K (abs_lt.mpr (interior_subset G));rw[(bfEuclid_jet k F.1).deriv];exact F.2
  let r:=bfCrossPole e a
  have E0:|(0:ℝ)|<e:=by rwa[abs_zero]
  have Z:bfEuclid 0 0=bfCrossTarget a 0:=by simp [bfCrossTarget]
  have J:=bfCrossPole_spec (e:=e) (k:=0) ⟨0,E0,Z⟩
  have R:r 0=0:=(M 0 E0).injOn (abs_lt.mp J.1) (abs_lt.mp E0) (J.2.trans Z.symm)
  have H:∀ᶠ t:ℝ in 𝓝[≠]0,|r t|<e ∧ bfEuclid t (r t)=bfCrossTarget a t:=bf_cross_root a E B
  have T:Tendsto (fun k=>r k/k^2) (𝓝[≠]0) (𝓝 (bfDrift a)):=by
    apply tendsto_order.mpr;constructor
    · intro m L;filter_upwards [H,bf_cross_above L,quad_small m E,id_small E,self_mem_nhdsWithin] with k Q V A K N
      rw[lt_div_iff₀ (sq_pos_of_ne_zero (show k≠0 from N))];by_contra! F
      have C:=(M k K).antitoneOn (abs_lt.mp Q.1) (abs_lt.mp A) F
      exact V.not_ge (C.trans Q.2.le)
    · intro m L;filter_upwards [H,bf_cross_below L,quad_small m E,id_small E,self_mem_nhdsWithin] with k Q V A K N
      rw[div_lt_iff₀ (sq_pos_of_ne_zero (show k≠0 from N))];by_contra! F
      have C:=(M k K).antitoneOn (abs_lt.mp A) (abs_lt.mp Q.1) F
      exact V.not_ge (Q.2.ge.trans C)
  refine ⟨e,E,r,R,T,?_⟩
  filter_upwards [H,id_small E] with k Q K
  let F:=B k (r k) K Q.1
  exact ⟨Q.1,Q.2,fun g G U=>(M k K).injOn (abs_lt.mp G) (abs_lt.mp Q.1) (U.trans Q.2.symm),
    fun μ _=>bf_strip_pole F.1 F.2.ne (by rw[Q.2])⟩

/-- At fixed critical coupling, a damped genuine pole moves below the
real axis with dimensionless coefficient D=7ζ(3)/π², any positive
logarithmic-source subtraction scale μ. No flat-space translation current is implied. -/
theorem saturated_critical_relaxation (μ:ℝ)(M:0<μ):
    ∃γ:ℝ→ℝ,γ 0=0 ∧ Tendsto (fun k=>γ k/k^2) (𝓝[≠]0) (𝓝 (-bfRelaxD)) ∧
      ∀ᶠ k:ℝ in 𝓝[≠]0,γ k<0 ∧ meromorphicOrderAt (bfMixed k (2*Real.log 2+Real.log μ) μ) (imaginaryMode (γ k))= -1:=by
  obtain ⟨_,_,γ,G,T,H⟩:=saturated_critical_crossover 0
  simp only[bfDrift,mul_zero,zero_div,zero_sub] at T
  refine ⟨γ,G,T,?_⟩;filter_upwards [H,T.eventually_lt_const (neg_neg_of_pos bfRelaxD_pos),self_mem_nhdsWithin] with k K S N
  rw[div_lt_iff₀ (sq_pos_of_ne_zero (show k≠0 from N)),zero_mul] at S
  exact ⟨S,by simpa only[bfCrossTarget,zero_mul,sub_zero,bfEuclid_origin] using K.2.2.2 μ M⟩
#print axioms saturated_critical_crossover
#print axioms saturated_critical_relaxation
end
end AdS4CFT3.Scalar.Thermal
