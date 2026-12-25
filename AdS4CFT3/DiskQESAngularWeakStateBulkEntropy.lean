import AdS4CFT3.DiskQESAngularPeriodicWeakStateFeedback

/-!
# Actual bounded state Taylor entropy on the reconstructed weak height

For a supplied L² affine force, symmetric bounded Hessian
and bounded third height-to-force map, the physical Taylor
entropy is an actual continuous function of the true
reconstructed weak height, not a formal gradient score.
Its cubic coefficient on εh+ε²k+ε³l retains the full
Hessian feedback cross term and third state variation.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace AdS4CFT3.DiskQES.Angular

def boundedStateTaylorEntropy (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce) (x : DiskGradientL2) :=
  inner ℝ F x+inner ℝ (K x) x/2+inner ℝ (T x x) x/6

def weakFeedbackHeight (h k l : DiskGradientL2) (eps : ℝ) :=
  eps • h+eps^2 • k+eps^3 • l

theorem bounded_state_taylor_entropy_continuous (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce):
    Continuous (boundedStateTaylorEntropy F K T) := by
  unfold boundedStateTaylorEntropy
  have A:Continuous (fun x:DiskGradientL2=>inner ℝ F x):=continuous_const.inner continuous_id
  have B:Continuous (fun x:DiskGradientL2=>inner ℝ (K x) x):=K.continuous.inner continuous_id
  have C:Continuous (fun x:DiskGradientL2=>inner ℝ (T x x) x):=(T.continuous.clm_apply continuous_id).inner continuous_id
  exact (A.add (B.div_const 2)).add (C.div_const 6)

theorem weak_feedback_bulk_affine_exact (F h k l : DiskGradientL2) (eps : ℝ):
    inner ℝ F (weakFeedbackHeight h k l eps)=eps*inner ℝ F h+eps^2*inner ℝ F k+eps^3*inner ℝ F l := by
  unfold weakFeedbackHeight
  simp only [inner_add_right,real_inner_smul_right]

theorem weak_feedback_bulk_hessian_exact (K : DiskStateHessian)
    (S : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)) (h k l : DiskGradientL2) (eps : ℝ):
    inner ℝ (K (weakFeedbackHeight h k l eps)) (weakFeedbackHeight h k l eps)=
      eps^2*inner ℝ (K h) h+2*eps^3*inner ℝ (K h) k+
      eps^4*(inner ℝ (K k) k+2*inner ℝ (K h) l)+
      2*eps^5*inner ℝ (K k) l+eps^6*inner ℝ (K l) l := by
  unfold weakFeedbackHeight
  simp only [map_add,map_smul,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
  have A:inner ℝ (K k) h=inner ℝ (K h) k:=(S k h).trans (real_inner_comm (K h) k)
  have B:inner ℝ (K l) h=inner ℝ (K h) l:=(S l h).trans (real_inner_comm (K h) l)
  have C:inner ℝ (K l) k=inner ℝ (K k) l:=(S l k).trans (real_inner_comm (K k) l)
  rw [A,B,C];ring

theorem weak_feedback_bulk_third_limit (T : DiskStateThirdForce) (h k l : DiskGradientL2):
    Tendsto (fun eps:ℝ=>inner ℝ (T (weakFeedbackHeight h k l eps) (weakFeedbackHeight h k l eps))
      (weakFeedbackHeight h k l eps)/eps^3) (𝓝[≠] (0:ℝ)) (𝓝 (inner ℝ (T h h) h)) := by
  let u:=fun eps:ℝ=>h+eps • k+eps^2 • l
  have C:Continuous u:=by unfold u;fun_prop
  have F:Continuous (fun eps:ℝ=>inner ℝ (T (u eps) (u eps)) (u eps)):=
    ((T.continuous.comp C).clm_apply C).inner C
  have L:=F.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have Z:u 0=h:=by unfold u;simp
  rw [Z] at L
  apply L.congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have N:eps≠0:=by simpa using E
  have K:weakFeedbackHeight h k l eps=eps • u eps:=by
    unfold weakFeedbackHeight u
    simp only [smul_add,smul_smul]
    rw [show eps*eps=eps^2 by ring,show eps*eps^2=eps^3 by ring]
  rw [K,map_smul T]
  change inner ℝ (T (u eps) (u eps)) (u eps)=
    inner ℝ (eps • T (u eps) (eps • u eps)) (eps • u eps)/eps^3
  rw [map_smul,smul_smul,real_inner_smul_left,real_inner_smul_right]
  field_simp [N] <;>ring

theorem bounded_state_feedback_bulk_cubic_coefficient (F : DiskGradientL2) (K : DiskStateHessian) (T : DiskStateThirdForce)
    (S : ∀x y,inner ℝ (K x) y=inner ℝ x (K y)) (h k l : DiskGradientL2):
    Tendsto (fun eps:ℝ=>(boundedStateTaylorEntropy F K T (weakFeedbackHeight h k l eps)-
      eps*inner ℝ F h-eps^2*(inner ℝ F k+inner ℝ (K h) h/2))/eps^3)
      (𝓝[≠] (0:ℝ)) (𝓝 (inner ℝ F l+inner ℝ (K h) k+inner ℝ (T h h) h/6)) := by
  let G:=fun eps:ℝ=>inner ℝ F l+inner ℝ (K h) k+
    eps*(inner ℝ (K k) k/2+inner ℝ (K h) l)+eps^2*inner ℝ (K k) l+eps^3*inner ℝ (K l) l/2
  have C:Continuous G:=by unfold G;fun_prop
  have L:=C.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:={0}ᶜ)
  have Z:G 0=inner ℝ F l+inner ℝ (K h) k:=by unfold G;norm_num
  rw [Z] at L
  have U:=L.add ((weak_feedback_bulk_third_limit T h k l).div_const 6)
  apply U.congr'
  filter_upwards [self_mem_nhdsWithin] with eps E
  have N:eps≠0:=by simpa using E
  unfold boundedStateTaylorEntropy G
  rw [weak_feedback_bulk_affine_exact F h k l eps,weak_feedback_bulk_hessian_exact K S h k l eps]
  field_simp [N] <;>ring

#print axioms bounded_state_taylor_entropy_continuous
#print axioms bounded_state_feedback_bulk_cubic_coefficient
end AdS4CFT3.DiskQES.Angular
