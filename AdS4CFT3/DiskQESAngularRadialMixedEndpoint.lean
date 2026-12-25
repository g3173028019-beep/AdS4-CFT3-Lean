import AdS4CFT3.DiskQESAngularNonnegativeSourceJets
import AdS4CFT3.DiskQESAngularPositiveBandEndpoints

/-!
# Closed physical output kernels for triples containing a radial mode

A regular compact-interior radial leading mode has literally
zero spatial gradient near the axis. Every full mixed cubic
source containing that factor therefore vanishes on a genuine
axis interval. The source remains the actual generated
noncompact one near the rim, where the actual derivative jets
control it. This proves the appropriate output Green endpoint
contract for all signed output frequencies, including zero.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

theorem nonnegative_signed_source_continuous {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : NonnegativeLeadingMode n j u) (L : NonnegativeLeadingMode m l v) (H : NonnegativeLeadingMode k h z)
    (σ β : ℝ):ContinuousOn (positiveSignedSource n m σ β u v z) (Ioo 0 1) := by
  intro t T
  have P:ContinuousAt (fun x=>radialWeight x*deriv z x) t:=(H.physical.equation.equation t T).continuousAt
  have Z:ContinuousAt z t:=(H.physical.equation.jets t T).1.continuousAt
  have W:ContinuousAt angularWeight t:=by unfold angularWeight ang;fun_prop (disch:=first | exact pow_ne_zero _ T.1.ne' | exact (gap T.1.le T.2).ne' | exact mul_ne_zero (pow_ne_zero _ T.1.ne') (gap T.1.le T.2).ne')
  have Q:=((W.const_mul ((k:ℝ)^2)).mul Z).add H.source.continuous.continuousAt
  have U:=(J.physical.equation.jets t T).1.continuousAt
  have V:=(L.physical.equation.jets t T).1.continuousAt
  have A:=(J.physical.equation.jets t T).2.continuousAt
  have B:=(L.physical.equation.jets t T).2.continuousAt
  have D:=nonnegative_leading_second_continuous J T
  have E:=nonnegative_leading_second_continuous L T
  have G:ContinuousAt ang t:=by unfold ang;fun_prop
  have X:ContinuousAt (fun t:ℝ=>t) t:=continuousAt_id
  have R:=(((X.const_mul (-2)).mul A).mul B).add (G.mul ((D.mul B).add (A.mul E)))
  have F:=((((A.mul V).add (U.mul B)).mul G).add (((X.const_mul 2).mul U).mul V)).const_mul (σ*(n:ℝ)*m)
  have Y:ContinuousAt (positivePairJet n m σ u v) t:=R.add (F.div (G.pow 2) (pow_ne_zero _ (ang_pos T).ne'))
  have C:ContinuousAt (positivePair n m σ u v) t:=(physical_pair_deriv J L σ T).continuousAt
  have R0:=(((Q.neg.mul C).sub (P.mul Y)).div_const 8)
  have S:=(((W.const_mul β).mul Z).mul C).div_const 8
  apply ((R0.add S).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  rw [nonnegative_signed_source_jet J L H σ β X]
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply]

theorem mixed_pair_zero_left_axis {m : ℕ} {j u v : ℝ→ℝ} (J : NonnegativeLeadingMode 0 j u) (σ : ℝ):
    positivePair 0 m σ u v=ᶠ[𝓝[<] (1:ℝ)] (fun _=>0) := by
  filter_upwards [radial_factor_slope_eventual J] with t T
  unfold positivePair;rw [T];ring

theorem mixed_pair_zero_right_axis {n : ℕ} {l u v : ℝ→ℝ} (L : NonnegativeLeadingMode 0 l v) (σ : ℝ):
    positivePair n 0 σ u v=ᶠ[𝓝[<] (1:ℝ)] (fun _=>0) := by
  filter_upwards [radial_factor_slope_eventual L] with t T
  unfold positivePair;rw [T];ring

theorem mixed_source_zero_axis_of_pair {n m : ℝ} {u v z : ℝ→ℝ} {σ β : ℝ}
    (C : positivePair n m σ u v=ᶠ[𝓝[<] (1:ℝ)] (fun _=>0)):
    positiveSignedSource n m σ β u v z=ᶠ[𝓝[<] (1:ℝ)] (fun _=>0) := by
  obtain ⟨a,A,B⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp C
  filter_upwards [Ioo_mem_nhdsLT A] with t T
  have H: (fun x=> -(radialWeight x*deriv z x)*positivePair n m σ u v x/8)=ᶠ[𝓝 t] (fun _=>0):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    have E:=B X
    change positivePair n m σ u v x=0 at E
    rw [E,mul_zero,zero_div]
  have E:=B T
  change positivePair n m σ u v t=0 at E
  unfold positiveSignedSource;rw [H.deriv_eq,E,deriv_const,mul_zero,zero_div,add_zero]

theorem mixed_source_zero_axis_of_radial_outer {n m : ℕ} {u v z h : ℝ→ℝ} (H : NonnegativeLeadingMode 0 h z) (σ : ℝ):
    positiveSignedSource n m σ 0 u v z=ᶠ[𝓝[<] (1:ℝ)] (fun _=>0) := by
  obtain ⟨a,A,B⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp (radial_factor_slope_eventual H)
  filter_upwards [Ioo_mem_nhdsLT A] with t T
  have E:(fun x=> -(radialWeight x*deriv z x)*positivePair n m σ u v x/8)=ᶠ[𝓝 t] (fun _=>0):=by
    filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
    rw [B X];ring
  unfold positiveSignedSource;rw [E.deriv_eq,deriv_const];ring

theorem mixed_endpoint_of_axis_zero {q : ℝ} {f : ℝ→ℝ} (C : ContinuousOn f (Ioo 0 1))
    (U : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))
    (Z : f=ᶠ[𝓝[<] (1:ℝ)] (fun _=>0)): MixedOutputEndpoint q f := by
  have H:Tendsto f (𝓝[<] (1:ℝ)) (𝓝 0):=tendsto_const_nhds.congr' Z.symm
  constructor
  · intro Q
    obtain ⟨A,B⟩:=generated_weight_rim_zero Q U
    refine ⟨C,A,B,⟨0,tendsto_const_nhds.congr' ?_⟩,⟨0,tendsto_const_nhds.congr' ?_⟩⟩
    all_goals
      filter_upwards [Z] with t T
      change f t=0 at T
      rw [T,mul_zero]
  · intro Q
    have D:ContinuousAt Dipole.rimMode 0:=(Dipole.rim_deriv (show (0:ℝ)∈Ico 0 1 by norm_num)).continuousAt
    refine ⟨C,by simpa using D.continuousWithinAt.tendsto (s:=Ioi (0:ℝ)) |>.mul U,
      by simpa using Dipole.dipole_axis_mode_rim_one.mul U,⟨0,tendsto_const_nhds.congr' ?_⟩,⟨0,tendsto_const_nhds.congr' ?_⟩⟩
    all_goals
      filter_upwards [Z] with t T
      change f t=0 at T
      rw [T,mul_zero]
  · intro Q
    let F:=Function.update (Function.update f 0 0) 1 0
    let clamp:=fun t:ℝ=>max 0 (min 1 t)
    have A:ContinuousOn F (Icc 0 1):=finite_endpoint_continuous_extension C U H
    have B:Continuous clamp:=by unfold clamp;fun_prop
    have D:∀t,clamp t∈Icc (0:ℝ) 1:=fun t=>⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩
    refine ⟨F∘clamp,A.comp_continuous B D,?_⟩
    intro t T
    unfold clamp F
    simp only [Function.comp_apply,min_eq_right T.2.le,max_eq_right T.1.le,
      Function.update_of_ne T.2.ne,Function.update_of_ne T.1.ne']

theorem mixed_endpoint_of_radial_factor {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : NonnegativeLeadingMode n j u) (L : NonnegativeLeadingMode m l v) (H : NonnegativeLeadingMode k h z)
    (σ b q : ℝ) (R : n=0 ∨ m=0 ∨ k=0):
    MixedOutputEndpoint q (positiveSignedSource n m σ (b*k) u v z) := by
  apply mixed_endpoint_of_axis_zero (nonnegative_signed_source_continuous J L H _ _)
    (nonnegative_signed_source_rim_zero J L H _ _)
  rcases R with E|E|E
  · subst n;exact mixed_source_zero_axis_of_pair (mixed_pair_zero_left_axis J σ)
  · subst m;exact mixed_source_zero_axis_of_pair (mixed_pair_zero_right_axis L σ)
  · subst k;norm_num only [Nat.cast_zero,mul_zero]
    exact mixed_source_zero_axis_of_radial_outer H σ

#print axioms mixed_source_zero_axis_of_pair
#print axioms mixed_source_zero_axis_of_radial_outer
#print axioms mixed_endpoint_of_radial_factor
end AdS4CFT3.DiskQES.Angular
