import AdS4CFT3.DiskQESAngularNonnegativeLeadingMode
import AdS4CFT3.DiskQESAngularPositiveMixedEndpoint

/-!
# True source endpoints when a radial leading mode mixes with angular modes

The actual mode-zero branch has the same UV jets as every
other physical leading branch. These give finite current
and vanishing source jet at the UV. A cubic source containing
a radial factor vanishes identically in the regular-center
exterior, because the shape gradient of that factor is zero.
No fake nonzero-frequency Green response for the radial
input and no compactification of the other mixed channels.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

theorem nonnegative_leading_second_continuous {n : ℕ} {j u : ℝ→ℝ}
    (S : NonnegativeLeadingMode n j u) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (deriv (deriv u)) t := by
  have G:=jacobi_radial_weight_d T
  have A:=S.physical.equation.equation t T
  have B:ContinuousAt (deriv u) t:=(S.physical.equation.jets t T).2.continuousAt
  have C:ContinuousAt u t:=(S.physical.equation.jets t T).1.continuousAt
  have P:ContinuousAt (fun x:ℝ=>-2/x^3) t:=by fun_prop (disch:=exact pow_ne_zero _ T.1.ne')
  have W:ContinuousAt angularWeight t:=by unfold angularWeight ang;fun_prop (disch:=first | exact pow_ne_zero _ T.1.ne' | exact (gap T.1.le T.2).ne' | exact mul_ne_zero (pow_ne_zero _ T.1.ne') (gap T.1.le T.2).ne')
  have V:=(((W.const_mul ((n:ℝ)^2)).mul C).add S.source.continuous.continuousAt).sub (P.mul B)
  have R:0<radialWeight t:=div_pos (ang_pos T) (sq_pos_of_pos T.1)
  apply (V.div G.continuousAt R.ne').congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  have H:=((jacobi_radial_weight_d X).fun_mul (S.physical.equation.jets x X).2.hasDerivAt).unique
    (S.physical.equation.equation x X)
  have Z:radialWeight x≠0:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).ne'
  change deriv (deriv u) x=(((n:ℝ)^2*angularWeight x)*u x+j x-(-2/x^3)*deriv u x)/radialWeight x
  apply (eq_div_iff Z).mpr
  change -2/x^3*deriv u x+radialWeight x*deriv (deriv u) x=(n:ℝ)^2*angularWeight x*u x+j x at H
  linear_combination H

theorem nonnegative_leading_rim_zero {n : ℕ} {j u : ℝ→ℝ} (S : NonnegativeLeadingMode n j u):
    Tendsto u (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (deriv u) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (deriv (deriv u)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨c,U,V,D⟩:=S.rimJets
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=U.mul (X.pow 3);norm_num at A
  have B:=V.mul (X.pow 2);norm_num at B
  have C:=D.mul X;norm_num at C
  refine ⟨A.congr' ?_,B.congr' ?_,C.congr' ?_⟩
  all_goals
    filter_upwards [self_mem_nhdsWithin] with t (T:0<t)
    field_simp [T.ne']

theorem nonnegative_leading_current_rim {n : ℕ} {j u : ℝ→ℝ} (S : NonnegativeLeadingMode n j u):
    (∃c:ℝ,Tendsto (fun t=>radialWeight t*deriv u t) (𝓝[>] (0:ℝ)) (𝓝 c)) ∧
    Tendsto (fun t=>angularWeight t*u t) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (fun t=>(n:ℝ)^2*angularWeight t*u t+j t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨c,U,V,D⟩:=S.rimJets
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have A:=rim_ang_limit.mul V;rw [one_mul] at A
  have B:=(U.mul X).div rim_ang_limit one_ne_zero;rw [mul_zero,zero_div] at B
  have C:Tendsto (fun t=>angularWeight t*u t) (𝓝[>] (0:ℝ)) (𝓝 0):=by
    apply B.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    change (u t/t^3*t)/ang t=angularWeight t*u t
    unfold angularWeight ang;field_simp [T.1.ne',(gap T.1.le T.2).ne'] <;>ring
  have J0:j 0=0:=by
    by_contra H;exact (lt_irrefl (0:ℝ)) (S.source.support (subset_tsupport j H)).1
  have L:=S.source.continuous.continuousAt.continuousWithinAt.tendsto (x:=(0:ℝ)) (s:=Ioi (0:ℝ))
  rw [J0] at L
  refine ⟨⟨c,A.congr' ?_⟩,C,?_⟩
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
    unfold radialWeight ang;field_simp [T.1.ne'] <;>ring
  · have H:=(C.const_mul ((n:ℝ)^2)).add L;norm_num at H
    apply H.congr;intro t;ring

theorem physical_pair_deriv {n m : ℕ} {j l u v : ℝ→ℝ} (J : NonnegativeLeadingMode n j u)
    (L : NonnegativeLeadingMode m l v) (σ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    HasDerivAt (positivePair n m σ u v) (positivePairJet n m σ u v t) t := by
  have G:HasDerivAt ang (-2*t) t:=by unfold ang;convert (((hasDerivAt_id' t).fun_pow 2).const_sub 1) using 1 <;>ring
  have U:=(J.physical.equation.jets t T).1.hasDerivAt
  have V:=(L.physical.equation.jets t T).1.hasDerivAt
  have A:=(J.physical.equation.jets t T).2.hasDerivAt
  have B:=(L.physical.equation.jets t T).2.hasDerivAt
  have P:=((G.fun_mul A).fun_mul B)
  have Q:=(((U.const_mul (σ*(n:ℝ)*m)).fun_mul V).fun_div G (ang_pos T).ne')
  unfold positivePair positivePairJet
  apply (P.fun_add Q).congr_deriv
  field_simp [(ang_pos T).ne'] <;>ring

theorem nonnegative_signed_source_jet {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : NonnegativeLeadingMode n j u) (L : NonnegativeLeadingMode m l v) (H : NonnegativeLeadingMode k h z)
    (σ β : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    positiveSignedSource n m σ β u v z t=
      (-((k:ℝ)^2*angularWeight t*z t+h t)*positivePair n m σ u v t-
        radialWeight t*deriv z t*positivePairJet n m σ u v t)/8+
      β*angularWeight t*z t*positivePair n m σ u v t/8 := by
  have A:=physical_pair_deriv J L σ T
  have P:=H.physical.equation.equation t T
  have D:=((P.neg.fun_mul A).div_const 8)
  simp only [Pi.neg_apply] at D
  unfold positiveSignedSource
  rw [D.deriv];ring

theorem nonnegative_pair_rim {n m : ℕ} {j l u v : ℝ→ℝ} (J : NonnegativeLeadingMode n j u)
    (L : NonnegativeLeadingMode m l v) (σ : ℝ):
    Tendsto (positivePair n m σ u v) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (positivePairJet n m σ u v) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨U,A,D⟩:=nonnegative_leading_rim_zero J
  obtain ⟨V,B,E⟩:=nonnegative_leading_rim_zero L
  have X:Tendsto (fun t:ℝ=>t) (𝓝[>] (0:ℝ)) (𝓝 0):=tendsto_id.mono_left nhdsWithin_le_nhds
  have R:=(rim_ang_limit.mul A).mul B
  have Q:=((U.const_mul (σ*(n:ℝ)*m)).mul V).div rim_ang_limit one_ne_zero
  have H:=R.add Q;norm_num at H
  have F:=(((X.const_mul (-2)).mul A).mul B).add (rim_ang_limit.mul ((D.mul B).add (A.mul E)))
  have C:=((((A.mul V).add (U.mul B)).mul rim_ang_limit).add (((X.const_mul 2).mul U).mul V)).const_mul (σ*(n:ℝ)*m)
  have G:=F.add (C.div (rim_ang_limit.pow 2) (by norm_num));norm_num at G
  refine ⟨H.congr ?_,G.congr ?_⟩
  · intro t;unfold positivePair;rfl
  · intro t;unfold positivePairJet;ring

theorem nonnegative_signed_source_rim_zero {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : NonnegativeLeadingMode n j u) (L : NonnegativeLeadingMode m l v) (H : NonnegativeLeadingMode k h z)
    (σ β : ℝ):Tendsto (positiveSignedSource n m σ β u v z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨⟨c,P⟩,Q,Pd⟩:=nonnegative_leading_current_rim H
  obtain ⟨A,B⟩:=nonnegative_pair_rim J L σ
  have R:=((Pd.neg.mul A).sub (P.mul B)).div_const 8
  have S:=((Q.const_mul β).mul A).div_const 8
  have G:=R.add S;norm_num at G
  apply G.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  rw [nonnegative_signed_source_jet J L H σ β T];ring

#print axioms nonnegative_signed_source_jet
#print axioms nonnegative_signed_source_rim_zero
end AdS4CFT3.DiskQES.Angular
