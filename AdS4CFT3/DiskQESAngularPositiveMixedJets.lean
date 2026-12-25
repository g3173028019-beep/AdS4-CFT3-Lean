import AdS4CFT3.DiskQESAngularPositiveMixedAxis

/-!
# Generic actual mixed interior and UV jets of positive incoming modes

Both ordinary and exceptional incoming leading modes satisfy the
same physical Jacobi current equation and true UV jets. This gives
a common actual second-derivative formula and continuity without
differentiating the input entropy force. A signed pair contraction
has a true differentiated jet; all these pair terms vanish at
the UV rim. The corresponding signed cubic source is controlled
by the actual radial current derivative and angular current.
This single interface handles both ordinary and dipole incoming
modes in all four signed output bands.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

theorem positive_leading_second_formula {n : ℕ} {j u : ℝ→ℝ}
    (S : PositiveLeadingMode n j u) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    deriv (deriv u) t/t=
      ((n:ℝ)^2*(u t/t^3)*t^2/(1-t^2)+t*j t+2*(deriv u t/t^2))/(1-t^2) := by
  have H:=((jacobi_radial_weight_d T).fun_mul (S.physical.equation.jets t T).2.hasDerivAt).unique
    (S.physical.equation.equation t T)
  unfold p angularWeight ang at H
  field_simp [T.1.ne',(gap T.1.le T.2).ne'] at H ⊢
  linear_combination H

theorem positive_leading_second_continuous {n : ℕ} {j u : ℝ→ℝ}
    (S : PositiveLeadingMode n j u) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (deriv (deriv u)) t := by
  let f:=fun x:ℝ=>x*(((n:ℝ)^2*(u x/x^3)*x^2/(1-x^2)+x*j x+2*(deriv u x/x^2))/(1-x^2))
  have A:ContinuousAt u t:=(S.physical.equation.jets t T).1.continuousAt
  have B:ContinuousAt (deriv u) t:=(S.physical.equation.jets t T).2.continuousAt
  have C:=S.source.continuous.continuousAt (x:=t)
  have D:ContinuousAt f t:=by unfold f;fun_prop (disch:=first | exact T.1.ne' | exact pow_ne_zero _ T.1.ne' | exact (gap T.1.le T.2).ne')
  apply D.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  unfold f
  exact ((div_eq_iff X.1.ne').mp (positive_leading_second_formula S X)).trans (mul_comm _ _)

theorem positive_leading_rim_zero {n : ℕ} {j u : ℝ→ℝ} (S : PositiveLeadingMode n j u):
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

theorem positive_leading_current_rim {n : ℕ} {j u : ℝ→ℝ} (S : PositiveLeadingMode n j u):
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

def positivePair (n m σ : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  ang t*deriv u t*deriv v t+σ*n*m*u t*v t/ang t

def positivePairJet (n m σ : ℝ) (u v : ℝ→ℝ) (t : ℝ) :=
  -2*t*deriv u t*deriv v t+
    ang t*(deriv (deriv u) t*deriv v t+deriv u t*deriv (deriv v) t)+
    σ*n*m*((deriv u t*v t+u t*deriv v t)*ang t+2*t*u t*v t)/(ang t)^2

theorem positive_pair_deriv {n m : ℕ} {j l u v : ℝ→ℝ} (J : PositiveLeadingMode n j u)
    (L : PositiveLeadingMode m l v) (σ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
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

theorem positive_pair_continuity {n m : ℕ} {j l u v : ℝ→ℝ} (J : PositiveLeadingMode n j u)
    (L : PositiveLeadingMode m l v) (σ : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    ContinuousAt (positivePair n m σ u v) t ∧ ContinuousAt (positivePairJet n m σ u v) t := by
  have U:=(J.physical.equation.jets t T).1.continuousAt
  have A:=(J.physical.equation.jets t T).2.continuousAt
  have V:=(L.physical.equation.jets t T).1.continuousAt
  have B:=(L.physical.equation.jets t T).2.continuousAt
  have D:=positive_leading_second_continuous J T
  have E:=positive_leading_second_continuous L T
  have G:ContinuousAt ang t:=by unfold ang;fun_prop
  have X:ContinuousAt (fun t:ℝ=>t) t:=continuousAt_id
  have R:=(((X.const_mul (-2)).mul A).mul B).add (G.mul ((D.mul B).add (A.mul E)))
  have Q:=((((A.mul V).add (U.mul B)).mul G).add (((X.const_mul 2).mul U).mul V)).const_mul (σ*(n:ℝ)*m)
  refine ⟨(positive_pair_deriv J L σ T).continuousAt,?_⟩
  exact R.add (Q.div (G.pow 2) (pow_ne_zero _ (ang_pos T).ne'))

theorem positive_pair_rim {n m : ℕ} {j l u v : ℝ→ℝ} (J : PositiveLeadingMode n j u)
    (L : PositiveLeadingMode m l v) (σ : ℝ):
    Tendsto (positivePair n m σ u v) (𝓝[>] (0:ℝ)) (𝓝 0) ∧
    Tendsto (positivePairJet n m σ u v) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨U,A,D⟩:=positive_leading_rim_zero J
  obtain ⟨V,B,E⟩:=positive_leading_rim_zero L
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

def positiveSignedSource (n m σ β : ℝ) (u v z : ℝ→ℝ) (t : ℝ) :=
  deriv (fun x=> -(radialWeight x*deriv z x)*positivePair n m σ u v x/8) t+
    β*angularWeight t*z t*positivePair n m σ u v t/8

theorem positive_signed_source_jet {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z)
    (σ β : ℝ) {t : ℝ} (T : t∈Ioo (0:ℝ) 1):
    positiveSignedSource n m σ β u v z t=
      (-((k:ℝ)^2*angularWeight t*z t+h t)*positivePair n m σ u v t-
        radialWeight t*deriv z t*positivePairJet n m σ u v t)/8+
      β*angularWeight t*z t*positivePair n m σ u v t/8 := by
  have A:=positive_pair_deriv J L σ T
  have P:=H.physical.equation.equation t T
  have D:=((P.neg.fun_mul A).div_const 8)
  simp only [Pi.neg_apply] at D
  unfold positiveSignedSource
  rw [D.deriv];ring

theorem positive_signed_source_continuous {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z)
    (σ β : ℝ):ContinuousOn (positiveSignedSource n m σ β u v z) (Ioo 0 1) := by
  intro t T
  have P:ContinuousAt (fun x=>radialWeight x*deriv z x) t:=(H.physical.equation.equation t T).continuousAt
  have Z:ContinuousAt z t:=(H.physical.equation.jets t T).1.continuousAt
  have W:ContinuousAt angularWeight t:=by
    unfold angularWeight
    have V:ContinuousAt ang t:=by unfold ang;fun_prop
    have X:ContinuousAt (fun x:ℝ=>x^2) t:=continuousAt_id.pow 2
    exact continuousAt_const.div (X.mul V) (mul_ne_zero (pow_ne_zero 2 T.1.ne') (ang_pos T).ne')
  have Q:=((W.const_mul ((k:ℝ)^2)).mul Z).add H.source.continuous.continuousAt
  obtain ⟨A,B⟩:=positive_pair_continuity J L σ T
  have R:=(((Q.neg.mul A).sub (P.mul B)).div_const 8)
  have S:=(((W.const_mul β).mul Z).mul A).div_const 8
  apply ((R.add S).congr_of_eventuallyEq ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds T.1 T.2] with x X
  rw [positive_signed_source_jet J L H σ β X]
  simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] <;> ring

theorem positive_signed_source_rim_zero {n m k : ℕ} {j l h u v z : ℝ→ℝ}
    (J : PositiveLeadingMode n j u) (L : PositiveLeadingMode m l v) (H : PositiveLeadingMode k h z)
    (σ β : ℝ):Tendsto (positiveSignedSource n m σ β u v z) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨⟨c,P⟩,Q,Pd⟩:=positive_leading_current_rim H
  obtain ⟨A,B⟩:=positive_pair_rim J L σ
  have R:=((Pd.neg.mul A).sub (P.mul B)).div_const 8
  have S:=((Q.const_mul β).mul A).div_const 8
  have G:=R.add S;norm_num at G
  apply G.congr'
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with t T
  rw [positive_signed_source_jet J L H σ β T];ring

#print axioms positive_signed_source_continuous
#print axioms positive_signed_source_rim_zero
end AdS4CFT3.DiskQES.Angular
