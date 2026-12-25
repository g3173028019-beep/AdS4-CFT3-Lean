import AdS4CFT3.HorizonRNGreen
/-! # Actual charged incoming solution for arbitrarily weak residual potential
The small parameter is the residual after exact zero-mode division, not the
charge density or the full gravitational/electromagnetic potential. -/
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology Interval NNReal
namespace AdS4CFT3.Planar.Hor.RN.Kernel
def F{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W Y:X):X:=⟨fun u=>1+V a s D (W*Y) u,
 continuous_const.add ((VC ha hs D _).comp continuous_subtype_val)⟩
def small(a:ℝ)(D W:X):Prop:=cost a D*‖W‖≤1/2
lemma boundF{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W Y:X):‖F ha hs D W Y-1‖≤cost a D*‖W‖*‖Y‖:=by
 apply (ContinuousMap.norm_le _ (by have c:=cost_non ha D;positivity)).mpr;intro u
 change ‖1+V a s D (W*Y) u-1‖≤_
 rw[add_sub_cancel_left];exact (VB ha hs D (W*Y) u.property).trans (by rw[mul_assoc];exact mul_le_mul_of_nonneg_left (norm_mul_le ..) (cost_non ha D))
lemma contracting{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(hn:small a D W):ContractingWith (1/2:ℝ≥0) (F ha hs D W):=by
 refine ⟨by norm_num,?_⟩;apply LipschitzWith.of_dist_le_mul;intro Y Z;rw[dist_eq_norm,dist_eq_norm]
 have con:F ha hs D W Y-F ha hs D W Z=F ha hs D W (Y-Z)-1:=by
   ext u;change (1+V a s D (W*Y) u)-(1+V a s D (W*Z) u)=1+V a s D (W*(Y-Z)) u-1
   rw[mul_sub,Vsub ha hs];ring
 rw[con];exact (boundF ha hs D W (Y-Z)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
open Classical in
def H(a:ℝ)(s:ℂ)(D W:X):X:=if p:a<3 ∧ 0≤s.re ∧ small a D W then
 (contracting p.1 p.2.1 D W p.2.2).fixedPoint (F p.1 p.2.1 D W) else 1
lemma fixed{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(hn:small a D W):
 F ha hs D W (H a s D W)=H a s D W:=by
 unfold H;rw[dif_pos ⟨ha,hs,hn⟩];exact (contracting ha hs D W hn).fixedPoint_isFixedPt
lemma normalized_bound{a:ℝ}(ha:a<3)(s:ℂ)(D W:X):‖H a s D W‖≤2:=by
 by_cases p:a<3 ∧ 0≤s.re ∧ small a D W
 · have e:=boundF ha p.2.1 D W (H a s D W);rw[fixed ha p.2.1 D W p.2.2] at e
   have b:=mul_le_mul_of_nonneg_right p.2.2 (norm_nonneg (H a s D W))
   have q:=norm_sub_norm_le (H a s D W) (1:X)
   rw[norm_one] at q;change cost a D*‖W‖*‖H a s D W‖≤(1/2:ℝ)*‖H a s D W‖ at b;linarith
 · simp [H,p]
theorem deviation{a:ℝ}(ha:a<3)(s:ℂ)(D W:X):‖H a s D W-1‖≤2*(cost a D)*‖W‖:=by
 by_cases p:a<3 ∧ 0≤s.re ∧ small a D W
 · rw[←fixed ha p.2.1 D W p.2.2];apply (boundF ha p.2.1 D W _).trans
   calc _≤cost a D*‖W‖*2:=mul_le_mul_of_nonneg_left (normalized_bound ha s D W) (mul_nonneg (cost_non ha _) (norm_nonneg _))
        _=_:=by ring
 · simp [H,p];exact mul_nonneg (mul_nonneg (by norm_num) (cost_non ha D)) (norm_nonneg W)
def y(a:ℝ)(s:ℂ)(D W:X)(u:ℝ):=1+V a s D (W*H a s D W) u
@[simp] lemma y1(a:ℝ)(s:ℂ)(D W:X):y a s D W 1=1:=by simp [y,V]
lemma yC{a:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X):Continuous (y a s D W):=continuous_const.add (VC ha hs D _)
lemma field{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(hn:small a D W)(h:u∈Icc (0:ℝ) 1):
 DC.lift (H a s D W) u=y a s D W u:=by
 let v:DC.Dom:=⟨u,h⟩
 have e:=congrArg (fun Y:X=>Y v) (fixed ha hs D W hn).symm
 have q:DC.clip u=v:=Subtype.ext (DC.clip_val h)
 unfold DC.lift;rw[q];exact e
lemma yD{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(h:u∈Ico (0:ℝ) 1):HasDerivAt (y a s D W) (-(q a s D (W*H a s D W) u)) u:=by
 apply ((hasDerivAt_const u (1:ℂ)).fun_add (VD ha hs D _ h)).congr_deriv;ring
theorem slope_bound{a u:ℝ}(ha:a<3){s:ℂ}(hs:0≤s.re)(D W:X)(h:u∈Ico (0:ℝ) 1):
 ‖deriv (y a s D W) u‖≤2*cost a D*‖W‖:=by
 rw[(yD ha hs D W h).deriv,norm_neg];apply (qB ha hs D _ u).trans
 calc _≤cost a D*(‖W‖*2):=mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans (mul_le_mul_of_nonneg_left (normalized_bound ha s D W) (norm_nonneg _))) (cost_non ha D)
      _=_:=by ring
end AdS4CFT3.Planar.Hor.RN.Kernel
