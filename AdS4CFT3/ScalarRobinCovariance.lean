import AdS4CFT3.ScalarRobinWightman
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Lorentz invariance of the generalized free boundary spectral measure.
A linear map need only preserve the Minkowski square and the orientation
of the single rest vector. Preservation of the whole future cone and of
Lebesgue volume are conclusions, not additional symmetry premises. -/
namespace AdS4CFT3.Scalar.RobinSpectral
open Real MeasureTheory Set Filter
open scoped Topology InnerProductSpace SchwartzMap
noncomputable section

def eta : LinearMap.BilinForm ℝ Momentum := LinearMap.mk₂ ℝ (fun x y:Momentum=>x.1*y.1-⟪x.2,y.2⟫_ℝ)
  (fun x y z=>by simp[add_mul,inner_add_left];ring)
  (fun r x y=>by simp[real_inner_smul_left];ring)
  (fun x y z=>by simp[mul_add,inner_add_right];ring)
  (fun r x y=>by simp[real_inner_smul_right];ring)

private theorem eta_symm (x y:Momentum):eta x y=eta y x := by
  change x.1*y.1-⟪x.2,y.2⟫_ℝ=_;rw[real_inner_comm,mul_comm];rfl

private theorem eta_nondegenerate:eta.Nondegenerate := by
  have hL:eta.SeparatingLeft:=by
    intro x hx;have h:=hx (x.1,-x.2)
    change x.1*x.1-⟪x.2,-x.2⟫_ℝ=0 at h;rw[inner_neg_right,real_inner_self_eq_norm_sq] at h
    exact Prod.ext (by change x.1=0;nlinarith[sq_nonneg ‖x.2‖])
      (by change x.2=0;apply norm_eq_zero.mp;nlinarith[sq_nonneg x.1])
  exact ⟨hL,fun x h=>hL x (fun y=>(eta_symm x y).trans (h y))⟩

private theorem eta_polar (x y:Momentum):massSquared (x+y)=massSquared x+2*eta x y+massSquared y := by
  unfold massSquared;rw[Prod.snd_add,norm_add_sq_real,Prod.fst_add];change _=_+2*(x.1*y.1-⟪x.2,y.2⟫_ℝ)+_;ring

theorem lorentz_preserves_eta (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k)(x y:Momentum):
    eta (L x) (L y) = eta x y := by
  have H:=hL (x+y);rw[map_add,eta_polar,eta_polar,hL,hL] at H;linarith

theorem lorentz_determinant (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k):
    |LinearMap.det (L:Momentum→ₗ[ℝ]Momentum)|=1 := by
  classical
  let b:=Module.finBasis ℝ Momentum;let A:Momentum→ₗ[ℝ]Momentum:=L
  have HC:eta.comp A A=eta:=by apply LinearMap.ext;intro x;apply LinearMap.ext;intro y;exact lorentz_preserves_eta L hL x y
  have H:=LinearMap.BilinForm.toMatrix_comp b b eta A A
  rw[HC] at H
  have Hdet:=congrArg Matrix.det H
  simp only[Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix] at Hdet
  let M:=LinearMap.BilinForm.toMatrix b eta
  have hM:M.det≠0:=(LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp eta_nondegenerate
  have Hsq:(1-A.det^2)*M.det=0:=by linear_combination Hdet
  have Hd:1-A.det^2=0:=(mul_eq_zero.mp Hsq).resolve_right hM
  have HH:|A.det|^2=1^2:=by rw[sq_abs];linarith
  exact (sq_eq_sq₀ (abs_nonneg A.det) (by norm_num)).mp HH

def rest : Momentum:=(1,0)

theorem future_iff (k:Momentum): k∈futureCone ↔ 0<k.1 ∧ 0<massSquared k := by
  constructor
  · intro h;exact ⟨(norm_nonneg k.2).trans_lt (show ‖k.2‖<k.1 from h),positive_mass h⟩
  · rintro ⟨h1,h2⟩;exact (sq_lt_sq₀ (norm_nonneg _) h1.le).mp (sub_pos.mp h2)

private theorem timelike_dichotomy {k:Momentum}(h:0<massSquared k):k∈futureCone ∨ -k∈futureCone := by
  have h0:k.1≠0:=by intro he;unfold massSquared at h;rw[he] at h;nlinarith[sq_nonneg ‖k.2‖]
  by_cases hp:0<k.1
  · exact Or.inl ((future_iff k).2 ⟨hp,h⟩)
  · apply Or.inr;apply (future_iff _).2
    exact ⟨neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hp) h0),by simpa only[massSquared,Prod.fst_neg,Prod.snd_neg,neg_sq,norm_neg] using h⟩

private theorem eta_positive {x y:Momentum}(hx:x∈futureCone)(hy:y∈futureCone):0<eta x y := by
  have hX:0<x.1:=(future_iff x).1 hx |>.1;have hY:0<y.1:=(future_iff y).1 hy |>.1
  change 0<x.1*y.1-⟪x.2,y.2⟫_ℝ
  apply sub_pos.mpr;apply (real_inner_le_norm _ _).trans_lt
  exact (mul_le_mul_of_nonneg_right (show ‖x.2‖≤x.1 from hx.le) (norm_nonneg _)).trans_lt (mul_lt_mul_of_pos_left hy hX)

theorem lorentz_future_iff (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k)(hT:0<(L rest).1)(k:Momentum):
    L k∈futureCone ↔ k∈futureCone := by
  have hr:L rest∈futureCone:=(future_iff _).2 ⟨hT,by rw[hL];norm_num[rest,massSquared]⟩
  have forward (x:Momentum)(hx:x∈futureCone):L x∈futureCone:=by
    have hQ:0<massSquared (L x):=by rw[hL];exact positive_mass hx
    rcases timelike_dichotomy hQ with h|h
    · exact h
    · have hn:=eta_positive hr h
      rw[map_neg,lorentz_preserves_eta L hL] at hn
      change 0< -(1*x.1-⟪(0:EuclideanSpace ℝ (Fin 2)),x.2⟫_ℝ) at hn
      simp only[one_mul,inner_zero_left,sub_zero,Left.neg_pos_iff] at hn
      exact False.elim (hn.not_gt ((future_iff x).1 hx).1)
  refine ⟨fun hk=>?_,forward k⟩
  have hQ:0<massSquared k:=hL k ▸ positive_mass hk
  rcases timelike_dichotomy hQ with H|H
  · exact H
  · have h:=forward (-k) H;rw[map_neg] at h
    have h1:0<(L k).1:=((future_iff _).1 hk).1
    have h2:0< -(L k).1:=((future_iff _).1 h).1
    exact False.elim (by linarith)

theorem lorentz_invariant_density (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k)(hT:0<(L rest).1)(s f c:ℝ)(k:Momentum):
    wightmanDensity s f c (L k)=wightmanDensity s f c k := by
  by_cases hk:k∈futureCone
  · simp[wightmanDensity,hk,(lorentz_future_iff L hL hT k).mpr hk,hL k]
  · simp[wightmanDensity,hk,mt (lorentz_future_iff L hL hT k).mp hk]

theorem lorentz_volume (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k):MeasurePreserving L volume volume := by
  let A:Momentum→ₗ[ℝ]Momentum:=L
  have hd:|A.det|=1:=lorentz_determinant L hL
  have hn:A.det≠0:=by intro e;rw[e,abs_zero] at hd;norm_num at hd
  letI : (volume (α:=Momentum)).IsAddHaarMeasure := by
    change ((volume (α:=ℝ)).prod (volume (α:=EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure;infer_instance
  refine ⟨L.continuous.measurable,?_⟩
  change Measure.map A volume=volume
  rw[Measure.map_linearMap_addHaar_eq_smul_addHaar volume hn,abs_inv,hd];simp

/-- Invariance of the three-dimensional positive-energy two-point at the
distributional level, against every Schwartz function (indeed any test for
which this change of variables is defined by the Bochner convention). -/
theorem lorentz_invariant_wightman {s f c:ℝ}(hs:0<s)(ht:s<1)(hf:0<f)(hc:0<c)
    (L:Momentum≃L[ℝ]Momentum)(hL:∀k,massSquared (L k)=massSquared k)(hT:0<(L rest).1)(φ:𝓢(Momentum,ℂ)):
    (∫k:Momentum,φ (L k)*(wightmanDensity s f c k:ℂ))=wightman hs ht hf hc φ := by
  rw[wightman_apply];have H:=(lorentz_volume L hL).integral_comp L.toHomeomorph.measurableEmbedding
    (fun k:Momentum=>φ k*(wightmanDensity s f c k:ℂ))
  simpa only[lorentz_invariant_density L hL hT] using H

#print axioms lorentz_invariant_wightman
end
end AdS4CFT3.Scalar.RobinSpectral
