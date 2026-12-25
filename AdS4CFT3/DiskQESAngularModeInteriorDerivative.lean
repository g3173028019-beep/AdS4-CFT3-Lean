import AdS4CFT3.DiskQESAngularModeInteriorWeights

/-!
# Interior radial derivative decay of actual high-frequency Green modes

On a compact subchart b≤t≤c<d<1, take a one-sided interval
of length δ/n where δ=d−c. The mean value theorem bounds
the true slope somewhere on that interval by the uniform
height O(n⁻²). The actual Jacobi current derivative
(pu')'=n²wu+j is uniformly bounded by the source norm
and the explicit subchart coefficients; transporting the
current back to t gives |u'(t)|=O(n⁻¹), with a frequency-
independent constant. This controls mixed radial/angular
derivatives for genuine smooth Fourier series.
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT

theorem actual_mode_current_deriv_bound {n : ℕ} (N : 0<n) {j u : ℝ→ℝ} (S : MixedModeResponse n j u)
    {b d A C : ℝ} (B : 0<b) (D : d<1) (A0 : 0≤A) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|u t|≤A/(n:ℝ)^2)
    (J : ∀t∈Icc (0:ℝ) 1,|j t|≤C) {x : ℝ} (X : x∈Icc b d):
    |deriv (fun y=>radialWeight y*deriv u y) x|≤A/(b^2*(1-d^2))+C := by
  have X0:x∈Ioo (0:ℝ) 1:=⟨B.trans_le X.1,X.2.trans_lt D⟩
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have ⟨_,_,_,W⟩:=interior_weight_bounds B D X
  have W0:0≤angularWeight x:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X0.1) (ang_pos X0))).le
  have E:=S.equation x X0
  rw [E.deriv]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ)),abs_of_nonneg W0]
  have A1: (n:ℝ)^2*angularWeight x*|u x|≤angularWeight x*A:=by
    have H:=mul_le_mul_of_nonneg_left (U x (Ioo_subset_Icc_self X0)) (mul_nonneg (sq_nonneg (n:ℝ)) W0)
    convert H using 1 <;>field_simp [N0.ne'] <;>ring
  have A2:angularWeight x*A≤A/(b^2*(1-d^2)):=
    (mul_le_mul_of_nonneg_right W A0).trans_eq (by ring)
  exact add_le_add (A1.trans A2) (J x (Ioo_subset_Icc_self X0))

theorem actual_mode_interior_derivative_decay {n : ℕ} (N : 0<n) {j u : ℝ→ℝ} (S : MixedModeResponse n j u)
    (Ucont : ContinuousOn u (Icc 0 1)) {b c d A C : ℝ} (B : 0<b) (BC : b≤c)
    (CD : c<d) (D : d<1) (A0 : 0≤A) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|u t|≤A/(n:ℝ)^2)
    (J : ∀t∈Icc (0:ℝ) 1,|j t|≤C) {t : ℝ} (T : t∈Icc b c):
    |deriv u t|≤((1/b^2)*(2*A/(d-c))+(A/(b^2*(1-d^2))+C)*(d-c))/((1-d^2)*(n:ℝ)) := by
  let δ:=d-c
  let e:=t+δ/(n:ℝ)
  let p:=fun x=>radialWeight x*deriv u x
  let Uc:=A/(b^2*(1-d^2))+C
  have Δ:0<δ:=sub_pos.mpr CD
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have N1:1≤(n:ℝ):=by exact_mod_cast N
  have Te:t<e:=by unfold e;exact lt_add_of_pos_right _ (div_pos Δ N0)
  have Te1:e≤d:=by
    have Q:δ/(n:ℝ)≤δ:=div_le_self Δ.le N1
    unfold e δ at *
    linarith only [T.2,Q]
  have te_subset:Icc t e⊆Icc b d:=fun x X=>⟨T.1.trans X.1,X.2.trans Te1⟩
  have chart:Icc b d⊆Ioo (0:ℝ) 1:=fun x X=>⟨B.trans_le X.1,X.2.trans_lt D⟩
  have te_chart:Icc t e⊆Ioo (0:ℝ) 1:=te_subset.trans chart
  have Zc:ContinuousOn u (Icc t e):=Ucont.mono (te_chart.trans Ioo_subset_Icc_self)
  have Zd:DifferentiableOn ℝ u (Ioo t e):=fun x X=>(S.jets x (te_chart (Ioo_subset_Icc_self X))).1.differentiableWithinAt
  obtain ⟨ξ,Y,Y1⟩:=exists_deriv_eq_slope u Te Zc Zd
  have ξ0:ξ∈Icc b d:=te_subset (Ioo_subset_Icc_self Y)
  have U1:|u e-u t|≤2*A/(n:ℝ)^2:=by
    have Ee:=U e (Ioo_subset_Icc_self (te_chart (right_mem_Icc.mpr Te.le)))
    have Et:=U t (Ioo_subset_Icc_self (te_chart (left_mem_Icc.mpr Te.le)))
    calc
      _≤|u e|+|u t|:=abs_sub _ _
      _≤A/(n:ℝ)^2+A/(n:ℝ)^2:=add_le_add Ee Et
      _=2*A/(n:ℝ)^2:=by ring
  have ξD:|deriv u ξ|≤(2*A/δ)/(n:ℝ):=by
    rw [Y1,abs_div,abs_of_pos (sub_pos.mpr Te)]
    have Q:=div_le_div_of_nonneg_right U1 (sub_pos.mpr Te).le
    have Z:e-t=δ/(n:ℝ):=by unfold e;ring
    rw [Z] at Q ⊢
    exact Q.trans_eq (by field_simp [N0.ne',Δ.ne'] <;>ring)
  have cp:ContinuousOn p (Icc t ξ):=by
    intro x X
    exact (S.equation x (te_chart ⟨X.1,X.2.trans Y.2.le⟩)).continuousAt.continuousWithinAt
  have dp:DifferentiableOn ℝ p (Ioo t ξ):=fun x X=>
    (S.equation x (te_chart ⟨X.1.le,X.2.le.trans Y.2.le⟩)).differentiableAt.differentiableWithinAt
  obtain ⟨η,W,W1⟩:=exists_deriv_eq_slope p Y.1 cp dp
  have η0:η∈Icc b d:=te_subset ⟨W.1.le,W.2.le.trans Y.2.le⟩
  have Cη:|deriv p η|≤Uc:=actual_mode_current_deriv_bound N S B D A0 C0 U J η0
  have Uc0:0≤Uc:=by
    unfold Uc
    exact add_nonneg (div_nonneg A0 (mul_nonneg (sq_nonneg b) (Renyi.Disk.gap (show 0≤d from B.le.trans (BC.trans CD.le)) D).le)) C0
  have PC:|p ξ-p t|≤Uc*(δ/(n:ℝ)):=by
    rw [W1,abs_div,abs_of_pos (sub_pos.mpr Y.1)] at Cη
    have K:|p ξ-p t|≤Uc*(ξ-t):=(div_le_iff₀ (sub_pos.mpr Y.1)).mp Cη
    apply K.trans (mul_le_mul_of_nonneg_left _ Uc0)
    have Z:e=t+δ/(n:ℝ):=rfl
    linarith only [Y.2,Z]
  have ⟨Dp,_,Pξ,_⟩:=interior_weight_bounds B D ξ0
  have Pξ0:0≤radialWeight ξ:=(div_pos (ang_pos (chart ξ0)) (sq_pos_of_pos (chart ξ0).1)).le
  have PC1:|p ξ|≤(1/b^2)*((2*A/δ)/(n:ℝ)):=by
    unfold p;rw [abs_mul,abs_of_nonneg Pξ0]
    exact mul_le_mul Pξ ξD (abs_nonneg _) (one_div_nonneg.mpr (sq_nonneg _))
  have PC2:|p t|≤(1/b^2)*((2*A/δ)/(n:ℝ))+Uc*(δ/(n:ℝ)):=by
    have Q:|p t|≤|p ξ|+|p ξ-p t|:=by
      have H:=abs_add_le (p ξ) (p t-p ξ)
      rw [show p ξ+(p t-p ξ)=p t by ring,abs_sub_comm (p t) (p ξ)] at H
      exact H
    exact Q.trans (add_le_add PC1 PC)
  have T0:t∈Icc b d:=⟨T.1,T.2.trans CD.le⟩
  have ⟨_,Pt,_,_⟩:=interior_weight_bounds B D T0
  have Pt0:0≤radialWeight t:=(div_pos (ang_pos (chart T0)) (sq_pos_of_pos (chart T0).1)).le
  have Q:(1-d^2)*|deriv u t|≤|p t|:=by
    unfold p;rw [abs_mul,abs_of_nonneg Pt0]
    exact mul_le_mul_of_nonneg_right Pt (abs_nonneg _)
  have K:=Q.trans PC2
  have Y0:|deriv u t|≤((1/b^2)*((2*A/δ)/(n:ℝ))+Uc*(δ/(n:ℝ)))/(1-d^2):=
    (le_div_iff₀ Dp).mpr (by simpa [mul_comm] using K)
  exact Y0.trans_eq (by unfold δ Uc;field_simp [B.ne',N0.ne',(sub_pos.mpr CD).ne',Dp.ne'] <;>ring)

#print axioms actual_mode_current_deriv_bound
#print axioms actual_mode_interior_derivative_decay
end AdS4CFT3.DiskQES.Angular
