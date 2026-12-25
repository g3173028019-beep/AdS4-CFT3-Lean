import AdS4CFT3.DiskQESAngularModeInteriorDerivative

/-!
# Frequency-uniform true current at the conformal rim

On a common source-free rim strip 0<t<b<a, the proved
cubic height comparison implies |(p u′)′|≤C t/[a(1−t²)],
independent of n. Thus the genuine radial current cannot
blow up at the boundary as frequency grows. A true
interior slope estimate at one reference radius and the
mean value theorem give a uniform current bound on the
whole rim strip, hence |u′|=O(C t²).
-/
noncomputable section
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.DiskQES.Angular
open AnnularRT Renyi.Disk

theorem physical_rim_current_deriv_bound {n : ℕ} (N : 0<n) {j u : ℝ→ℝ}
    (S : MixedModeResponse n j u) {a b C : ℝ} (A : 0<a) (B : 0<b) (B1 : b<1) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|u t|≤C/(a*(n:ℝ)^2)*t^3)
    (Z : ∀t∈Ioo (0:ℝ) a,j t=0) (BA : b<a) {t : ℝ} (T : t∈Ioc (0:ℝ) b):
    |deriv (fun x=>radialWeight x*deriv u x) t|≤C*b/(a*(1-b^2)) := by
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_lt B1⟩
  have N0:0<(n:ℝ):=by exact_mod_cast N
  have G:=Renyi.Disk.gap X.1.le X.2
  have Gb:=Renyi.Disk.gap B.le B1
  rw [(S.equation t X).deriv,Z t ⟨T.1,T.2.trans_lt BA⟩,add_zero]
  have W:0≤angularWeight t:=(one_div_pos.mpr (mul_pos (sq_pos_of_pos X.1) (ang_pos X))).le
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ)),abs_of_nonneg W]
  have E:=mul_le_mul_of_nonneg_left (U t (Ioo_subset_Icc_self X)) (mul_nonneg (sq_nonneg (n:ℝ)) W)
  have F:(n:ℝ)^2*angularWeight t*(C/(a*(n:ℝ)^2)*t^3)=C*t/(a*(1-t^2)):=by
    unfold angularWeight ang;field_simp [N0.ne',A.ne',G.ne',T.1.ne'] <;> ring
  rw [F] at E
  apply E.trans
  apply (div_le_div_iff₀ (mul_pos A G) (mul_pos A Gb)).mpr
  have T2:t^2≤b^2:=(sq_le_sq₀ T.1.le B.le).mpr T.2
  have D:1-b^2≤1-t^2:=by linarith only [T2]
  have H:=mul_le_mul T.2 D Gb.le B.le
  convert mul_le_mul_of_nonneg_left H (mul_nonneg C0 A.le) using 1 <;>ring

theorem physical_rim_current_from_reference {n : ℕ} (N : 0<n) {j u : ℝ→ℝ}
    (S : MixedModeResponse n j u) {a b C D : ℝ} (A : 0<a) (B : 0<b) (B1 : b<1) (C0 : 0≤C)
    (U : ∀t∈Icc (0:ℝ) 1,|u t|≤C/(a*(n:ℝ)^2)*t^3)
    (Z : ∀t∈Ioo (0:ℝ) a,j t=0) (BA : b<a)
    (D0 : 0≤D) (R : |radialWeight b*deriv u b|≤D) {t : ℝ} (T : t∈Ioc (0:ℝ) b):
    |radialWeight t*deriv u t|≤D+C*b^2/(a*(1-b^2)) := by
  let p:=fun x=>radialWeight x*deriv u x
  let K:=C*b/(a*(1-b^2))
  have K0:0≤K:=by unfold K;exact div_nonneg (mul_nonneg C0 B.le) (mul_nonneg A.le (Renyi.Disk.gap B.le B1).le)
  have Kb:K*b=C*b^2/(a*(1-b^2)):=by unfold K;ring
  by_cases E:t=b
  · subst t;rw [←Kb];exact R.trans (le_add_of_nonneg_right (mul_nonneg K0 B.le))
  have Lt:t<b:=lt_of_le_of_ne T.2 E
  have X:Icc t b⊆Ioo (0:ℝ) 1:=fun x X=>⟨T.1.trans_le X.1,X.2.trans_lt B1⟩
  have Cp:ContinuousOn p (Icc t b):=fun x X0=>(S.equation x (X X0)).continuousAt.continuousWithinAt
  have Dp:DifferentiableOn ℝ p (Ioo t b):=fun x X0=>(S.equation x (X (Ioo_subset_Icc_self X0))).differentiableAt.differentiableWithinAt
  obtain ⟨ξ,Y,V⟩:=exists_deriv_eq_slope p Lt Cp Dp
  have L:|deriv p ξ|≤K:=physical_rim_current_deriv_bound N S A B B1 C0 U Z BA ⟨T.1.trans Y.1,Y.2.le⟩
  rw [V,abs_div,abs_of_pos (sub_pos.mpr Lt)] at L
  have J:|p b-p t|≤K*(b-t):=(div_le_iff₀ (sub_pos.mpr Lt)).mp L
  have J0:|p t|≤|p b|+|p b-p t|:=by
    have A0:=abs_add_le (p b) (p t-p b)
    rw [show p b+(p t-p b)=p t by ring,abs_sub_comm (p t) (p b)] at A0;exact A0
  rw [←Kb]
  exact J0.trans (add_le_add R (J.trans (mul_le_mul_of_nonneg_left (by linarith only [T.1]) K0)))

theorem physical_rim_slope_from_current {u : ℝ→ℝ} {b D t : ℝ} (B : 0<b) (B1 : b<1)
    (D0 : 0≤D) (T : t∈Ioc (0:ℝ) b) (C : |radialWeight t*deriv u t|≤D):
    |deriv u t|≤D/(1-b^2)*t^2 := by
  have X:t∈Ioo (0:ℝ) 1:=⟨T.1,T.2.trans_lt B1⟩
  have G:=Renyi.Disk.gap X.1.le X.2
  have Gb:=Renyi.Disk.gap B.le B1
  have P:0≤radialWeight t:=(div_pos (ang_pos X) (sq_pos_of_pos X.1)).le
  rw [abs_mul,abs_of_nonneg P] at C
  have A:(1-b^2)*|deriv u t|≤D*t^2:=by
    have Q:t^2≤b^2:=(sq_le_sq₀ T.1.le B.le).mpr T.2
    have H:=mul_le_mul_of_nonneg_right (show 1-b^2≤1-t^2 by linarith only [Q]) (abs_nonneg (deriv u t))
    have K:=mul_le_mul_of_nonneg_right C (sq_nonneg t)
    have E:radialWeight t*|deriv u t| * t^2=(1-t^2)*|deriv u t|:=by unfold radialWeight ang;field_simp [T.1.ne'] <;> ring
    rw [E] at K
    exact H.trans K
  -- The current inequality is rearranged only by a strictly positive gap.
  have W:|deriv u t|≤(D*t^2)/(1-b^2):=(le_div_iff₀ Gb).mpr (by convert A using 1 <;>ring)
  exact W.trans_eq (by ring)

#print axioms physical_rim_current_from_reference
#print axioms physical_rim_slope_from_current
end AdS4CFT3.DiskQES.Angular
