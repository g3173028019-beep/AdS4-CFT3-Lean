import AdS4CFT3.DiskQESCovariantModularValuation
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Compact-angle actual differentiation of a general null-cone shape

The positive cut and the arbitrary continuous direction need bounds on
the actual circle, not globally on the unfolded line. A compact
parameter strip bounds their true modular derivatives and justifies
angular integration. This isolates the analytic step used for the
arbitrary nonuniform modular Hessian.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.DiskQES.ConeModular

def angleDomain := Icc (-π) π
def variedRim (b u : ℝ→ℝ) (s φ : ℝ) := b φ+s*u φ

theorem angle_order : -π≤π := by linarith only [pi_pos]
theorem angle_compact : IsCompact angleDomain := isCompact_Icc
theorem angle_contains_zero : (0:ℝ)∈angleDomain := ⟨by linarith only [pi_pos],pi_pos.le⟩

theorem varied_cont {b u : ℝ→ℝ} (B : Continuous b) (U : Continuous u) :
    Continuous (fun z:ℝ×ℝ=>variedRim b u z.1 z.2) := by
  unfold variedRim; exact (B.comp continuous_snd).add (continuous_fst.mul (U.comp continuous_snd))

theorem positive_strip {b u : ℝ→ℝ} (B : Continuous b) (U : Continuous u)
    (P : ∀φ∈angleDomain,0<b φ) :
    ∃δ>0,∀s∈Icc (-δ) δ,∀φ∈angleDomain,0<variedRim b u s φ := by
  obtain ⟨x,X,M⟩:=angle_compact.exists_isMinOn ⟨0,angle_contains_zero⟩ B.continuousOn
  obtain ⟨K,Kb⟩:=angle_compact.exists_bound_of_continuousOn U.continuousOn
  have K0 : 0≤K := (norm_nonneg (u 0)).trans (Kb 0 angle_contains_zero)
  have m := P x X
  let δ:=b x/(2*(K+1))
  have D : 0<δ := by unfold δ; positivity
  refine ⟨δ,D,?_⟩
  intro s S φ F
  have A : |s|≤δ:=abs_le.mpr ⟨S.1,S.2⟩
  have C : |u φ|≤K := by simpa [Real.norm_eq_abs] using Kb φ F
  have J : |s*u φ|≤δ*K := by rw [abs_mul]; exact mul_le_mul A C (abs_nonneg _) D.le
  have δK : δ*K < b x := by
    have E : δ*(2*(K+1))=b x := by unfold δ; field_simp [show 2*(K+1)≠0 by positivity]
    nlinarith only [E,D,mul_nonneg D.le K0]
  unfold variedRim
  have F1 : b x≤b φ := M F
  have F2 : -(δ*K)≤s*u φ := (neg_le_neg J).trans (neg_abs_le _)
  linarith only [F1,F2,δK]

theorem compact_angle_slice {F : ℝ→ℝ→ℝ} {δ : ℝ}
    (C : ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (Icc (-δ) δ×ˢangleDomain))
    {s : ℝ} (S : s∈Icc (-δ) δ) :
    ContinuousOn (F s) angleDomain :=
  C.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ T=>⟨S,T⟩)

theorem angle_derivative {F G : ℝ→ℝ→ℝ} {δ : ℝ} (D : 0<δ)
    (C : ContinuousOn (fun z:ℝ×ℝ=>F z.1 z.2) (Icc (-δ) δ×ˢangleDomain))
    (C1 : ContinuousOn (fun z:ℝ×ℝ=>G z.1 z.2) (Icc (-δ) δ×ˢangleDomain))
    (J : ∀s∈Icc (-δ) δ,∀φ∈angleDomain,HasDerivAt (fun x=>F x φ) (G s φ) s) :
    HasDerivAt (fun s=>∫φ in -π..π,F s φ) (∫φ in -π..π,G 0 φ) 0 := by
  let K:=Icc (-δ) δ
  have KN : K∈𝓝 (0:ℝ):=Icc_mem_nhds (neg_neg_of_pos D) D
  have K0 : (0:ℝ)∈K:=⟨(neg_neg_of_pos D).le,D.le⟩
  obtain ⟨M,HM⟩ := (isCompact_Icc.prod angle_compact).exists_bound_of_continuousOn C1
  have IF (s : ℝ) (S : s∈K) : IntervalIntegrable (F s) volume (-π) π :=
    (compact_angle_slice C S).intervalIntegrable_of_Icc angle_order
  have IG : IntervalIntegrable (G 0) volume (-π) π :=
    (compact_angle_slice C1 K0).intervalIntegrable_of_Icc angle_order
  have H := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=F) (F':=G) (μ:=volume) (bound:=fun _=>M) (s:=K) KN
    (mem_of_superset KN fun s S=>(intervalIntegrable_iff.mp (IF s S)).aestronglyMeasurable)
    (IF 0 K0) (intervalIntegrable_iff.mp IG).aestronglyMeasurable
    (Eventually.of_forall fun φ P s S=>by
      rw [uIoc_of_le angle_order] at P
      exact HM (s,φ) ⟨S,Ioc_subset_Icc_self P⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun φ P s S=>by
      rw [uIoc_of_le angle_order] at P
      exact J s S φ (Ioc_subset_Icc_self P))
  exact H.2

def rayMoment (T : ℝ×ℝ→ℝ) (n : ℕ) (z : ℝ×ℝ) :=
  primitive n (fun r=>T (z.1,r)) z.2

theorem rayMoment_cont {T : ℝ×ℝ→ℝ} (C : Continuous T) (n : ℕ) :
    Continuous (rayMoment T n) := by
  let F:=fun (φ r:ℝ)=>r^n*T (φ,r)
  have HF : Continuous F.uncurry := by change Continuous (fun z:ℝ×ℝ=>z.2^n*T z); fun_prop
  exact intervalIntegral.continuous_parametric_primitive_of_continuous (μ:=volume) (a₀:=0) HF

theorem moment_parameter_contAt {T : ℝ×ℝ→ℝ} (C : Continuous T) {b u : ℝ→ℝ}
    (B : Continuous b) (U : Continuous u) (n : ℕ) {z : ℝ×ℝ} (P : 0<variedRim b u z.1 z.2) :
    ContinuousAt (fun z:ℝ×ℝ=>rayMoment T n (z.2,(variedRim b u z.1 z.2)⁻¹)) z :=
  (rayMoment_cont C n).continuousAt.comp
    (continuous_snd.continuousAt.prodMk ((varied_cont B U).continuousAt.inv₀ P.ne'))

#print axioms positive_strip
#print axioms angle_derivative
end AdS4CFT3.DiskQES.ConeModular
