import AdS4CFT3.AnnularRTPhysicalSubtraction

/-!
# Existence of a common physical cutoff on both circular ends

The endpoint-subtracted limit previously allowed independently chosen
cut parameters. Here the actual physical cutoff z=δ determines both:
the profile is continuous, is strictly inside the bulk for 0<s≤π/4,
and vanishes exactly at zero. Any selected hit in this cap interval
converges to the correct boundary end as δ→0⁺.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.AnnularRT

def sideHeight (a b σ s : ℝ) := exp (b+σ*profile a 0 s)*(a*sin s)
def sideCut (a b σ δ : ℝ) := by
  classical
  exact if h:∃s∈Icc (0:ℝ) (π/4),sideHeight a b σ s=δ then h.choose else 0

theorem sideHeight_cont {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (b σ : ℝ) : Continuous (sideHeight a b σ) := by
  have U : Continuous (profile a 0) := continuous_iff_continuousAt.mpr (fun s=>(profile_d A 0 s).continuousAt)
  exact (continuous_exp.comp (continuous_const.add (continuous_const.mul U))).mul (continuous_const.mul continuous_sin)

theorem sideHeight_zero (a b σ : ℝ) : sideHeight a b σ 0=0 := by simp [sideHeight]
theorem sideHeight_pos {a s : ℝ} (A : 0<a) (I : s∈Ioo (0:ℝ) π) (b σ : ℝ) :
    0<sideHeight a b σ s := mul_pos (exp_pos _) (mul_pos A (sin_pos_of_pos_of_lt_pi I.1 I.2))

theorem sideCut_spec {a δ : ℝ} (A : a∈Ioo (0:ℝ) 1) (b σ : ℝ)
    (I : δ∈Ioc (0:ℝ) (sideHeight a b σ (π/4))) :
    sideCut a b σ δ∈Ioc (0:ℝ) (π/4) ∧ sideHeight a b σ (sideCut a b σ δ)=δ := by
  have q : (0:ℝ)≤π/4 := by positivity
  obtain ⟨s,S,e⟩ := intermediate_value_Icc q (sideHeight_cont A b σ).continuousOn
    (show δ∈Icc (sideHeight a b σ 0) (sideHeight a b σ (π/4)) from ⟨(sideHeight_zero _ _ _).trans_le I.1.le,I.2⟩)
  have E : ∃s∈Icc (0:ℝ) (π/4),sideHeight a b σ s=δ := ⟨s,S,e⟩
  rw [sideCut,dite_eq_left E]
  obtain ⟨H,K⟩ := E.choose_spec
  refine ⟨⟨H.1.lt_of_ne ?_,H.2⟩,K⟩
  intro z; rw [←z,sideHeight_zero] at K; exact I.1.ne K

theorem sideCut_tends_rim {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (b σ : ℝ) :
    Tendsto (sideCut a b σ) (𝓝[>] 0) (𝓝[>] 0) := by
  let f := sideHeight a b σ
  have Q : π/4∈Ioo (0:ℝ) π := ⟨by positivity,by linarith only [pi_pos]⟩
  have uv : ∀ᶠ δ in 𝓝[>] (0:ℝ),δ∈Ioo (0:ℝ) (f (π/4)) := Ioo_mem_nhdsGT (sideHeight_pos A.1 Q b σ)
  have Z := uv.mono (fun δ I=>(sideCut_spec A b σ (Ioo_subset_Ioc_self I)).1.1)
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_order.mpr ⟨fun k kp=>Z.mono (fun _ z=>kp.trans z),?_⟩,Z⟩
  intro k kp
  rcases lt_or_ge (π/4) k with hi|lo
  · exact uv.mono (fun δ I=>(sideCut_spec A b σ (Ioo_subset_Ioc_self I)).1.2.trans_lt hi)
  · obtain ⟨s,S,mn⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr lo) (sideHeight_cont A b σ).continuousOn
    have pos : 0<f s := sideHeight_pos A.1 ⟨kp.trans_le S.1,S.2.trans_lt Q.2⟩ b σ
    filter_upwards [uv,Ioo_mem_nhdsGT pos] with δ I L
    obtain ⟨J,E⟩ := sideCut_spec A b σ (Ioo_subset_Ioc_self I)
    by_contra! h
    have M := mn (show sideCut a b σ δ∈Icc k (π/4) from ⟨h,J.2⟩)
    exact L.2.not_ge (M.trans_eq E)

theorem physical_end_heights {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u s : ℝ) :
    surfaceDepth a u s=sideHeight a u 1 s ∧ surfaceDepth a u (π-s)=sideHeight a (u+2*halfWidth a) (-1) s := by
  have E := profile_reflection a u A s
  rw [(boundary_scale_and_waist a u).2] at E
  have eq : profile a u (π-s)=u+2*halfWidth a-profile a 0 s := by unfold profile at E ⊢; linarith
  simp only [surfaceDepth,depth,zeta,sideHeight,sin_pi_sub,eq,one_mul,neg_one_mul,←sub_eq_add_neg]
  constructor
  · simp [profile]
  · trivial

def innerCut (a u δ : ℝ) := sideCut a u 1 δ
def outerCut (a u δ : ℝ) := sideCut a (u+2*halfWidth a) (-1) δ

theorem physical_common_cutoff {a : ℝ} (A : a∈Ioo (0:ℝ) 1) (u : ℝ) :
    Tendsto (fun δ=>(∫s in innerCut a u δ..π-outerCut a u δ,actualDensity a u s)-
      (surfaceRadius a u 0+surfaceRadius a u π)/δ) (𝓝[>] (0:ℝ)) (𝓝 (connectedArea a)) := by
  apply common_physical_area_limit A u (sideCut_tends_rim A u 1) (sideCut_tends_rim A (u+2*halfWidth a) (-1))
  have Q : π/4∈Ioo (0:ℝ) π := ⟨by positivity,by linarith only [pi_pos]⟩
  filter_upwards [Ioo_mem_nhdsGT (sideHeight_pos A.1 Q u 1),Ioo_mem_nhdsGT (sideHeight_pos A.1 Q (u+2*halfWidth a) (-1))] with δ U V
  exact ⟨(physical_end_heights A u _).1.trans (sideCut_spec A u 1 (Ioo_subset_Ioc_self U)).2,
    (physical_end_heights A u _).2.trans (sideCut_spec A (u+2*halfWidth a) (-1) (Ioo_subset_Ioc_self V)).2⟩

#print axioms physical_common_cutoff
end AdS4CFT3.AnnularRT
