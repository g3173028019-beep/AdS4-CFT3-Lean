import AdS4CFT3.HydroElectricRNFiniteKExtremalOuterUV
/-!
# Physical static outer fields at the two extremal charged roots

At each K>0 the IR regular powers have exponent l>0 and are
the genuine selected extremal RN solutions from the future
horizon out to the UV. The source is nonzero, so the unit
Dirichlet field and its actual ordinary boundary response
are well-defined without a zero-frequency pole assumption.
-/
noncomputable section
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter

lemma dimP_strict {K:ℝ} (K0:0<K):1<dimP K:=by
  have P:=massP_quartic K0.le
  have T:=t_ge_one K0.le
  have X:0<massP K:=by rw [P];positivity
  have D:=dimensions_real K0.le
  by_contra! h
  have e:dimP K=1:=le_antisymm h D.1
  have eq:=D.2.2.1
  rw [e] at eq
  norm_num at eq
  linarith

def lp (K:ℝ):ℝ:=dimP K-1
def lm (K:ℝ):ℝ:=dimM K-1
lemma lp_pos {K:ℝ} (K0:0<K):0<lp K:=sub_pos.mpr (dimP_strict K0)
lemma lm_pos {K:ℝ} (K0:0<K):0<lm K:=by unfold lm;linarith [(dimensions_real K0.le).2.1]
lemma lp_mass {K:ℝ} (K0:0<K):V 3 K (rootP 3 K) 1=6*lp K*(lp K+1):=by
  have e:dimP K*(dimP K-1)=V 3 K (rootP 3 K) 1/6:=(dimensions_real K0.le).2.2.1
  unfold lp
  nlinarith only [e]
lemma lm_mass {K:ℝ} (K0:0<K):V 3 K (rootM 3 K) 1=6*lm K*(lm K+1):=by
  have e:dimM K*(dimM K-1)=V 3 K (rootM 3 K) 1/6:=(dimensions_real K0.le).2.2.2
  unfold lm
  nlinarith only [e]

theorem plus_outer_source_ne {K:ℝ} (K0:0<K):
    uY (c:=rootP 3 K) (lp_pos K0).le 0≠0:=
  outer_source_nonzero (lp_pos K0) K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).1 (lp_mass K0)
theorem minus_outer_source_ne {K:ℝ} (K0:0<K):
    uY (c:=rootM 3 K) (lm_pos K0).le 0≠0:=
  outer_source_nonzero (lm_pos K0) K0 (roots (by norm_num:0≤(3:ℝ)) K0.le).2 (lm_mass K0)

def sourceY {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:= (uY (c:=c) h 0)⁻¹*uY (c:=c) h u
def sourceD {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:= (uY (c:=c) h 0)⁻¹*uD (c:=c) h u
def sourceP {c l:ℝ} (h:0≤l) (u:ℝ):ℂ:= (uY (c:=c) h 0)⁻¹*uP (c:=c) h u
def staticGreen {c l:ℝ} (h:0≤l):ℂ:=sourceD (c:=c) h 0

lemma source_wave {K c l:ℝ} (h:0≤l) (mass:V 3 K c 1=6*l*(l+1)):
    Wave 3 K c 0 (sourceY (c:=c) h) (sourceD (c:=c) h) (sourceP (c:=c) h):=by
  have A:=actual_outer_wave h mass
  constructor
  · intro u U;exact (A.field u U).const_mul _
  · intro u U
    unfold sourceP sourceD;rw [A.momentum u U];ring
  · intro u U
    apply ((A.equation u U).const_mul _).congr_deriv
    unfold sourceY;ring

lemma source_uv_derivative {K c l:ℝ} (h:0≤l) (mass:V 3 K c 1=6*l*(l+1)):
    HasDerivWithinAt (sourceY (c:=c) h) (staticGreen (c:=c) h) (Ici 0) 0:=by
  have D0:Tendsto (uD (c:=c) h) (𝓝[>](0:ℝ)) (𝓝 (uD (c:=c) h 0)):=by
    apply ((uD_continuous h) 0 (by norm_num)).tendsto.mono_left
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) Ioo_subset_Ico_self))
  have A:=actual_outer_wave h mass
  have d:Tendsto (deriv (uY (c:=c) h)) (𝓝[>](0:ℝ)) (𝓝 (uD (c:=c) h 0)):=by
    apply D0.congr'
    filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)] with u U
    exact (A.field u U).deriv.symm
  have b:HasDerivWithinAt (uY (c:=c) h) (uD (c:=c) h 0) (Ici 0) 0:=
    hasDerivWithinAt_Ici_of_tendsto_deriv
      (fun u U=>(A.field u U).differentiableAt.differentiableWithinAt)
      ((uY_continuous h 0 (by norm_num)).mono Ioo_subset_Icc_self)
      (Ioo_mem_nhdsGT (show (0:ℝ)<1 by norm_num)) d
  exact b.const_mul _

lemma source_tip {c l:ℝ} (h:0<l) (src:uY (c:=c) h.le 0≠0):
    Tendsto (sourceY (c:=c) h.le) (𝓝[<](1:ℝ)) (𝓝 0) ∧
    Tendsto (fun u:ℝ=>sourceY (c:=c) h.le u/((1-u)^l:ℝ))
      (𝓝[<](1:ℝ)) (𝓝 ((uY (c:=c) h.le 0)⁻¹)):=by
  refine ⟨?_,?_⟩
  · have T:=((outerY_tip (c:=c) h).comp distance_tip).const_mul ((uY (c:=c) h.le 0)⁻¹)
    change Tendsto (fun u=>sourceY (c:=c) h.le u) _ _
    simp only [mul_zero] at T
    exact T
  · have T:=((outer_tip_amplitude (c:=c) h.le).comp distance_tip).const_mul ((uY (c:=c) h.le 0)⁻¹)
    simp only [mul_one] at T
    apply T.congr'
    filter_upwards with u
    unfold sourceY uY
    simp only [Function.comp_apply]
    ring

theorem actual_plus_outer {K:ℝ} (K0:0<K):
    Wave 3 K (rootP 3 K) 0 (sourceY (c:=rootP 3 K) (lp_pos K0).le)
      (sourceD (c:=rootP 3 K) (lp_pos K0).le) (sourceP (c:=rootP 3 K) (lp_pos K0).le) ∧
    sourceY (c:=rootP 3 K) (lp_pos K0).le 0=1 ∧
    HasDerivWithinAt (sourceY (c:=rootP 3 K) (lp_pos K0).le)
      (staticGreen (c:=rootP 3 K) (lp_pos K0).le) (Ici 0) 0 ∧
    Tendsto (fun u:ℝ=>sourceY (c:=rootP 3 K) (lp_pos K0).le u/((1-u)^lp K:ℝ))
      (𝓝[<](1:ℝ)) (𝓝 ((uY (c:=rootP 3 K) (lp_pos K0).le 0)⁻¹)):=by
  exact ⟨source_wave (lp_pos K0).le (lp_mass K0),inv_mul_cancel₀ (plus_outer_source_ne K0),
    source_uv_derivative (lp_pos K0).le (lp_mass K0),(source_tip (lp_pos K0) (plus_outer_source_ne K0)).2⟩

theorem actual_minus_outer {K:ℝ} (K0:0<K):
    Wave 3 K (rootM 3 K) 0 (sourceY (c:=rootM 3 K) (lm_pos K0).le)
      (sourceD (c:=rootM 3 K) (lm_pos K0).le) (sourceP (c:=rootM 3 K) (lm_pos K0).le) ∧
    sourceY (c:=rootM 3 K) (lm_pos K0).le 0=1 ∧
    HasDerivWithinAt (sourceY (c:=rootM 3 K) (lm_pos K0).le)
      (staticGreen (c:=rootM 3 K) (lm_pos K0).le) (Ici 0) 0 ∧
    Tendsto (fun u:ℝ=>sourceY (c:=rootM 3 K) (lm_pos K0).le u/((1-u)^lm K:ℝ))
      (𝓝[<](1:ℝ)) (𝓝 ((uY (c:=rootM 3 K) (lm_pos K0).le 0)⁻¹)):=by
  exact ⟨source_wave (lm_pos K0).le (lm_mass K0),inv_mul_cancel₀ (minus_outer_source_ne K0),
    source_uv_derivative (lm_pos K0).le (lm_mass K0),(source_tip (lm_pos K0) (minus_outer_source_ne K0)).2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.ExtremeOuter
