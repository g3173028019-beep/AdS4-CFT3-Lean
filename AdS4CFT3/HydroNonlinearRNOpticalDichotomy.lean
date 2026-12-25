import AdS4CFT3.HydroNonlinearRNPolarizedKernel

/-!
# An all-wave-number dichotomy for equilibrium absorption redistribution

Either there is a genuine positive-frequency crossing in the pure
current itself or a single fixed pair of polarizations exhibits
opposite changes across the same nonempty frequency band. This does
not assert the stronger unsupported claim that every individual
current spectrum must cross at every K. Both alternatives are
operational statements about the measured retarded response.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 660000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
open Mixed Grand GlobalRN

/-- A source polarization enters both shear/electric master vertices
linearly. The mixed term here is the actual off-diagonal retarded
response, with no unstated symmetrization normalization. -/
theorem force_polarization (β α K d ω : ℝ) :
    forceSpectrum β α K (mixedDetector d) (mixedDetector d) ω=forceSpectrum β α K metric metric ω+
    (2*(d:ℂ))*forceSpectrum β α K metric electricSource ω+(d:ℂ)^2*forceSpectrum β α K electricSource electricSource ω := by
  simpa [mixedDetector] using general_polarized_response β α K ω (mixedDetector d)

theorem scanned_difference (β α b K d ω : ℝ) :
    difference β α b K (mixedDetector d) (mixedDetector d) ω=difference β α b K metric metric ω+
      2*d*difference β α b K metric electricSource ω+d^2*difference β α b K electricSource electricSource ω := by
  simpa [mixedDetector] using quadratic_difference β α b K ω (mixedDetector d)

theorem current_crossing_or_silent {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    Crossing β α b K ∨ ∀ω,difference β α b K electricSource electricSource ω=0 := by
  let F:=difference β α b K electricSource electricSource
  have C:Continuous F := continuous_difference bp ap (ap.trans lt) kn .. 
  by_cases zero:F=0
  · exact Or.inr (fun ω=>congrFun zero ω)
  left
  obtain ⟨I,S⟩:=current_redistribution bp ap (ap.trans lt) kn
  have E:¬F=ᵐ[volume] 0 := by
    intro eq; exact zero ((C.ae_eq_iff_eq volume continuous_const).mp eq)
  obtain ⟨neg,pos⟩:=neither_sign I S E
  have witness:∃ω,0<F ω := by by_contra! h; exact pos (ae_of_all _ h)
  have loss:∃ω,0< -F ω := by by_contra! h; exact neg (ae_of_all _ (fun x=>neg_nonpos.mp (h x)))
  have even:=difference_even β α b K electricSource electricSource
  have z:F 0=0 := by simp [F,difference]
  obtain ⟨x,xp,p⟩:=positive_witness even z witness
  obtain ⟨y,yp,n⟩:=positive_witness (F:=fun t=> -F t) (fun x=>by unfold F; rw [even]) (by simp [z]) loss
  obtain ⟨ω,m,e⟩:=intermediate_value_uIcc C.continuousOn (mem_uIcc.mpr (Or.inr ⟨(neg_pos.mp n).le,p.le⟩))
  have ωp:0<ω := (lt_min xp yp).trans_le m.1
  change ω*(_-_)=0 at e
  exact ⟨x,y,ω,xp,yp,ωp,m,sub_pos.mp ((mul_pos_iff_of_pos_left xp).mp p),
    sub_neg.mp (negative_factor yp (neg_pos.mp n)),sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left ωp.ne')⟩

def SameBandOpposite (β α b K : ℝ) : Prop :=
  let F:=fun d=>difference β α b K (mixedDetector d) (mixedDetector d)
  ∃i j l h:ℝ,0<l ∧ l<h ∧ ∀x∈Ioo l h,0<F i x ∧ F j x<0

theorem opposite_neighborhood {F G : ℝ → ℝ} (A : Continuous F) (B : Continuous G)
    {x : ℝ} (p : 0<x) (q : 0<F x) (h : G x<0) :
    ∃l r:ℝ,0<l ∧ l<r ∧ ∀y∈Ioo l r,0<F y ∧ G y<0 := by
  have near:{y:ℝ | 0<F y ∧ G y<0}∈𝓝 x := by
    filter_upwards [A.continuousAt.tendsto.eventually_const_lt q,B.continuousAt.tendsto.eventually_lt_const h]
      with y l r using ⟨l,r⟩
  obtain ⟨l,r,m,sub⟩:=mem_nhds_iff_exists_Ioo_subset.mp near
  exact ⟨x,r,p,m.2,fun y n=>sub ⟨m.1.trans n.1,n.2⟩⟩

theorem opposite_calibration (a b:ℝ) (bp:0<b) : ∃r s:ℝ,0<a+2*r*b ∧ a+2*s*b<0 := by
  let d:= -a/(2*b)
  have h (x:ℝ) : a+2*(d+x)*b=2*x*b := by unfold d; field_simp [bp.ne']; ring
  exact ⟨d+1,d+(-1),by rw [h]; positivity,by rw [h]; linarith⟩

theorem sliced_sign_band {a b w:ℝ} (F:ℝ → ℝ → ℝ) (cont:∀d,Continuous (F d)) (wp : 0<w)
    (bp : 0<b) (linear : ∀d,F d w=a+2*d*b) :
    ∃i j l h:ℝ,0<l ∧ l<h ∧ ∀x∈Ioo l h,0<F i x ∧ F j x<0 := by
  obtain ⟨i,j,I,J⟩:=opposite_calibration a b bp
  rw [←linear] at I J
  obtain ⟨l,h,L,H,p⟩:=opposite_neighborhood (cont i) (cont j) wp I J
  exact ⟨i,j,l,h,L,H,p⟩

theorem offdiag_positive_witness {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    ∃w:ℝ,0<w ∧ 0<difference β α b K metric electricSource w := by
  have m:0<momentScale β K := mul_pos (mul_pos Real.pi_pos (one_div_pos.mpr bp)) (sq_pos_of_ne_zero kn)
  have mass:0<measuredArea β α b K metric electricSource := by
    rw [finite_bias_matrix bp ap lt kn]; simpa [metric,electricSource] using mul_pos m (density_shift_positive bp lt)
  apply positive_witness (difference_even β α b K metric electricSource) (by simp [difference])
  by_contra! n; exact (not_lt.mpr (integral_nonpos n)) mass

theorem shared_band_if_silent {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0)
    (H : ∀ω,difference β α b K electricSource electricSource ω=0) : SameBandOpposite β α b K := by
  obtain ⟨w,wp,wp2⟩:=offdiag_positive_witness bp ap lt kn
  let F:ℝ → ℝ → ℝ := fun d=>difference β α b K (mixedDetector d) (mixedDetector d)
  have l (d:ℝ) : F d w=difference β α b K metric metric w+2*d*difference β α b K metric electricSource w := by
    change difference β α b K (mixedDetector d) (mixedDetector d) w=_; rw [scanned_difference,H,mul_zero,add_zero]
  have c (d:ℝ) : Continuous (F d) := continuous_difference bp ap (ap.trans lt) kn (mixedDetector d) (mixedDetector d)
  exact sliced_sign_band F c wp wp2 l

/-- On the positive half-axis the signed moment integrand has precisely
the sign of the actual change of dissipative current. -/
theorem absorption_positive_iff (β α b K : ℝ) {ω : ℝ} (p : 0<ω) (u : Source) :
    0<difference β α b K u u ω ↔
      (forceSpectrum β α K u u ω).im<(forceSpectrum β b K u u ω).im := by
  unfold difference; rw [mul_pos_iff_of_pos_left p,sub_pos]

theorem all_momentum_optical_alternative {β α b K : ℝ} (bp : 0<β) (ap : 0<α) (lt : α<b) (kn : K≠0) :
    Crossing β α b K ∨ SameBandOpposite β α b K := by
  rcases current_crossing_or_silent bp ap lt kn with c|s
  · exact Or.inl c
  · exact Or.inr (shared_band_if_silent bp ap lt kn s)

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN
