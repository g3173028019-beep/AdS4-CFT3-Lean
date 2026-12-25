import AdS4CFT3.HydroSpectralGlobalRNMeasuredLineshape
import AdS4CFT3.HydroSpectralLorentzFourier

/-!
# Real-time equilibrium relaxation from the entire RN spectral measure

The observable is the cosine transform of the integrable static/Kubo
spectral density, not a Fourier transform of a UV-divergent ordinary
Wightman mass. Its hydrodynamic signal is a nonoscillatory exponential
plus a damped sound cosine. The error is uniform over all real time,
so the theorem covers observation times depending on momentum, including
diffusive-scale measurements many sound cycles after preparation.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
open Real Complex Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed

theorem transported_cosine (P : ℝ → ℝ) {q : ℝ} (qn : q≠0) (c t : ℝ) :
    cosineProbe (packet P q c) t=(∫u:ℝ,Real.cos (t*(q*c+q^2*u))*P u) := by
  let F:=fun u:ℝ=>Real.cos (t*(q*c+q^2*u))*P u
  have e (ω:ℝ) : Real.cos (t*ω)*packet P q c ω=packet F q c ω := by
    unfold packet F; rw [mul_inv_cancel_left₀ (pow_ne_zero 2 qn),add_sub_cancel]; ring
  unfold cosineProbe; simp_rw [e]; exact packet_mass F qn c

theorem shifted_integrable {P : ℝ → ℝ} (I : Integrable P) (t q c : ℝ) :
    Integrable (fun u:ℝ=>Real.cos (t*(q*c+q^2*u))*P u) := by
  apply I.bdd_mul (c:=1)
  · exact (show Continuous (fun u:ℝ=>Real.cos (t*(q*c+q^2*u))) by fun_prop).aestronglyMeasurable
  · exact ae_of_all _ (fun _=>Real.abs_cos_le_one _)

theorem cosine_additive {P Q : ℝ → ℝ} (I : Integrable P) (J : Integrable Q) (t : ℝ) :
    cosineProbe (fun ω=>P ω+Q ω) t=cosineProbe P t+cosineProbe Q t := by
  unfold cosineProbe; simp_rw [mul_add]; rw [integral_add (cosine_integrable I _) (cosine_integrable J _)]

def timeEnvelope (a ν c : ℝ) (u v : Source) (q t : ℝ) :=
  Real.pi*(centralVertex a u v/RN.diffWidth a)*Real.exp (-(RN.diffWidth a)*(q^2*|t|))+
  2*Real.pi*acousticResidue a ν u v*Real.exp (-(RN.soundWidth a)*(q^2*|t|))*Real.cos (c*q*t)

theorem profile_cosine_nonnegative_time {a ν c q t : ℝ} (ap : 0<a) (qn : q≠0) (tp : 0≤t) (u v : Source) :
    cosineProbe (spectralProfile a ν c u v q) t=timeEnvelope a ν c u v q t := by
  let A:=acousticResidue a ν u v; let H:=centralVertex a u v/RN.diffWidth a
  let d:=RN.diffWidth a; let g:=RN.soundWidth a
  let P:=line A g; let Q:=line H d
  have p:Integrable P := line_integrable A (RN.sound_width_pos ap)
  have qh:Integrable Q := line_integrable H (RN.diff_width_pos ap)
  have pt:0≤q^2*t := mul_nonneg (sq_nonneg _) tp
  have side : (∫u:ℝ,Real.cos (t*(q*(-c)+q^2*u))*P u)+(∫u:ℝ,Real.cos (t*(q*c+q^2*u))*P u)=
      2*Real.cos (t*q*c)*cosineProbe P (q^2*t) := by
    rw [←integral_add (shifted_integrable p t q (-c)) (shifted_integrable p t q c)]
    have e (u:ℝ) : Real.cos (t*(q*(-c)+q^2*u))*P u+Real.cos (t*(q*c+q^2*u))*P u=
        (2*Real.cos (t*q*c))*(Real.cos ((q^2*t)*u)*P u) := by
      rw [show t*(q*(-c)+q^2*u)= -(t*q*c)+(q^2*t)*u by ring,
        show t*(q*c+q^2*u)=t*q*c+(q^2*t)*u by ring,Real.cos_add,Real.cos_add,Real.cos_neg,Real.sin_neg]
      ring
    simp_rw [e]; rw [integral_const_mul]; rfl
  have center : (∫u:ℝ,Real.cos (t*(q*0+q^2*u))*Q u)=cosineProbe Q (q^2*t) := by
    unfold cosineProbe; apply integral_congr_ae; apply ae_of_all; intro a
    change Real.cos _*Q a=Real.cos _*Q a; congr 2; ring
  change cosineProbe (fun y=>packet P q (-c) y+packet Q q 0 y+packet P q c y) t=_
  have zl : Integrable (fun y=>packet P q (-c) y+packet Q q 0 y) := (packet_integrable p qn (-c)).add (packet_integrable qh qn 0)
  rw [cosine_additive zl (packet_integrable p qn c),
    cosine_additive (packet_integrable p qn (-c)) (packet_integrable qh qn 0)]
  simp_rw [transported_cosine _ qn]
  rw [center,show (∫u:ℝ,Real.cos (t*(q*(-c)+q^2*u))*P u)+cosineProbe Q (q^2*t)+(∫u:ℝ,Real.cos (t*(q*c+q^2*u))*P u)=
    ((∫u:ℝ,Real.cos (t*(q*(-c)+q^2*u))*P u)+(∫u:ℝ,Real.cos (t*(q*c+q^2*u))*P u))+cosineProbe Q (q^2*t) by ring,side]
  unfold P Q; rw [line_transform A (RN.sound_width_pos ap) pt,line_transform H (RN.diff_width_pos ap) pt]
  unfold timeEnvelope; rw [abs_of_nonneg tp,show t*q*c=c*q*t by ring]
  rw [show -(q^2*t)*d= -d*(q^2*t) by ring,show -(q^2*t)*g= -g*(q^2*t) by ring]
  change _=Real.pi*H*Real.exp (-d*(q^2*t))+2*Real.pi*A*Real.exp (-g*(q^2*t))*Real.cos (c*q*t)
  ring

theorem profile_cosine {a ν c q : ℝ} (ap : 0<a) (qn : q≠0) (u v : Source) (t : ℝ) :
    cosineProbe (spectralProfile a ν c u v q) t=timeEnvelope a ν c u v q t := by
  by_cases p:0≤t
  · exact profile_cosine_nonnegative_time ap qn p u v
  have nt:0≤ -t := neg_nonneg.mpr (le_of_not_ge p)
  have e (F:ℝ → ℝ) : cosineProbe F t=cosineProbe F (-t) := by simp [cosineProbe,neg_mul,Real.cos_neg]
  rw [e,profile_cosine_nonnegative_time ap qn nt u v]; simp [timeEnvelope,abs_neg,mul_neg,Real.cos_neg]

/-- For each actual momentum, the same L¹ error controls every real
observation time. -/
theorem time_signal_bound {a ν c q : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (qn : q≠0)
    (u v : Source) (t : ℝ) :
    |cosineProbe (staticSpectrum ha ν u v q) t-timeEnvelope a ν c u v q t|≤
      ∫ω:ℝ,|staticSpectrum ha ν u v q ω-spectralProfile a ν c u v q ω| := by
  let F:=staticSpectrum ha ν u v q; let P:=spectralProfile a ν c u v q
  have I : Integrable F := (physical_dispersion ap ha qn vn u v).1
  have J : Integrable P := profile_integrable ap qn u v
  rw [←profile_cosine ap qn u v t]; unfold cosineProbe
  rw [←integral_sub (cosine_integrable I t) (cosine_integrable J t)]
  have e (ω:ℝ) : Real.cos (t*ω)*F ω-Real.cos (t*ω)*P ω=Real.cos (t*ω)*(F ω-P ω) := by ring
  change |∫ω:ℝ,Real.cos (t*ω)*F ω-Real.cos (t*ω)*P ω|≤∫ω:ℝ,|F ω-P ω|
  simp_rw [e]
  have b:=norm_integral_le_integral_norm (μ:=volume) (fun ω=>Real.cos (t*ω)*(F ω-P ω))
  simp only [Real.norm_eq_abs] at b
  apply b.trans (integral_mono (cosine_integrable ((I.sub J)) t).abs ((I.sub J).abs) _)
  intro ω; change |Real.cos (t*ω)*(F ω-P ω)|≤|F ω-P ω|; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The diffusive envelope and damped sound oscillation hold uniformly
over unbounded observation times in the long-wavelength limit. -/
theorem uniform_time_signal {a ν c : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (cp : 0<c) (cs : c^2=1/2)
    (u v : Source) : ∀ε>0,∃δ>0,∀q:ℝ,0<q→q<δ→∀t:ℝ,
      |cosineProbe (staticSpectrum ha ν u v q) t-timeEnvelope a ν c u v q t|<ε := by
  intro ε ep; by_contra! h
  let r:=fun n:ℕ=>1/((n:ℝ)+1)
  have rp:∀n,0<r n := by intro n; unfold r; positivity
  choose q qp qr t bad using fun n=>h (r n) (rp n)
  have qt:Tendsto q atTop (𝓝 0) := squeeze_zero (fun n=>(qp n).le) (fun n=>(qr n).le)
    (show Tendsto r atTop (𝓝 0) from tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨n,h⟩:=((physical_full_line ap ha vn cp cs u v qp qt).eventually_lt_const ep).exists
  exact (not_lt_of_ge (bad n)) ((time_signal_bound ap ha vn (qp n).ne' u v (t n)).trans_lt h)

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
