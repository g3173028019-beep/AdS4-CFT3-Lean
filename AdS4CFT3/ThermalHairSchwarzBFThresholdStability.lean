import AdS4CFT3.ThermalHairSchwarzBFHardyEnergy
import AdS4CFT3.ThermalHairSchwarzFullDirichlet

/-!
# Absence of growing physical vacuum Einstein–BF modes for λ≥1/2

This strengthens the uniform positive-temperature λ≥3/4 cutoff. The
geometric current is evaluated on the true two independent BF traces
and the nonextremal ingoing clock. It applies for arbitrary complex
growth exponent with positive real part, not just a purely imaginary
physical frequency. The former pointwise sufficient high-temperature
criterion is retained separately and covers additional low harmonics.
The uniform constant refers to all positive-temperature vacuum saddles,
not a threshold at one fixed R, general Robin, or finite scalar hair.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
open Set Filter Complex
open scoped Topology ComplexConjugate

def edge : ℝ:=Real.sqrt (1/3)
theorem edge_pos : 0<edge:=Real.sqrt_pos.mpr (by norm_num)
theorem edge_law : 3*edge^2=1:=by rw [edge,Real.sq_sqrt (by norm_num : (0:ℝ)≤1/3)];norm_num
theorem edge_lt {R : ℝ} (rp : 0<R) (hot : 1<3*R^2):edge<R:=by
  by_contra! h;have b:=sq_le_sq' (by linarith [edge_pos] : -edge≤R) h
  nlinarith [edge_law]

theorem capped_weight {e R r : ℝ} (ep : 0<e) (crit : 3*e^2=1) (hot : e<R) (er : R<r)
    (sp : 0<f R r) (lam χ : ℝ) (xp : 0≤χ) (cap : 1/2≤lam+χ) :
    0<1/(r*f R r)*χ+corrected e R lam r :=by
  have rp:=ep.trans hot;have rr:=rp.trans er
  have id:corrected e R (lam+χ) r=corrected e R lam r+χ/r^3:=by
    dsimp [corrected,dimPot];field_simp [rr.ne',ep.ne'] <;> ring
  have slow:f R r<r^2:=by
    have s:r+mass R>0:=by dsimp [mass];nlinarith [pow_pos rp 3]
    have k:=div_pos s rr;rw [add_div,div_self rr.ne'] at k
    dsimp only [f];linarith
  have q:1/r^3≤1/(r*f R r):=by
    apply one_div_le_one_div_of_le (mul_pos rr sp)
    calc r*f R r≤r*r^2:=mul_le_mul_of_nonneg_left slow.le rr.le
         _=r^3:=by ring
  have b:=corrected_positive ep crit hot er cap;rw [id] at b
  apply b.trans_le
  calc corrected e R lam r+χ/r^3=1/r^3*χ+corrected e R lam r:=by ring
       _≤1/(r*f R r)*χ+corrected e R lam r:=add_le_add (mul_le_mul_of_nonneg_right q xp) le_rfl

theorem sharp_scalar {R lam : ℝ} (rp : 0<R) (hot : 1<3*R^2)
    {z : ℂ} (cap : 1/2≤lam+normSq z) (zp : 0<z.re) {u p : ℝ→ℂ} {β : ℂ}
    (H : Canonical R (mass R) lam (f R) z u p)
    (ui : Tendsto u (𝓝[>]R) (𝓝 0)) (pi : Tendsto p (𝓝[>]R) (𝓝 0))
    (uv : Tendsto u atTop (𝓝 β)) (pu : Tendsto p atTop (𝓝 0)) :
    ∀r : ℝ,R<r → u r=0 ∧ p r=0 :=by
  let e:=edge;have ep:0<e:=edge_pos;have crit:3*e^2=1:=edge_law;have er:e<R:=edge_lt rp hot
  obtain ⟨I,U⟩:=modified_ends ep crit er (z:=z) ui pi uv pu
  have weights (r : ℝ) (rr : R<r) :
      0<r/f R r ∧ 0<1/(r*f R r)*normSq z+corrected e R lam r:=by
    have fr:=physical_speed rp hot rr;have rpos:=rp.trans rr
    exact ⟨div_pos rpos fr,capped_weight ep crit er rr fr lam (normSq z) (normSq_nonneg _) cap⟩
  have pos (r : ℝ) (rr : R<r) : 0≤squares e R lam r z (u r) (p r):=by
    obtain ⟨a,b⟩:=weights r rr
    exact mul_nonneg zp.le (add_nonneg (mul_nonneg a.le (normSq_nonneg _)) (mul_nonneg b.le (normSq_nonneg _)))
  have Z:=Power.zero_ends (work:=current e R z u p) (fun r rr=>modified_jet ep crit er rr (physical_speed rp hot rr) H) pos I U
  intro r rr;obtain ⟨a,b⟩:=weights r rr
  have eq:=(mul_eq_zero.mp (Z r rr).2).resolve_left zp.ne'
  obtain ⟨x,y⟩:=(add_eq_zero_iff_of_nonneg (mul_nonneg a.le (normSq_nonneg _)) (mul_nonneg b.le (normSq_nonneg _))).mp eq
  have uh:u r=0:=normSq_eq_zero.mp ((mul_eq_zero.mp y).resolve_left b.ne')
  have ph:p r+(coeff e R r:ℂ)*u r=0:=normSq_eq_zero.mp ((mul_eq_zero.mp x).resolve_left a.ne')
  exact ⟨uh,by simpa [uh] using ph⟩

end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz.BF.Hardy
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
open Set Filter Complex
open scoped Topology

theorem full_threshold_exclusion {R lam μ : ℝ} (rp : 0<R) (hot : 1<3*R^2) (lp : 0<lam)
    {γ z h j β : ℂ} (sector : 1/2≤lam+normSq z ∨ 0≤4*lam+9*R^2-6) (mp : 0<μ) {w : ℝ→Cell} {a : ℝ→Advanced} {tip : Advanced} (zp : 0<z.re)
    (E : Einstein R (f R) (drift R) (fun _=> -(9/4:ℂ)) γ lam z w)
    (I : Ingoing R (fun _=>1) (fun r=>(f R r:ℂ)) (fun r=>(drift R r:ℂ)) (fun _=>0) γ lam z w
      (clockFactor (optical R) z) a tip) (M : MetricTrace z w 0 h j)
    (V : BFPacket (fun r : ℝ=>(Real.log (r/μ):ℂ)) (fun r : ℝ=>((r^(3/2:ℝ):ℝ):ℂ))
      (fun r=>(f R r:ℂ)) w 0 β) : ∀r : ℝ,R<r → w r=0 :=by
  rcases sector with bound|bound
  · have grav:=physical_mode_exclusion rp hot lp zp E I M
    have G:=physical_profile rp hot lp.le
    have val (r : ℝ) (_ : R<r) : (f R r:ℂ)=BF.bg (mass R) r:=by dsimp [f,BF.bg];push_cast;rfl
    have jet (r : ℝ) (e : R<r) : HasDerivAt (fun t=>(f R t:ℂ)) (BF.bgD (mass R) r) r:=by
      apply (G.metricJet r e).ofReal_comp.congr_deriv;dsimp [drift,BF.bgD];push_cast;rfl
    have eq:=BF.actual_BF_master rp G.speed val jet (BF.true_scalar_rows E)
    obtain ⟨ui,pi⟩:=BF.ingoing_decay rp I (clock_vanishes rp hot (optical_jet rp hot) zp)
    obtain ⟨U,P⟩:=BF.source_free_BF rp hot mp V
    have matter:=BF.Hardy.sharp_scalar rp hot bound zp eq ui pi U P
    intro r er;obtain ⟨H,J,C⟩:=grav r er;obtain ⟨x,p⟩:=matter r er
    obtain ⟨Y,V⟩:=BF.invert_zero (rp.trans er) (f R) w x p
    funext i;fin_cases i <;> assumption
  · exact full_Dirichlet_exclusion rp hot lp bound mp zp E I M V

#print axioms full_threshold_exclusion
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Schwarz
