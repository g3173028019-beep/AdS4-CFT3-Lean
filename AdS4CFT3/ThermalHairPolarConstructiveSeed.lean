import AdS4CFT3.ThermalHairPolarMellinMetricLimits
import AdS4CFT3.ThermalHairPolarFrequencySeedGerm

/-!
# Two-amplitude genuine ingoing spectral seed without prescribed inverses

Closed geometric horizon limits are now the inputs, rather than a
postulated reference inverse or small-norm estimate. The physical
positive compact harmonic makes the Schur determinant nonzero at the
tip. Shrinking once for finite inversion and twice for the two different
normal transport rows leaves a single interval and no restrictions on
the prescribed gravitational and matter amplitudes.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Frequency
open Set Filter Complex
open scoped Topology

variable {R b k : ℝ} {d s : ℝ→ℝ}

theorem from_resolved_geometry (G : HorizonMetric R b k d s) (H : SlabChart R b) {γ lam z₀ : ℂ} (hz : 0≤z₀.re)
    (n : ∀x,schur H.toChart γ lam z₀ x≠0) (sh : H.speed ⟨R,⟨le_rfl,G.interval.le⟩⟩=0) :
    ∃t,∃rt : R<t,∃tb : t≤b,∀C V : ℂ,∃ S : ℂ→Seed R t,AnalyticSeedAt S z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      SeedODE rt (restrictChart tb H) d s k γ lam z C V (S z) ∧
      ∀ T,SeedODE rt (restrictChart tb H) d s k γ lam z C V T → T=S z := by
  obtain ⟨u,ru,ub,inverses⟩:=G.uniform_two_inverse hz
  let H':=restrictChart ub H
  have n' (x : Icc R u) : schur H'.toChart γ lam z₀ x≠0:=n (restrictPoint ub x)
  obtain ⟨t,rt,tu,ct⟩:=true_center_contraction (H:=H') ru n' (show H'.speed _=0 from sh)
    (show 1≤G.inverseCap z₀ from le_max_left ..)
  obtain ⟨A,B,as',bs',bA,bB⟩:=inverses t rt tu
  let tb:=tu.trans ub
  refine ⟨t,rt,tb,?_⟩;intro C V
  exact regular_ingoing_spectral_germ (H:=restrictChart tb H) C V (fun x=>n (restrictPoint tb x)) as' bs' (ct A B bA bB)

theorem true_schur_horizon {R k d₀ lam : ℝ} (rp : 0<R) (kp : 0<k) (dp : 0<d₀) (lp : 0<lam)
    {z : ℂ} (hz : 0≤z.re) (H : SlabChart R b) (rb : R≤b) (γ : ℂ)
    (r : H.invRadius (horizonPoint rb)=(R:ℂ)⁻¹) (d0 : H.lapse (horizonPoint rb)=(d₀:ℂ))
    (sp : H.speed (horizonPoint rb)=0) (z0 : H.redshift (horizonPoint rb)=(k:ℂ)) :
    schur H.toChart γ lam z (horizonPoint rb)≠0 := by
  let u:=horizonPoint rb
  have rn:=Complex.ofReal_ne_zero.mpr rp.ne'
  have e:schur H.toChart γ lam z u=((((lam*d₀/(2*R^2):ℝ):ℂ))+z/(R:ℂ))*((k:ℂ)+2*z):=by
    change ((1/2:ℂ)*((lam:ℂ)*H.lapse u*(H.invRadius u)^2)+z*H.invRadius u)*(H.redshift u+2*z)-2*z*H.speed u*_=_
    rw [r,d0,sp,z0];push_cast;field_simp [rn];ring
  rw [e]
  apply mul_ne_zero
  · intro h
    have h':=congrArg Complex.re h
    rw [Complex.add_re,Complex.ofReal_re,Complex.div_ofReal_re,Complex.zero_re] at h'
    have pp:0<lam*d₀/(2*R^2):=by positivity
    linarith [div_nonneg hz rp.le]
  · apply_fun Complex.re;push_cast;simp [Complex.add_re,Complex.mul_re]
    positivity

theorem shrink_nonzero {g : SlabPath R b} (rb : R<b) (n : g (horizonPoint rb.le)≠0) :
    ∃t,∃rt : R<t,∃tb : t≤b,∀x : Icc R t,restrictPath tb g x≠0 := by
  have nr:extendPath rb.le g R≠0:=by
    rw [extend_at g (show R∈Icc R b from ⟨le_rfl,rb.le⟩)];exact n
  have A:∀ᶠ y in 𝓝 R,extendPath rb.le g y≠0:=(extend_continuous (rb:=rb.le) g).continuousAt.eventually_ne nr
  obtain ⟨u,ru,h⟩:=mem_nhdsGT_iff_exists_Ioc_subset.mp (A.filter_mono nhdsWithin_le_nhds)
  let t:=min u b
  have rt:R<t:=lt_min ru rb;have tb:t≤b:=min_le_right ..
  refine ⟨t,rt,tb,?_⟩;intro x
  rcases x.2.1.eq_or_lt with e|e
  · have q:restrictPoint tb x=horizonPoint rb.le:=Subtype.ext e.symm
    change g (restrictPoint tb x)≠0;rw [q];exact n
  · have q:=h (show x.val∈Ioc R u from ⟨e,x.2.2.trans (min_le_left ..)⟩)
    change extendPath rb.le g x.val≠0 at q
    rw [extend_at g (show (x:ℝ)∈Icc R b from ⟨x.2.1,x.2.2.trans tb⟩)] at q
    exact q

theorem unique_physical_spectral_seed (G : HorizonMetric R b k d s) (H : SlabChart R b)
    {γ lam d₀ : ℝ} (lp : 0<lam) (dp : 0<d₀) {z₀ : ℂ} (hz : 0≤z₀.re)
    (ri : H.invRadius (horizonPoint G.interval.le)=(R:ℂ)⁻¹) (de : H.lapse (horizonPoint G.interval.le)=(d₀:ℂ))
    (sp : H.speed (horizonPoint G.interval.le)=0) (sg : H.redshift (horizonPoint G.interval.le)=(k:ℂ)) :
    ∃t,∃rt : R<t,∃tb : t≤b,∀C V : ℂ,∃ S : ℂ→Seed R t,AnalyticSeedAt S z₀ ∧ ∀ᶠ z in 𝓝 z₀,
      SeedODE rt (restrictChart tb H) d s k γ lam z C V (S z) ∧
      ∀ T,SeedODE rt (restrictChart tb H) d s k γ lam z C V T → T=S z := by
  obtain ⟨u,ru,ub,reg⟩:=shrink_nonzero G.interval (true_schur_horizon G.Rpos G.kpos dp lp hz H _ γ ri de sp sg)
  obtain ⟨t,rt,tu,E⟩:=from_resolved_geometry (G.cut ru ub) (restrictChart ub H) hz
    (fun x=>show schur (restrictChart ub H).toChart γ lam z₀ x≠0 from reg x) sp
  exact ⟨t,rt,tu.trans ub,E⟩

#print axioms unique_physical_spectral_seed
end AdS4CFT3.Scalar.Thermal.Polar.Frequency
