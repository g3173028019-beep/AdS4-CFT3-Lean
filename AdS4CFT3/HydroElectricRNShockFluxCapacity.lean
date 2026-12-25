import AdS4CFT3.HydroElectricRNFiniteLaboratoryFront

/-!
# An explicit open interval of admissible physical charge fluxes

For every finite subluminal compressive stress shock and every
chosen positive subextremal charge ceiling, the whole velocity path,
not only its end states, is tested against the available convective
capacity. All positive fluxes below its minimum have a full global
charged viscous profile. No reservoir-state choice or BVP existence
condition remains as an assumption.
-/
noncomputable section
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
open Real Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge

theorem positive_normalized {q:ℝ} (p:0<q) : 0<normalizedNumber q := by
  unfold normalizedNumber;positivity

theorem choose_lower_charge {hi j s:ℝ} (hp:0<hi) (jp:0<j) (sp:0<s) :
    ∃lo:ℝ,0<lo ∧ lo≤hi ∧ normalizedNumber lo≤j/s := by
  let c:=min (j/s) (normalizedNumber hi)/2
  have cp:0<c := half_pos (lt_min (div_pos jp sp) (positive_normalized hp))
  have low:c≤j/s := (half_le_self (le_of_lt (lt_min (div_pos jp sp) (positive_normalized hp)))).trans (min_le_left ..)
  have high:c≤normalizedNumber hi := (half_le_self (le_of_lt (lt_min (div_pos jp sp) (positive_normalized hp)))).trans (min_le_right ..)
  have nc:Continuous normalizedNumber := continuous_iff_continuousAt.mpr (fun _=>(normalized_deriv _).continuousAt)
  obtain ⟨lo,mem,e⟩:=intermediate_value_Icc hp.le nc.continuousOn (show c∈Icc (normalizedNumber 0) (normalizedNumber hi) from
    ⟨by simpa using cp.le,high⟩)
  have nn:lo≠0 := by intro z;rw [z,number_zero] at e;exact cp.ne e
  exact ⟨lo,lt_of_le_of_ne mem.1 nn.symm,mem.2,e ▸ low⟩

/-- The local capacity is a directly readable function of velocity:
the positive factor is r₀² γv and g(qMax) is the maximum permitted
dimensionless number density at that pressure. -/
theorem finite_flux_family {A B L R hi:ℝ} (ap:0<A) (rp:0<R) (rl:R<L) (lp:L<1)
    (l:stressAt A B L=0) (r:stressAt A B R=0) (hp:0<hi) (ad:hi^2<3) :
    ∃t∈Icc R L,let cap:=normalizedNumber hi*convectiveScale (pressureAt A B t) t
    0<cap ∧ (∀w∈Icc R L,cap≤normalizedNumber hi*convectiveScale (pressureAt A B w) w) ∧
    ∀j:ℝ,0<j→j<cap→∃lo>0,lo≤hi ∧ ∃qL∈Icc lo hi,∃qR∈Icc lo hi,∃v q:ℝ→ℝ,
      PhysicalFront A B L R lo hi j qL qR v q ∧ v 0=(L+R)/2 ∧ StrictAnti v := by
  let s:=fun w:ℝ=>convectiveScale (pressureAt A B w) w
  have pos:=Neutral.pressure_positive_closed ap rp rl lp l
  have ps (w:ℝ) (hw:w∈Icc R L):0<s w := (rate_positive (pos w hw) (rp.trans_le hw.1) (hw.2.trans_lt lp)).2
  have cs:ContinuousOn s (Icc R L) := fun w hw=>
    (reference_continuity (rp.trans_le hw.1) (hw.2.trans_lt lp) (pos w hw) 0).2.2.continuousWithinAt
  obtain ⟨t,mt,minS⟩:=isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr rl.le) cs
  obtain ⟨u,mu,maxS⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr rl.le) cs
  let M:=(hi+Real.sqrt 3)/2
  have hs:hi<Real.sqrt 3 := Real.lt_sqrt_of_sq_lt ad
  have hm:hi<M := by unfold M;linarith
  have ms:M<Real.sqrt 3 := by unfold M;linarith
  have hot:M^2<3 := (Real.lt_sqrt (hp.trans hm).le).mp ms
  refine ⟨t,mt,mul_pos (positive_normalized hp) (ps t mt),fun w hw=>mul_le_mul_of_nonneg_left (minS hw) (positive_normalized hp).le,?_⟩
  intro j jp small;obtain ⟨lo,loP,lh,low⟩:=choose_lower_charge hp jp (ps u mu)
  refine ⟨lo,loP,lh,charged_viscous_front ap rp rl lp l r loP lh hm hot ?_⟩
  intro w hw;change normalizedNumber lo≤j/s w ∧ j/s w≤normalizedNumber hi
  have lb:j/s u≤j/s w := div_le_div_of_nonneg_left jp.le (ps w hw) (maxS hw)
  exact ⟨low.trans lb,(div_le_iff₀ (ps w hw)).mpr
    (small.le.trans (mul_le_mul_of_nonneg_left (minS hw) (positive_normalized hp).le))⟩

end AdS4CFT3.Planar.Hydro.Spectral.NonlinearRN.Viscous.Steady.Charge
