import AdS4CFT3.TwistedFlavorHandleWindowBound
import AdS4CFT3.TwistedFlavorEscape
/-!
# Strict N^(3/2) growth on the selected four-charge ABJM orbit

Macroscopic radial tightness is a theorem for these very finite vacua.
It places (1−o(1))N colors in a fixed rescaled interval. Applying the
finite Gram-window pressure there produces a strictly positive lower
coefficient for the *original* selected genus-three handle, without
pointwise spacing, a microscopic density law, or ignoring the self
poles. It does not determine the exact coefficient or the full index.
-/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Real Finset Set Filter Chamber Chamber.Homotopy Independent Baryonic FlavorCertificate
open AdS4CFT3.Twisted.RadialPinning
open scoped Topology

def supportRadius (p:Region) (η:ℝ) (k:ℕ) : ℝ := chartRadius (sortedD p η) k

def selectedLowerRate (p:Region) (η:ℝ) (k:ℕ) : ℝ := chemicalPressure p/(2*supportRadius p η k)

theorem selected_lower_rate_pos {p:Region} {η:ℝ} {k:ℕ} (hp:0<p.α+p.β) :
    0<selectedLowerRate p η k :=
  div_pos (chemical_pressure_pos hp) (mul_pos (by norm_num) (chart_pos _ _))

def insideChart {n:ℕ} (w:Point n) (R:ℝ) : Finset (Fin n) := (outsideSet w R)ᶜ

theorem inside_physical {n:ℕ} (hn:0<n) (w:Point n) (R:ℝ) {i:Fin n} (hi:i∈insideChart w R) :
    rpart w i∈Icc (-R*Real.sqrt n) (-R*Real.sqrt n+2*R*Real.sqrt n) := by
  have gn : 0<Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have h:position w i∈Icc (-R) R := by
    simpa [insideChart,outsideSet] using hi
  have lo: -R≤ -rpart w i/Real.sqrt n := h.1
  have up: -rpart w i/Real.sqrt n≤R := h.2
  obtain ⟨a,b⟩:=And.intro ((le_div_iff₀ gn).mp lo) ((div_le_iff₀ gn).mp up)
  exact ⟨by linarith,by linarith⟩

theorem in_fraction {k:ℕ} (hk:0<k) {p:Region} {η:ℝ} (hη:Independent.allowed p η)
    (w:(n:ℕ)→Point n) (S:∀ n,State p (levelTime k hk) η (w n)) :
    Tendsto (fun n=>((insideChart (w n) (supportRadius p η k)).card:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
  let R:=supportRadius p η k
  have lim:=outside_vanish hk hη w S
  have F : Tendsto (fun n:ℕ=>1-((outsideSet (w n) R).card:ℝ)/(n:ℝ)) atTop (𝓝 1) := by
    simpa only [R,supportRadius,sub_zero] using ((tendsto_const_nhds (x:=(1:ℝ))).sub lim)
  apply F.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have n0:(n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have H:((outsideSet (w n) R)ᶜ.card:ℝ)+((outsideSet (w n) R).card:ℝ)=n := by
    exact_mod_cast ((outsideSet (w n) R).card_compl_add_card.trans (Fintype.card_fin n))
  change 1-_ / (n:ℝ)=((outsideSet (w n) R)ᶜ.card:ℝ)/n
  field_simp;linarith only [H]

theorem rescale_window {P J R a:ℝ} (R0:0≤R) (ap:0<a) :
    P*((J/a^2)^2/(2*R+1/a)-1/a)=P*(J^2/(2*R*a+1)-a^2)/(a^2*a) := by
  have d0:0<2*R+1/a := by positivity
  have d1:0<2*R*a+1 := by positivity
  field_simp

theorem scaled_window_pressure {n k:ℕ} {p:Region} {η:ℝ} {w:Point n} (hn:0<n) (hk:0<k)
    (hp:0<p.α+p.β) (S:State p (levelTime k hk) η w) (R:ℝ) (R0:0≤R) :
    chemicalPressure p*((((insideChart w R).card:ℝ)/n)^2/(2*R+1/Real.sqrt n)-1/Real.sqrt n)
      ≤diskPairSum p w/sizeScale n := by
  let a:=Real.sqrt n
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have ap:0<a := Real.sqrt_pos.mpr np
  have E:=finite_pressure_window hk hp S (insideChart w R) (show 0≤2*R*a by positivity)
    (fun i h=>inside_physical hn w R h)
  have bound:=div_le_div_of_nonneg_right E (scale_pos hn).le
  apply le_trans (le_of_eq _) bound
  dsimp only [sizeScale]
  have eq : a^2=(n:ℝ) := Real.sq_sqrt np.le
  change chemicalPressure p*((((insideChart w R).card:ℝ)/(n:ℝ))^2/(2*R+1/a)-1/a)=
    chemicalPressure p*(((insideChart w R).card:ℝ)^2/(2*R*a+1)-(n:ℝ))/((n:ℝ)*a)
  rw [←eq]
  exact rescale_window R0 ap

theorem genuine_selected_handle_lower_rate {k:ℕ} (hk:0<k) {p:Region} {η:ℝ}
    (ha:0<p.α) (hb:0<p.β) (hη:Independent.allowed p η)
    (w:(n:ℕ)→Point n) (S:∀ n,State p (levelTime k hk) η (w n))
    {c:ℝ} (hc:c<selectedLowerRate p η k) :
    ∀ᶠ n:ℕ in atTop,c<Real.log ‖physicalHandle k p η (w n)‖/sizeScale n := by
  let R:=supportRadius p η k
  let P:=chemicalPressure p
  let I:=fun n:ℕ=>((insideChart (w n) R).card:ℝ)/(n:ℝ)
  let F:=fun n:ℕ=>P*((I n)^2/(2*R+1/Real.sqrt n)-1/Real.sqrt n)
  let E:=fun n:ℕ=>(Real.log ‖physicalHandle k p η (w n)‖-
      (absoluteSelfForce p (w n)+diskPairSum p (w n)))/sizeScale n
  have rp:0<R := chart_pos _ _
  have den:(2*R:ℝ)≠0 := by positivity
  have iLim:Tendsto I atTop (𝓝 1) := in_fraction hk hη w S
  have zLim:=const_root_decay 1
  have dLim := ((tendsto_const_nhds (x:=2*R)).add zLim)
  rw [add_zero] at dLim
  have fLim:Tendsto F atTop (𝓝 (selectedLowerRate p η k)) := by
    simpa [F,selectedLowerRate,R,P,div_eq_mul_inv] using (((iLim.pow 2).div dLim den).sub zLim).const_mul P
  have eLim:Tendsto E atTop (𝓝 0) := genuine_short_handle_law hk ha hb hη w S
  have l:=eLim.add fLim
  rw [zero_add] at l
  filter_upwards [l.eventually_const_lt hc,eventually_gt_atTop (0:ℕ)] with n less hn
  have bd:F n≤diskPairSum p (w n)/sizeScale n := scaled_window_pressure hn hk (add_pos ha hb) (S n) R rp.le
  have abs0:0≤absoluteSelfForce p (w n) := sum_nonneg (fun i _=>abs_nonneg _)
  have extra:=div_nonneg abs0 (scale_pos hn).le
  have ee:E n+absoluteSelfForce p (w n)/sizeScale n+diskPairSum p (w n)/sizeScale n =
      Real.log ‖physicalHandle k p η (w n)‖/sizeScale n := by dsimp [E];ring
  linarith only [less,bd,extra,ee]

#print axioms genuine_selected_handle_lower_rate
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
