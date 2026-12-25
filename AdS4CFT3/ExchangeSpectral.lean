import AdS4CFT3.Dictionary
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Positive spectral dressing representation of the quartic exchange
The radial half-line sine-transform convention has weight 2/π. We prove
its ordinary Euclidean momentum integral equals the sourced KG answer,
including equal A,B,C, rather than assuming a formal spectral expansion.
Compare the representation in arXiv:2606.05289, eq. 1 (measure constants
are convention dependent). -/

namespace AdS4CFT3.ExchangeSpectral
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

def lor (a p : ℝ) : ℝ := (p^2+a^2)⁻¹
def atten (b p : ℝ) : ℝ := p^2*lor b p

private theorem pos_den {a : ℝ} (ha : 0<a) (p : ℝ) : 0<p^2+a^2 := by positivity

private theorem lor_scaled {a : ℝ} (ha : 0<a) (p : ℝ) :
    lor a p=(a⁻¹)^2*(1+(a⁻¹*p)^2)⁻¹ := by
  have hD := (pos_den ha p).ne'
  have hE : 0<1+(a⁻¹*p)^2 := by positivity
  unfold lor; field_simp [ha.ne',hE.ne']; ring

private theorem lor_int {a : ℝ} (ha : 0<a) : IntegrableOn (lor a) (Ioi (0:ℝ)) := by
  have h := (integrable_inv_one_add_mul_sq (inv_ne_zero ha.ne')).const_mul ((a⁻¹)^2)
  have he : lor a=fun p => (a⁻¹)^2*(1+(a⁻¹*p)^2)⁻¹ := funext (lor_scaled ha)
  rw [he]; exact h.integrableOn

private theorem lor_eval {a : ℝ} (ha : 0<a) : (∫ p in Ioi (0:ℝ),lor a p)=Real.pi/(2*a) := by
  simp_rw [lor_scaled ha]
  rw [integral_const_mul,integral_comp_mul_left_Ioi (fun p : ℝ => (1+p^2)⁻¹) 0 (inv_pos.mpr ha)]
  simp only [inv_inv,mul_zero,integral_Ioi_inv_one_add_sq,Real.arctan_zero,sub_zero,smul_eq_mul]
  field_simp

private theorem atten_bound {b : ℝ} (hb : 0<b) (p : ℝ) : 0≤atten b p ∧ atten b p≤1 := by
  unfold atten lor; rw [←div_eq_mul_inv]
  exact ⟨div_nonneg (sq_nonneg _) (pos_den hb p).le,(div_le_one (pos_den hb p)).mpr (by nlinarith [sq_nonneg b])⟩

private theorem atten_meas (b : ℝ) : Measurable (atten b) := by unfold atten lor; fun_prop

private theorem weighted_int {w : ℝ→ℝ} (hw : IntegrableOn w (Ioi (0:ℝ))) {b : ℝ} (hb : 0<b) :
    IntegrableOn (fun p => w p*atten b p) (Ioi (0:ℝ)) := by
  apply hw.norm.mono' (hw.aestronglyMeasurable.mul (atten_meas b).aestronglyMeasurable)
  filter_upwards with p
  change ‖w p*atten b p‖ ≤ ‖w p‖
  rw [norm_mul,Real.norm_eq_abs (atten b p),abs_of_nonneg (atten_bound hb p).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (atten_bound hb p).2

private theorem weighted_cont {w : ℝ→ℝ} (hw : IntegrableOn w (Ioi (0:ℝ))) {b : ℝ} (hb : 0<b) :
    ContinuousAt (fun t => ∫ p in Ioi (0:ℝ),w p*atten t p) b := by
  apply continuousAt_of_dominated (bound:=fun p => ‖w p‖)
  · exact Eventually.of_forall (fun t => hw.aestronglyMeasurable.mul (atten_meas t).aestronglyMeasurable)
  · filter_upwards [Ioi_mem_nhds hb] with t ht
    filter_upwards with p
    rw [norm_mul,Real.norm_eq_abs (atten t p),abs_of_nonneg (atten_bound ht p).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (atten_bound ht p).2
  · exact hw.norm
  · filter_upwards with p
    unfold atten lor
    fun_prop (disch := exact (pos_den hb p).ne')

private theorem sq_diff_ne {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : a≠b) : b^2-a^2≠0 := by
  rw [sq_sub_sq]; exact mul_ne_zero (add_pos hb ha).ne' (sub_ne_zero.mpr h.symm)

private theorem pair_off {a b : ℝ} (ha : 0<a) (hb : 0<b) (h : a≠b) :
    (∫ p in Ioi (0:ℝ),lor a p*atten b p)=Real.pi/(2*(a+b)) := by
  have hD := sq_diff_ne ha hb h
  calc
    _ = ∫ p in Ioi (0:ℝ),(b^2*lor b p-a^2*lor a p)/(b^2-a^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro p _
      dsimp only
      unfold atten lor
      field_simp [(pos_den ha p).ne',(pos_den hb p).ne']; ring
    _ = _ := by
      rw [integral_div,integral_sub ((lor_int hb).const_mul _) ((lor_int ha).const_mul _),
        integral_const_mul,integral_const_mul,lor_eval ha,lor_eval hb]
      field_simp [ha.ne',hb.ne',(add_pos ha hb).ne']; ring

/-- Two resolvents with the radial sine momentum factors. Coincidences
are covered by a proved dominated-limit argument. -/
private theorem pair_eval {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (∫ p in Ioi (0:ℝ),lor a p*atten b p)=Real.pi/(2*(a+b)) := by
  by_cases h : a=b
  · subst b
    have hF : ContinuousAt (fun t => Real.pi/(2*(a+t))) a := by
      fun_prop (disch := positivity)
    apply tendsto_nhds_unique ((weighted_cont (lor_int ha) ha).continuousWithinAt (s:=Ioi a) |>.tendsto)
    apply hF.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (pair_off ha (ha.trans ht) (show a<t from ht).ne).symm
  · exact pair_off ha hb h

private theorem two_lor_int {a c : ℝ} (ha : 0<a) (hc : 0<c) :
    IntegrableOn (fun p => lor a p*lor c p) (Ioi (0:ℝ)) := by
  have hm : Measurable (fun p => lor a p*lor c p) := by unfold lor; fun_prop
  apply ((lor_int ha).const_mul ((c^2)⁻¹)).mono' hm.aestronglyMeasurable
  filter_upwards with p
  have hB : lor c p≤ (c^2)⁻¹ := by
    unfold lor; apply inv_anti₀ (sq_pos_of_pos hc); linarith [sq_nonneg p]
  have ha' : 0≤lor a p := (inv_pos.mpr (pos_den ha p)).le
  have hc' : 0≤lor c p := (inv_pos.mpr (pos_den hc p)).le
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg ha' hc')]
  rw [mul_comm ((c^2)⁻¹)]; exact mul_le_mul_of_nonneg_left hB ha'

/-- Sine-momentum density and the internal positive resolvent. -/
def spectral (a b c p : ℝ) : ℝ := (lor a p*lor c p)*atten b p

private theorem triple_off {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) (h : b≠c) :
    (∫ p in Ioi (0:ℝ),spectral a b c p)=Real.pi/(2*(a+b)*(a+c)*(b+c)) := by
  have hD := sq_diff_ne hb hc h
  calc
    _ = ∫ p in Ioi (0:ℝ),(lor a p*atten b p-lor a p*atten c p)/(c^2-b^2) := by
      apply setIntegral_congr_fun measurableSet_Ioi; intro p _
      dsimp only; unfold spectral atten lor
      field_simp [(pos_den ha p).ne',(pos_den hb p).ne',(pos_den hc p).ne']; ring
    _ = _ := by
      rw [integral_div,integral_sub (weighted_int (lor_int ha) hb) (weighted_int (lor_int ha) hc),
        pair_eval ha hb,pair_eval ha hc]
      field_simp [(add_pos ha hb).ne',(add_pos ha hc).ne',(add_pos hb hc).ne']; ring

/-- Positive spectral representation of the Euclidean exchange for all
positive A,B,C, including total or partial coincidences. -/
theorem spectral_integral {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    IntegrableOn (spectral a b c) (Ioi (0:ℝ)) ∧
    (∫ p in Ioi (0:ℝ),spectral a b c p)=Real.pi/(2*(a+b)*(a+c)*(b+c)) := by
  refine ⟨weighted_int (two_lor_int ha hc) hb,?_⟩
  by_cases h : b=c
  · subst c
    have hF : ContinuousAt (fun t => Real.pi/(2*(a+t)*(a+b)*(t+b))) b := by
      fun_prop (disch := positivity)
    apply tendsto_nhds_unique ((weighted_cont (two_lor_int ha hb) hb).continuousWithinAt (s:=Ioi b) |>.tendsto)
    apply hF.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (triple_off ha (hb.trans ht) hb (show b<t from ht).ne').symm
  · exact triple_off ha hb hc h

/-- Independent agreement of the spectral integral and the actual
Dirichlet KG solution with decay in the interior, not a formal
analytic-continuation identity. -/
theorem spectral_eq_radial {a b c : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0<c)
    {u : ℝ→ℝ} (hu : Dictionary.IsChannelResponse c b u) :
    (2/Real.pi)*(∫ p in Ioi (0:ℝ),p^2/((p^2+a^2)*(p^2+b^2)*(p^2+c^2)))=
    ∫ z in Ioi (0:ℝ),Scalar.profile a z*u z := by
  have he (p : ℝ) : p^2/((p^2+a^2)*(p^2+b^2)*(p^2+c^2))=spectral a b c p := by
    unfold spectral atten lor; rw [div_eq_mul_inv]; simp only [mul_inv_rev]; ring
  simp_rw [he]
  rw [(spectral_integral ha hb hc).2,Dictionary.stripped_channel_exchange ha hb hc hu]
  field_simp [Real.pi_ne_zero,(add_pos ha hb).ne',(add_pos ha hc).ne',(add_pos hb hc).ne']

/-- Moments of the positive Stieltjes transform; x is internal squared
momentum, not a scalar mass or boundary scaling dimension. -/
def moment (w : ℝ→ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∫ p in Ioi (0:ℝ), w p*((p^2+x)⁻¹)^n

private theorem mom_bound {x t : ℝ} (hx : 0<x) (ht : x≤t) (p : ℝ) (n : ℕ) :
    0≤((p^2+t)⁻¹)^n ∧ ((p^2+t)⁻¹)^n≤(x⁻¹)^n := by
  have hD : 0<p^2+t := by nlinarith [sq_nonneg p]
  exact ⟨pow_nonneg (inv_pos.mpr hD).le _,pow_le_pow_left₀ (inv_pos.mpr hD).le
    (inv_anti₀ hx (by linarith [sq_nonneg p])) n⟩

private theorem mom_int {w : ℝ→ℝ} (hw : IntegrableOn w (Ioi (0:ℝ))) (n : ℕ) {x : ℝ} (hx : 0<x) :
    IntegrableOn (fun p => w p*((p^2+x)⁻¹)^n) (Ioi (0:ℝ)) := by
  have hm : Measurable (fun p : ℝ => ((p^2+x)⁻¹)^n) := by fun_prop
  apply (hw.norm.mul_const ((x⁻¹)^n)).mono' (hw.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  filter_upwards with p
  change ‖w p*((p^2+x)⁻¹)^n‖ ≤ ‖w p‖*(x⁻¹)^n
  rw [norm_mul,Real.norm_eq_abs (((p^2+x)⁻¹)^n),abs_of_nonneg (mom_bound hx le_rfl p n).1]
  exact mul_le_mul_of_nonneg_left (mom_bound hx le_rfl p n).2 (norm_nonneg _)

private theorem pow_jet (p : ℝ) {x : ℝ} (hx : 0<x) (n : ℕ) :
    HasDerivAt (fun t : ℝ => ((p^2+t)⁻¹)^n) (-(n:ℝ)*((p^2+x)⁻¹)^(n+1)) x := by
  have hD : 0<p^2+x := by positivity
  have h1 : HasDerivAt (fun t : ℝ => (p^2+t)⁻¹) (-((p^2+x)⁻¹)^2) x := by
    simpa only [Pi.inv_def, inv_pow, id_eq, div_eq_mul_inv, neg_one_mul] using (((hasDerivAt_id x).const_add (p^2)).inv hD.ne')
  induction n with
  | zero => simpa using hasDerivAt_const x (1:ℝ)
  | succ n ih =>
    have h := ih.fun_mul h1
    convert h using 1
    · funext t; exact pow_succ _ _
    · push_cast; simp only [pow_succ]; ring

/-- The exact derivative under the spectral integral. Uniform local
domination supplies both integrability and all parameter derivatives. -/
theorem moment_jet {w : ℝ→ℝ} (hw : IntegrableOn w (Ioi (0:ℝ))) (n : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (moment w n) (-(n:ℝ)*moment w (n+1) x) x := by
  let F := fun t p : ℝ => w p*((p^2+t)⁻¹)^n
  let D := fun t p : ℝ => -(n:ℝ)*(w p*((p^2+t)⁻¹)^(n+1))
  let K := (n:ℝ)*((x/2)⁻¹)^(n+1)
  have hhalf : 0<x/2 := by linarith
  have dm (t : ℝ) (k : ℕ) : Measurable (fun p : ℝ => ((p^2+t)⁻¹)^k) := by fun_prop
  have hf : ∀ᶠ t in 𝓝 x,AEStronglyMeasurable (F t) (volume.restrict (Ioi (0:ℝ))) :=
    Eventually.of_forall fun t => hw.aestronglyMeasurable.mul (dm t n).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (D x) (volume.restrict (Ioi (0:ℝ))) :=
    (hw.aestronglyMeasurable.mul (dm x (n+1)).aestronglyMeasurable).const_mul _
  have hbound : ∀ᵐ p ∂volume.restrict (Ioi (0:ℝ)), ∀ t∈Ioi (x/2),‖D t p‖≤K*‖w p‖ := by
    filter_upwards with p
    intro t ht
    have hp := mom_bound hhalf (show x/2<t from ht).le p (n+1)
    simp only [D,norm_mul,Real.norm_eq_abs (-(n:ℝ)),abs_neg,abs_of_nonneg (show 0≤(n:ℝ) by positivity),
      Real.norm_eq_abs (((p^2+t)⁻¹)^(n+1)),abs_of_nonneg hp.1]
    calc
      _ ≤ (n:ℝ)*(‖w p‖*((x/2)⁻¹)^(n+1)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp.2 (norm_nonneg _)) (Nat.cast_nonneg n)
      _ = _ := by dsimp [K]; ring
  have hder : ∀ᵐ p ∂volume.restrict (Ioi (0:ℝ)),∀ t∈Ioi (x/2),HasDerivAt (fun y => F y p) (D t p) t := by
    filter_upwards with p
    intro t ht
    apply ((pow_jet p (hhalf.trans ht) n).const_mul (w p)).congr_deriv
    dsimp only [D]; ring
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=D)
    (Ioi_mem_nhds (show x/2<x by linarith)) hf (mom_int hw n hx) hDm hbound (hw.norm.const_mul K) hder).2
  apply h.congr_deriv
  change (∫ p in Ioi (0:ℝ),-(n:ℝ)*(w p*((p^2+x)⁻¹)^(n+1)))=_
  rw [integral_const_mul]; rfl

/-- Every ordinary iterated derivative of the Stieltjes transform as a
spectral integral against one fixed, source-determined weight. -/
theorem stieltjes_derivatives {w : ℝ→ℝ} (hw : IntegrableOn w (Ioi (0:ℝ))) (n : ℕ)
    {x : ℝ} (hx : 0<x) : iteratedDeriv n (moment w 1) x =
    (-1:ℝ)^n*(n.factorial:ℝ)*moment w (n+1) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : iteratedDeriv n (moment w 1) =ᶠ[𝓝 x]
        (fun t => (-1:ℝ)^n*(n.factorial:ℝ)*moment w (n+1) t) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht; exact ih ht
    have h := (moment_jet hw (n+1) hx).const_mul ((-1:ℝ)^n*(n.factorial:ℝ))
    rw [iteratedDeriv_succ,he.deriv_eq,h.deriv,Nat.factorial_succ,pow_succ]
    push_cast; ring

private theorem mom_pos {w : ℝ→ℝ} (hw : IntegrableOn w (Ioi (0:ℝ)))
    (hpos : ∀ p, 0<p→0<w p) (n : ℕ) {x : ℝ} (hx : 0<x) : 0<moment w n x := by
  have h (p : ℝ) (hp : 0<p) : 0<w p*((p^2+x)⁻¹)^n :=
    mul_pos (hpos _ hp) (pow_pos (inv_pos.mpr (by positivity)) _)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] fun p => w p*((p^2+x)⁻¹)^n := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp; exact (h p hp).le
  unfold moment
  rw [setIntegral_pos_iff_support_of_nonneg_ae hn (mom_int hw n hx),
    inter_eq_right.mpr (show Ioi (0:ℝ) ⊆ Function.support (fun p => w p*((p^2+x)⁻¹)^n) from
      fun p hp => (h p hp).ne')]
  simp

/-- Positive spectral measure density before inserting the internal
resolvent (p²+x)⁻¹, x=C². -/
def density (a b p : ℝ) : ℝ := (2/Real.pi)*(lor a p*atten b p)

/-- Full hierarchy of *strict* alternating derivative inequalities in
the positive squared channel variable x=C². This is Euclidean spectral
positivity for this stripped tree diagram, not positivity of a CFT as a
whole. -/
theorem completely_monotone {a b : ℝ} (ha : 0<a) (hb : 0<b) (n : ℕ) {x : ℝ} (hx : 0<x) :
    0<(-1:ℝ)^n*iteratedDeriv n
      (fun y : ℝ => 1/((a+b)*(a+Real.sqrt y)*(b+Real.sqrt y))) x := by
  have hw : IntegrableOn (density a b) (Ioi (0:ℝ)) :=
    (weighted_int (lor_int ha) hb).const_mul _
  have hp (p : ℝ) (hpos : 0<p) : 0<density a b p := by
    unfold density atten lor; positivity
  have he : (fun y : ℝ => 1/((a+b)*(a+Real.sqrt y)*(b+Real.sqrt y))) =ᶠ[𝓝 x] moment (density a b) 1 := by
    filter_upwards [Ioi_mem_nhds hx] with t ht
    have hS := (spectral_integral ha hb (Real.sqrt_pos.mpr ht)).2
    have hfun (p : ℝ) : (density a b p)*((p^2+t)⁻¹)^1=(2/Real.pi)*spectral a b (Real.sqrt t) p := by
      unfold density spectral atten lor; rw [Real.sq_sqrt (show 0<t from ht).le]; ring
    unfold moment
    simp_rw [hfun]
    rw [integral_const_mul,hS]
    have h1 := add_pos ha (Real.sqrt_pos.mpr ht)
    have h2 := add_pos hb (Real.sqrt_pos.mpr ht)
    field_simp [Real.pi_ne_zero,h1.ne',h2.ne',(add_pos ha hb).ne']
  rw [(he.iteratedDeriv n).eq_of_nhds,stieltjes_derivatives hw n hx]
  have hsign : (-1:ℝ)^n*(-1)^n=1 := by rw [←mul_pow]; norm_num
  rw [show (-1:ℝ)^n*((-1)^n*(n.factorial:ℝ)*moment (density a b) (n+1) x) =
    ((-1)^n*(-1)^n)*((n.factorial:ℝ)*moment (density a b) (n+1) x) by ring,hsign,one_mul]
  exact mul_pos (by exact_mod_cast n.factorial_pos) (mom_pos hw hp (n+1) hx)

#print axioms spectral_eq_radial
#print axioms completely_monotone
end
end AdS4CFT3.ExchangeSpectral
