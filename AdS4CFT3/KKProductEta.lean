import AdS4CFT3.KKChiralTrace
/-! Kaluza--Klein index-times-eta for a *finite-dimensional external
chiral Dirac spectral regulator* tensored with the full round lens.
The inner finite sum uses the genuine coupled matrix eigenvalues with
multiplicity, not a pre-paired ansatz. -/
noncomputable section
namespace AdS4CFT3.KKProductEta
open ChiralProductDirac KKChiralTrace LensDiracBasis LensDiracSpectrum RPSevenMellinSum
open scoped BigOperators
def weight (s:ℂ) (a:ℝ):ℂ:=
  (if 0<a then 1 else if a<0 then -1 else 0)*((1/|a|:ℝ):ℂ)^s
theorem odd (s:ℂ) (a:ℝ):weight s (-a)= -weight s a:=by
  rcases lt_trichotomy a 0 with h|rfl|h
  · simp [weight,h,neg_pos.mpr h,not_lt.mpr h.le]
  · simp [weight]
  · simp [weight,h,neg_lt_zero.mpr h,not_lt.mpr (neg_nonpos.mpr h.le)]
theorem norm_weight (s:ℂ) {a:ℝ} (ha:a≠0):‖weight s a‖=(1/|a|)^s.re:=by
  have pos:0<1/|a|:=one_div_pos.mpr (abs_pos.mpr ha)
  rcases lt_or_gt_of_ne ha with h|h
  · simp only [weight,if_neg (not_lt.mpr h.le),if_pos h,neg_one_mul,norm_neg,Complex.norm_cpow_eq_rpow_re_of_pos pos]
  · simp only [weight,if_pos h,one_mul,Complex.norm_cpow_eq_rpow_re_of_pos pos]

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A:Core E)
def shell (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ) (d:ℕ):ℂ:=
  (∑b:Bool,(count k t (d,b):ℂ)*∑i:Slot (E:=E),weight s (values A (frequency R (d,b)) i))
def eta (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ):ℂ:=(index A:ℂ)*LensEtaImages.eta k t R s

private theorem freq (d:ℕ) {R:ℝ} (h:0<R) (b:Bool):frequency R (d,b)≠0:=by
  rw [←abs_ne_zero,LensDiracResolvent.abs_frequency h];positivity
private theorem posweight (d:ℕ) {R:ℝ} (h:0<R) (s:ℂ):weight s (frequency R (d,false))=((R:ℂ)/(mass d:ℂ))^s:=by
  have p:0<frequency R (d,false):=div_pos (mass_pos d) h
  rw [weight,if_pos p,one_mul,abs_of_pos p]
  congr 1;change ((1/(mass d/R):ℝ):ℂ)=_;rw [one_div,inv_div];push_cast;rfl
private theorem negweight (d:ℕ) {R:ℝ} (h:0<R) (s:ℂ):weight s (frequency R (d,true))= -((R:ℂ)/(mass d:ℂ))^s:=by
  rw [show frequency R (d,true)= -frequency R (d,false) by simp [frequency,neg_div];ring,odd,posweight d h]

theorem per_shell (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) (s:ℂ) (d:ℕ):
    shell A k t R s d=(index A:ℂ)*LensEtaImages.actual k t R d*((R:ℂ)/(mass d:ℂ))^s:=by
  unfold shell;simp_rw [odd_trace A _ (freq d h _) _ (odd s)]
  rw [Fintype.sum_bool,negweight d h,posweight d h,LensEtaImages.actual,multiplicity k t R h.ne',multiplicity k t R h.ne'];ring

theorem dirichlet (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) {s:ℂ} (hs:7<s.re):HasSum
    (shell A k t R s) (eta A k t R s):=by
  have H:=(LensEtaImages.dirichlet k t h hs).mul_left (index A:ℂ)
  convert H using 1
  · funext d;rw [per_shell A k t h];ring
  · rfl

theorem zero (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):eta A k t R 0=(index A:ℂ)*(LensParityPhase.value k t:ℂ):=by
  rw [eta,LensParityPhase.real_eta]
theorem regular (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (h:0<R) {s:ℂ} (hs:-1<s.re):DifferentiableAt ℂ (eta A k t R) s:=
  (LensEtaImages.analytic k t h hs).const_mul _
theorem anomaly_power (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ):
    Complex.exp (-Complex.I*(Real.pi:ℂ)*eta A k t R 0/2)=(LensParityPhase.phase k t R)^(index A):=by
  rw [eta,LensParityPhase.phase,←Complex.exp_int_mul];congr 1;ring

end AdS4CFT3.KKProductEta
#print axioms AdS4CFT3.KKProductEta.dirichlet
#print axioms AdS4CFT3.KKProductEta.anomaly_power
