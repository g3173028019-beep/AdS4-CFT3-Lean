import AdS4CFT3.KKProductEta
/-! Absolute convergence before cancelling opposite massive KK levels.
Includes the reusable full-lens unsigned power bound. -/
noncomputable section
namespace AdS4CFT3.KKProductAbsolute
open ChiralProductDirac KKChiralTrace KKProductEta LensDiracBasis LensUnsignedSeries RPSevenMellinSum
open scoped BigOperators

theorem internal (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hr:0<R) {p:ℝ} (hp:7<p):
    Summable (fun d:ℕ=>(sumN k t d:ℝ)*(R/mass d)^p):=by
  have h:=(RPSevenMellinSum.absolute hp).mul_left (2*R^p)
  apply h.of_nonneg_of_le (fun d=>mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (div_nonneg hr.le (mass_pos d).le) _))
  intro d
  have a:=LensDiracGrowth.bound k t d false;have b:=LensDiracGrowth.bound k t d true
  have z:sumN k t d≤2*(8*(d+6).choose 6):=by unfold sumN;omega
  have he:|coefficient d|=(8:ℝ)*(d+6).choose 6:=by unfold coefficient;rw [RPSevenDirac.standard];push_cast;simp [abs_mul,abs_pow]
  have hn:(sumN k t d:ℝ)≤2*|coefficient d|:=by rw [he];exact_mod_cast z
  rw [show R/mass d=R*(1/mass d) by ring,Real.mul_rpow hr.le (one_div_nonneg.mpr (mass_pos d).le)]
  calc
    _≤(2*|coefficient d|)*(R^p*(1/mass d)^p):=mul_le_mul_of_nonneg_right hn (mul_nonneg (Real.rpow_nonneg hr.le _) (Real.rpow_nonneg (one_div_nonneg.mpr (mass_pos _).le) _))
    _=_:=by ring

variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable (A:Core E)
def external (s:ℂ) (m:ℝ):ℝ:=∑i:Slot (E:=E),‖weight s (values A m i)‖
theorem shell_bound {s:ℂ} (hs:0≤s.re) {m:ℝ} (hm:m≠0):external A s m≤(Module.finrank ℂ E:ℝ)*(1/|m|)^s.re:=by
  calc
    _ ≤ ∑_i:Slot (E:=E),(1/|m|)^s.re:=by
      apply Finset.sum_le_sum;intro i _
      have g:=eigen_gap A m i
      have p:=abs_pos.mpr hm
      rw [norm_weight s (abs_pos.mp (p.trans_le g))]
      exact Real.rpow_le_rpow (one_div_nonneg.mpr (abs_nonneg _)) (one_div_le_one_div_of_le p g) hs
    _=_:=by simp [Slot]
def weighted (k:ℕ) [NeZero k] (t:ℤ) (R:ℝ) (s:ℂ) (d:ℕ):ℝ:=
  ∑b:Bool,(count k t (d,b):ℝ)*external A s (frequency R (d,b))
theorem absolute (k:ℕ) [NeZero k] (t:ℤ) {R:ℝ} (hr:0<R) {s:ℂ} (hs:7<s.re):Summable (weighted A k t R s):=by
  have H:=(internal k t hr hs).mul_left (Module.finrank ℂ E:ℝ)
  apply H.of_nonneg_of_le (fun d=>by unfold weighted external;positivity)
  intro d
  have b (q:Bool):external A s (frequency R (d,q))≤(Module.finrank ℂ E:ℝ)*(R/mass d)^s.re:=by
    have nz:frequency R (d,q)≠0:=by rw [←abs_ne_zero,LensDiracResolvent.abs_frequency hr];positivity
    have a:=shell_bound A (s:=s) (by linarith) nz
    rw [LensDiracResolvent.abs_frequency hr,←show mass d=(d:ℝ)+7/2 from rfl,one_div,inv_div] at a
    exact a
  unfold weighted;rw [Fintype.sum_bool];unfold sumN;push_cast
  calc
    _ ≤ (count k t (d,true):ℝ)*((Module.finrank ℂ E:ℝ)*(R/mass d)^s.re)+(count k t (d,false):ℝ)*((Module.finrank ℂ E:ℝ)*(R/mass d)^s.re):=
      add_le_add (mul_le_mul_of_nonneg_left (b true) (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left (b false) (Nat.cast_nonneg _))
    _ = _ :=by ring
end AdS4CFT3.KKProductAbsolute
#print axioms AdS4CFT3.KKProductAbsolute.absolute
