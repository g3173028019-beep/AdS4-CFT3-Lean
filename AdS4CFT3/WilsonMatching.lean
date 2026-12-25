import AdS4CFT3.WilsonM2
import AdS4CFT3.WilsonKK
import AdS4CFT3.WilsonAiry
/-! # Wilson circular-loop comparison, with the standard localization input visible
The perturbative all-orders ABJM Airy formula is the boundary quantity here.
Nonperturbative completion and inserting the Wilson superconnection into the
QFT path integral are not consequences of the matrix-free-energy theorem.
The comparison computes the classical exponent and the first *absolute*
k-dependent prefactor independently, on their common domain k>2. -/
noncomputable section
namespace AdS4CFT3.Wilson
open AdS4CFT3.Gravity Filter
open scoped Topology
def airyScale (k:ℝ):ℝ:=(Real.pi^2*k/2)^(1/3:ℝ)
def baseShift (k:ℝ):ℝ:=k/24+1/(3*k)
def windingShift (k:ℝ):ℝ:=2/k
def pertWilson (k x:ℝ):ℝ:=loopFactor k*
  (airy (airyScale k*(x-(baseShift k+windingShift k)))/airy (airyScale k*(x-baseShift k)))
theorem airy_slope {k:ℝ}(hk:0<k):
    airyScale k*Real.sqrt (airyScale k)*windingShift k=Real.pi*Real.sqrt (2/k) := by
  have hq:0<Real.pi^2*k/2:=by positivity
  have hs:0<airyScale k:=Real.rpow_pos_of_pos hq _
  have h3:(airyScale k)^3=Real.pi^2*k/2 := by
    unfold airyScale;rw [←Real.rpow_mul_natCast hq.le _ 3];norm_num
  apply (sq_eq_sq₀ (mul_nonneg (mul_nonneg hs.le (Real.sqrt_nonneg _)) (div_nonneg (by norm_num) hk.le))
    (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt (by positivity : 0≤2/k)]
  field_simp [hk.ne'];nlinarith only [h3]

theorem localized_airy_limit {k:ℝ}(hk:2<k):
    Tendsto (fun x:ℝ=>pertWilson k x/Real.exp (Real.pi*Real.sqrt (2/k)*Real.sqrt x))
      atTop (𝓝 (loopFactor k)) := by
  have hk0:0<k:=by linarith
  have hc:0<airyScale k:=Real.rpow_pos_of_pos (by positivity) _
  have hh:=airy_shift_ratio hc (baseShift k) (baseShift k+windingShift k)
  rw [add_sub_cancel_left,airy_slope hk0] at hh
  simpa [pertWilson,mul_div_assoc] using hh.const_mul (loopFactor k)

/-- No formula for the nonperturbative Wilson observable is smuggled in:
this is the named, standard physics interface supplying relative accuracy of
the localized Airy resummation at fixed k. -/
structure WilsonLocalization (k:ℕ)(W:ℕ→ℝ):Prop where
  airy_relative:Tendsto (fun N:ℕ=>W N/pertWilson k N) atTop (𝓝 1)
theorem full_wilson_limit {k:ℕ}(hk:2<k){W:ℕ→ℝ}(loc:WilsonLocalization k W):
    Tendsto (fun N:ℕ=>W N/Real.exp (Real.pi*Real.sqrt (2/(k:ℝ))*Real.sqrt N)) atTop (𝓝 (loopFactor k)) := by
  have ha:=((localized_airy_limit (show 2<(k:ℝ) by exact_mod_cast hk)).comp tendsto_natCast_atTop_atTop)
  have hp:∀ᶠ N:ℕ in atTop,pertWilson k N≠0:=by
    filter_upwards [ha.eventually_ne ((loop_positive (show 2<(k:ℝ) by exact_mod_cast hk)).ne')] with n hn
    exact fun H=>hn (by show pertWilson k n/_=0;rw [H,zero_div])
  have h:=(loc.airy_relative.mul ha)
  rw [one_mul] at h
  apply h.congr';filter_upwards [hp] with n hn
  change W n/pertWilson k n*(pertWilson k n/_)=W n/_
  field_simp [hn]
/-- Classical gravity side uses only flux quantization, wrapped geometry, and
the standard membrane tension. The two independent computations give W/e^{-Scl}
→Z₁. All regularity assumptions may be merely eventual in N. -/
theorem wilson_m2_match {k:ℕ}(hk:2<k){W:ℕ→ℝ}(loc:WilsonLocalization k W)
    (p:SevenSphere){ell a eps:ℝ}(hl:0<ell)(he:0<eps)(hea:eps≤a)(R:ℕ→ℝ)
    (hflux:∀ᶠ N:ℕ in atTop,0<R N ∧ (6/R N)*((R N)^7*unitLensVolume k)=(2*Real.pi*ell)^6*N):
    Tendsto (fun N:ℕ=>W N/Real.exp (-(m2Cut p (R N) ell a eps k-perimeterCT (R N) ell a eps k)))
      atTop (𝓝 (loopFactor k)) := by
  apply (full_wilson_limit hk loc).congr'
  filter_upwards [hflux] with N hN
  rw [m2_action p (Nat.zero_lt_of_lt hk) hN.1 hl he hea hN.2,neg_mul,neg_neg,
    show Real.sqrt (2*(N:ℝ)/k)=Real.sqrt (2/(k:ℝ))*Real.sqrt N by
      rw [←Real.sqrt_mul (by positivity:0≤2/(k:ℝ))];congr 1;ring,mul_assoc]
#print axioms localized_airy_limit
#print axioms wilson_m2_match
end AdS4CFT3.Wilson
