import AdS4CFT3.MixedDictionary
/-! # Exact exposed charge and the microcanonical Legendre functional
The speed-normalized pressure is strictly exposed at an interior tilt
for every finite coordinate charge, including arbitrarily large ones. -/
noncomputable section
namespace AdS4CFT3.MassGas.LDP
open AdS4CFT3.MassGas Real Set Filter
open scoped Topology
def amp (k:ℕ) (m:ℝ):=π/3*sqrt (2*(k:ℝ))*sqrt (1+m^2)
def B (r w:ℝ):= -r*sqrt (1-w^2)
def flux (r w:ℝ):=r*w/sqrt (1-w^2)
def rad (r x:ℝ):=sqrt (r^2+x^2)
def I (r x:ℝ):=rad r x-r
def η (r x:ℝ):=x/rad r x
lemma amp_pos {k:ℕ} (hk:0<k) (m:ℝ):0<amp k m:=by unfold amp;positivity
lemma rad_pos {r:ℝ} (hr:0<r) (x:ℝ):0<rad r x:=by unfold rad;positivity
lemma rad_sq (r x:ℝ):rad r x^2=r^2+x^2:=by unfold rad;rw [sq_sqrt (by positivity)]
lemma B_deriv (r:ℝ) {w:ℝ} (hw:|w|<1):HasDerivAt (B r) (flux r w) w:=by
  have hg:0<1-w^2:=(Tilt.slopes hw).2.2
  apply (((((hasDerivAt_id' w).fun_pow 2).const_sub 1).sqrt hg.ne').const_mul (-r)).congr_deriv
  unfold flux;dsimp;field_simp <;> ring
lemma strip_eta {r:ℝ} (hr:0<r) (x:ℝ):|η r x|<1:=by
  have hp:=rad_pos hr x;have h:=rad_sq r x
  unfold η;rw [abs_div,abs_of_pos hp,div_lt_one hp]
  nlinarith [sq_abs x,sq_pos_of_pos hr,abs_nonneg x]
lemma sqrt_eta {r:ℝ} (hr:0<r) (x:ℝ):sqrt (1-(η r x)^2)=r/rad r x:=by
  have hp:=rad_pos hr x;have hl:=Tilt.slopes (strip_eta hr x)
  have hg:0<1-(η r x)^2:=hl.2.2
  apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg hr.le hp.le)).mp
  rw [sq_sqrt hg.le];unfold η;field_simp;linear_combination rad_sq r x
lemma exposed {r:ℝ} (hr:0<r) (x:ℝ):
    flux r (η r x)=x ∧ (η r x)*x-(B r (η r x)-B r 0)=I r x:=by
  have hp:=rad_pos hr x
  simp only [flux,B,sqrt_eta hr,zero_pow (by decide:2≠0),sub_zero,sqrt_one,mul_one]
  unfold η I;constructor
  · field_simp
  · field_simp;linear_combination -(rad_sq r x)
lemma support {r w:ℝ} (hr:0<r) (hw:|w|<1) (x:ℝ):
    w*x-(B r w-B r 0)≤I r x:=by
  have h0:0<1-w^2:=(Tilt.slopes hw).2.2
  have hg:=sq_sqrt h0.le;have hd:=rad_sq r x;have hp:=rad_pos hr x
  let b:=sqrt (1-w^2)
  have hc:(w*x+r*b)^2+(x*b-r*w)^2=(rad r x)^2:=by
    dsimp [b];linear_combination (r^2+x^2)*hg-hd
  have hh:w*x+r*b≤rad r x:=by nlinarith only [sq_nonneg (x*b-r*w),hc,hp]
  simp only [B,I,zero_pow (by decide:2≠0),sub_zero,sqrt_one,mul_one]
  change _≤rad r x-r;dsimp [b] at hh;linarith
theorem legendre {r:ℝ} (hr:0<r) (x:ℝ):IsGreatest
    ((fun w=>w*x-(B r w-B r 0)) '' Ioo (-1:ℝ) 1) (I r x):=by
  constructor
  · exact ⟨η r x,abs_lt.mp (strip_eta hr x),(exposed hr x).2⟩
  · rintro y ⟨w,hw,rfl⟩;exact support hr (abs_lt.mpr hw) x
end AdS4CFT3.MassGas.LDP
