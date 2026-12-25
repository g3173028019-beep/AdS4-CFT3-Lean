import AdS4CFT3.MellinOddKKHalfSpinProjection
/-!
# The three actual k=1 odd-twist mixed crossed discontinuities

ACR 2207.11138v3, 3dnotebook2.nb: d040k1, d120k1, DDRR40040Anom.
These independent position-space cuts carry signs +,−,−. Divide only
by the common *positive* scale 2^(1/3)/(3^(2/3)π^(8/3)), k=1.
The final entry is the coefficient of log z and starts at U³, not U.
This module extracts the actual lightcone coefficient as a limit and
turns the literal polynomials into their finite half-power moments.
-/
namespace AdS4CFT3.MellinKOneOddMixedSources
open Real Filter Finset
open scoped Topology
open MellinOddKKHalfSpinProjection (polynomial)
noncomputable section

inductive Channel | plus | semishort | anomalous deriving DecidableEq

def order : Channel → ℕ | .plus => 1 | .semishort => 1 | .anomalous => 3
def degree : Channel → ℕ | .plus => 4 | .semishort => 5 | .anomalous => 6
def scale : Channel → ℚ | .plus => 16384 | .semishort => -8192 | .anomalous => -1536

def literal : Channel → ℝ → ℝ
  | .plus,v => 35+v*(665+v*(1827+8*v*(122+9*v)))
  | .semishort,v => 1155+v*(45325+v*(269899+4*v*(95199+2*v*(16127+848*v))))
  | .anomalous,v => 11025+v*(915075+v*(10760841+32*v*(993816+v*(856607+4*v*(49559+1907*v)))))

def monoms : (s:Channel) → Fin (degree s+1) → ℚ
  | .plus => ![35,805,4032,6765,3575]
  | .semishort => ![1155,51100,462749,1473993,1887380,832975]
  | .anomalous => ![11025,981225,15501591,84216726,196698931,204257625,77488125]

theorem polarization (s:Channel) {x:ℝ} (hx:0≤x) :
    (1+x)^(degree s)*literal s (x/(1+x))=polynomial (monoms s) x := by
  have nz:1+x≠0:=by positivity
  cases s with
  | plus =>
    change (1+x)^4*literal .plus (x/(1+x))=polynomial (d:=5) _ x
    unfold polynomial
    rw [Fin.sum_univ_five]
    norm_num [literal,monoms]
    field_simp [nz] <;> ring
  | semishort =>
    change (1+x)^5*literal .semishort (x/(1+x))=polynomial (d:=6) _ x
    unfold polynomial
    rw [Fin.sum_univ_six]
    norm_num [literal,monoms]
    field_simp [nz] <;> ring
  | anomalous =>
    change (1+x)^6*literal .anomalous (x/(1+x))=polynomial (d:=7) _ x
    unfold polynomial
    rw [Fin.sum_univ_seven]
    norm_num [literal,monoms]
    field_simp [nz] <;> ring

/-- The source is the literal incoming coefficient of the double
discontinuity; no known target value is used to define it. -/
def raw (s:Channel) (u v:ℝ) : ℝ :=
  9*(scale s:ℝ)*π*u^(order s)*sqrt v*literal s v/
    ((1-v)^(degree s+order s)*sqrt (1-v))

def slice (s:Channel) (t:ℝ) : ℝ :=
  9*(scale s:ℝ)*π*sqrt (1-t)*literal s (1-t)/(t^(degree s)*sqrt t)

@[fun_prop] theorem literal_cont (s:Channel) : Continuous (literal s) := by
  cases s <;> unfold literal <;> fun_prop

/-- Fixed physical 0<t=z̄<1, extract z or z³ at z=0. Approaching
from either side gives the same algebraic coefficient. -/
theorem lightcone (s:Channel) {t:ℝ} (ht:0<t) :
    Tendsto (fun z:ℝ=>raw s (z*t) ((1-z)*(1-t))/z^(order s))
      (𝓝[≠] 0) (𝓝 (slice s t)) := by
  let V (z:ℝ):=(1-z)*(1-t)
  let F (z:ℝ):=9*(scale s:ℝ)*π*t^(order s)*sqrt (V z)*literal s (V z)/
    ((1-V z)^(degree s+order s)*sqrt (1-V z))
  have zV:1-V 0=t:=by dsimp [V];ring
  have den:(1-V 0)^(degree s+order s)*sqrt (1-V 0)≠0:=by rw [zV];positivity
  have c:ContinuousAt F 0:=by unfold F V;fun_prop (disch:=exact den)
  have at0:F 0=slice s t:=by
    simp only [F,V,sub_zero,one_mul,sub_sub_cancel,slice,pow_add]
    field_simp [ht.ne',(sqrt_pos.mpr ht).ne'] <;> ring
  rw [←at0]
  apply c.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  change z≠0 at hz
  dsimp only [F,V,raw]
  rw [mul_pow]
  simp only [div_eq_mul_inv]
  field_simp [pow_ne_zero (order s) hz] <;> ring

def coordinate (x:ℝ):ℝ:=1/(1+x)
theorem transformed (s:Channel) {x:ℝ} (hx:0<x) :
    slice s (coordinate x)=9*(scale s:ℝ)*π*(sqrt x*polynomial (monoms s) x) := by
  have d:0<1+x:=by positivity
  have z:0<coordinate x:=by unfold coordinate;positivity
  have v:1-coordinate x=x*coordinate x:=by unfold coordinate;field_simp;ring
  have vd:x*coordinate x=x/(1+x):=by unfold coordinate;ring
  rw [slice,v,sqrt_mul hx.le,vd,←polarization s hx.le]
  unfold coordinate
  rw [div_pow,one_pow]
  field_simp [d.ne',(sqrt_pos.mpr z).ne'] <;> ring

/-- Relative factors and signs before *any* semishort mixing or γ
amputation. The factor 2 from the odd crossed discontinuity is present. -/
theorem weights : (9*scale .plus,9*scale .semishort,9*scale .anomalous)=
    (147456,-73728,-13824) := by decide +kernel
#print axioms lightcone
#print axioms transformed
end
end AdS4CFT3.MellinKOneOddMixedSources
