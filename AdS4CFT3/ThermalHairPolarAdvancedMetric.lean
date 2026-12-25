import AdS4CFT3.ThermalHairPolarArealConstraints
import AdS4CFT3.ThermalHairJostJacobiSystem

/-!
# The actual scalar-type metric in horizon-regular advanced time

For the Schwarzschild-gauge amplitudes, set X=S e^(−zτ) H and
Y=e^(−zτ)(J−H)/S; write c=e^(−zτ)C and v=e^(−zτ)u. In the
ingoing coordinate v_adv=t+τ the three orbit metric components become
D X, D S Y and −2 D Y, respectively. Local invertibility and the
cancellation in h_rr are exact before any limiting assumption. X need
not vanish at the horizon even when the Schwarzschild amplitudes blow up.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar
open Set Filter
open scoped Topology

def staticH (S τ : ℝ→ℝ) (z : ℂ) (X : ℝ→ℂ) (r : ℝ) :=
  Jost.clockFactor z τ r*X r/(S r:ℂ)
def staticJ (S τ : ℝ→ℝ) (z : ℂ) (X Y : ℝ→ℂ) (r : ℝ) :=
  Jost.clockFactor z τ r*(X r/(S r:ℂ)+(S r:ℂ)*Y r)

def masterX (c : ℂ) (s : ℝ) (H : ℂ) := (s:ℂ)*H/c
def masterY (c : ℂ) (s : ℝ) (H J : ℂ) := (J-H)/(c*(s:ℂ))

theorem invert_regular_fields {c : ℂ} {s : ℝ} (ce : c≠0) (sn : s≠0) (X Y : ℂ) :
    masterX c s (c*X/(s:ℂ))=X ∧
    masterY c s (c*X/(s:ℂ)) (c*(X/(s:ℂ)+(s:ℂ)*Y))=Y := by
  constructor <;> simp only [masterX,masterY] <;> field_simp [ce,Complex.ofReal_ne_zero.mpr sn] <;> ring

/-- In pullback to v_adv=t+τ, dt=dv_adv−dr/S.
The three independent covariant metric components transform accordingly. -/
def advancedComponent (c : ℂ) (s : ℝ) (tt tr rr : ℂ) :=
  (tt/c,(tr-tt/(s:ℂ))/c,(rr-2*tr/(s:ℂ)+tt/(s:ℂ)^2)/c)

theorem physical_advanced_metric {c : ℂ} {s : ℝ} (ce : c≠0) (sn : s≠0) (d : ℝ) (X Y : ℂ) :
    let H:=c*X/(s:ℂ); let J:=c*(X/(s:ℂ)+(s:ℂ)*Y)
    advancedComponent c s ((d:ℂ)*(s:ℂ)*H) ((d:ℂ)*J) ((d:ℂ)/(s:ℂ)*H)=
      ((d:ℂ)*X,(d:ℂ)*(s:ℂ)*Y,-2*(d:ℂ)*Y) := by
  dsimp [advancedComponent]
  apply Prod.ext <;> first | apply Prod.ext | skip
  all_goals dsimp only [Prod.fst,Prod.snd] <;> field_simp [ce,Complex.ofReal_ne_zero.mpr sn] <;> ring

theorem advanced_volume_trace {d : ℝ} (dn : d≠0) (s : ℝ) (X Y : ℂ) :
    0*((d:ℂ)*X)+2/(d:ℂ)*((d:ℂ)*(s:ℂ)*Y)+(s:ℂ)/(d:ℂ)*(-2*(d:ℂ)*Y)=0 := by
  field_simp [Complex.ofReal_ne_zero.mpr dn]; ring

/-- These limits give finite coordinate components of δg for any
regular advanced amplitudes, not pointwise limits for e^{zτ}. -/
theorem regular_metric_tip {R d0 : ℝ} {D S τ : ℝ→ℝ} {X Y : ℝ→ℂ} {x y z : ℂ}
    (d : Tendsto D (𝓝[>]R) (𝓝 d0)) (s : Tendsto S (𝓝[>]R) (𝓝 0))
    (sp : ∀ r,R<r → S r≠0) (vx : Tendsto X (𝓝[>]R) (𝓝 x)) (vy : Tendsto Y (𝓝[>]R) (𝓝 y)) :
    Tendsto (fun r=>
      let H:=staticH S τ z X r; let J:=staticJ S τ z X Y r
      advancedComponent (Jost.clockFactor z τ r) (S r) ((D r:ℂ)*(S r:ℂ)*H)
        ((D r:ℂ)*J) ((D r:ℂ)/(S r:ℂ)*H))
      (𝓝[>]R) (𝓝 ((d0:ℂ)*x,0,-2*(d0:ℂ)*y)) := by
  have D0:Tendsto (fun r : ℝ=>(D r:ℂ)) (𝓝[>]R) (𝓝 (d0:ℂ)):=
    Complex.continuous_ofReal.continuousAt.tendsto.comp d
  have S0:Tendsto (fun r : ℝ=>(S r:ℂ)) (𝓝[>]R) (𝓝 0):=by
    simpa only [Function.comp_def,Complex.ofReal_zero] using Complex.continuous_ofReal.continuousAt.tendsto.comp s
  have h: Tendsto (fun r : ℝ=>((D r:ℂ)*X r,(D r:ℂ)*(S r:ℂ)*Y r,-2*(D r:ℂ)*Y r))
    (𝓝[>]R) (𝓝 ((d0:ℂ)*x,0,-2*(d0:ℂ)*y)):=by
    simpa only [mul_zero,zero_mul] using
      (D0.mul vx).prodMk_nhds (((D0.mul S0).mul vy).prodMk_nhds ((D0.const_mul (-2)).mul vy))
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with r er
  exact (physical_advanced_metric (Complex.exp_ne_zero _) (sp r er) (D r) (X r) (Y r)).symm

#print axioms physical_advanced_metric
end AdS4CFT3.Scalar.Thermal.Polar
