import AdS4CFT3.TwistedVacuumPairMoment
/-! # Uniform rectangular quadrature with exponential variation
Summing the exact exponential variation bound across cells telescopes:
the right-lattice error up to *any* end point is at most C times the mesh.
This handles both the potential and the signed radial force uniformly. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy
open Real MeasureTheory Set Finset
open scoped Interval
def armSum (f:ℝ→ℝ)(h:ℝ)(m:ℕ):ℝ:=∑j∈range m,f (((j:ℝ)+1)*h)
private theorem variation {f d:ℝ→ℝ}{C:ℝ}(D:∀x,HasDerivAt f (d x) x)(bound:∀x,|d x|≤C*Real.exp (-x))
    {x y:ℝ}(xy:x≤y):|f y-f x|≤C*(Real.exp (-x)-Real.exp (-y)):=by
  have dp(x:ℝ):HasDerivAt (fun t=>C*Real.exp (-t)) (-(C*Real.exp (-x))) x:=by
    apply ((((hasDerivAt_id' x).neg).exp).const_mul C).congr_deriv;simp
  have A:Antitone (fun t=>C*Real.exp (-t)+f t):=by
    apply antitone_of_deriv_nonpos (fun x=>((dp x).add (D x)).differentiableAt)
    intro x;rw [((dp x).add (D x)).deriv];linarith [(abs_le.mp (bound x)).2]
  have B:Antitone (fun t=>C*Real.exp (-t)-f t):=by
    apply antitone_of_deriv_nonpos (fun x=>((dp x).sub (D x)).differentiableAt)
    intro x;rw [((dp x).sub (D x)).deriv];linarith [(abs_le.mp (bound x)).1]
  apply abs_le.mpr;constructor <;>linarith [A xy,B xy]
private theorem rect_cell {f d:ℝ→ℝ}{C:ℝ}(cp:0≤C)(D:∀x,HasDerivAt f (d x) x)(bound:∀x,|d x|≤C*Real.exp (-x))
    {u v:ℝ}(uv:u≤v):|(v-u)*f v-(∫x in u..v,f x)|≤(v-u)*C*(Real.exp (-u)-Real.exp (-v)):=by
  have cf:Continuous f:=continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
  have e:(v-u)*f v-(∫x in u..v,f x)=∫x in u..v,(f v-f x):=by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (cf.intervalIntegrable _ _),intervalIntegral.integral_const,smul_eq_mul]
  rw [e]
  have h:=intervalIntegral.norm_integral_le_of_norm_le_const (a:=u) (b:=v) (f:=fun x=>f v-f x) (C:=C*(Real.exp (-u)-Real.exp (-v))) (by
    intro x hx;rw [uIoc_of_le uv] at hx;rw [Real.norm_eq_abs]
    apply (variation D bound hx.2).trans;apply mul_le_mul_of_nonneg_left _ cp;gcongr;exact hx.1.le)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr uv)] at h;linarith
theorem rectangle_error {f d:ℝ→ℝ}{C h:ℝ}(cp:0≤C)(hp:0<h)(D:∀x,HasDerivAt f (d x) x)(bound:∀x,|d x|≤C*Real.exp (-x))(m:ℕ):
    |h*armSum f h m-(∫t in (0:ℝ)..((m:ℝ)*h),f t)|≤h*C*(1-Real.exp (-((m:ℝ)*h))):=by
  have cf:Continuous f:=continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
  induction m with
  | zero=>simp [armSum]
  | succ m ih=>
    let u:ℝ:=(m:ℝ)*h;let v:=((m:ℝ)+1)*h
    have q:v-u=h:=by dsimp [u,v];ring
    have e:=rect_cell cp D bound (show u≤v by linarith);rw [q] at e
    have add:armSum f h (m+1)=armSum f h m+f v:=sum_range_succ ..
    have eq: h*armSum f h (m+1)-(∫t in (0:ℝ)..v,f t)=
        (h*armSum f h m-(∫t in (0:ℝ)..u,f t))+(h*f v-(∫t in u..v,f t)):=by
      rw [add,←intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable 0 u) (cf.intervalIntegrable u v)];ring
    change |h*armSum f h (m+1)-(∫t in (0:ℝ)..(((m+1:ℕ):ℝ)*h),f t)|≤_
    simp only [Nat.cast_succ];change |h*armSum f h (m+1)-(∫t in (0:ℝ)..v,f t)|≤h*C*(1-Real.exp (-v))
    rw [eq];apply (abs_add_le ..).trans
    change |h*armSum f h m-(∫t in (0:ℝ)..u,f t)|≤h*C*(1-Real.exp (-u)) at ih
    linarith [ih,e]
theorem arm_infty_error {f d:ℝ→ℝ}{C h:ℝ}(cp:0≤C)(hp:0<h)(D:∀x,HasDerivAt f (d x) x)
    (v:∀x,|f x|≤C*Real.exp (-x))(b:∀x,|d x|≤C*Real.exp (-x))(m:ℕ):
    |h*armSum f h m-(∫x:ℝ in Ioi 0,f x)|≤h*C+C*Real.exp (-((m:ℝ)*h)):=by
  let u:ℝ:=(m:ℝ)*h
  have cf:Continuous f:=continuous_iff_continuousAt.mpr fun x=>(D x).continuousAt
  have I(s:ℝ):IntegrableOn f (Ioi s):=((integrableOn_exp_neg_Ioi s).const_mul C).mono' cf.aestronglyMeasurable (by exact Filter.Eventually.of_forall (fun x=>v x))
  have endb:=norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi u).const_mul C) (Filter.Eventually.of_forall (fun x=>show ‖f x‖≤C*Real.exp (-x) from v x))
  rw [Real.norm_eq_abs,integral_const_mul,integral_exp_neg_Ioi] at endb
  have e:=intervalIntegral.integral_Ioi_sub_Ioi' (I 0) (I u)
  have re:=rectangle_error cp hp D b m;change |h*armSum f h m-(∫t in (0:ℝ)..u,f t)|≤h*C*(1-Real.exp (-u)) at re
  change |h*armSum f h m-(∫x in Ioi 0,f x)|≤h*C+C*Real.exp (-u)
  have q:h*armSum f h m-(∫x in Ioi 0,f x)= (h*armSum f h m-(∫t in (0:ℝ)..u,f t))-(∫x in Ioi u,f x):=by linarith
  rw [q];apply (abs_sub _ _).trans;nlinarith [mul_nonneg (mul_nonneg hp.le cp) (Real.exp_pos (-u)).le]
#print axioms arm_infty_error
end AdS4CFT3.Twisted.AlgebraicBethe.Chamber.Homotopy

