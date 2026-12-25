import AdS4CFT3.TwistedFlavorPoleSlopeCap
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-! A uniform row-wise comparison of the *actual* scattering stiffness
to the diagonal self-scattering, even for exponentially small clearances. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
open Complex Finset Matrix Chamber Chamber.Homotopy Independent Baryonic
open scoped Matrix

def cosFloor (p:Region):ℝ:=Real.cos (max |lower p| |upper p|)

theorem floor_positive (p:Region)(ha:0<p.α)(hb:0<p.β):0<cosFloor p:=by
  have l:|lower p|<Real.pi/2:=by
    apply abs_lt.mpr
    unfold lower
    constructor <;>linarith [ha,p.απ]
  have u:|upper p|<Real.pi/2:=by
    apply abs_lt.mpr
    unfold upper
    constructor <;>linarith [hb,p.βπ]
  apply Real.cos_pos_of_mem_Ioo
  exact ⟨by linarith [le_trans (abs_nonneg (lower p)) (le_max_left |lower p| |upper p|),Real.pi_pos], max_lt l u⟩

theorem floor_bound (p:Region)(ha:0<p.α)(hb:0<p.β){q:ℝ}(hq:q∈Set.Icc (lower p) (upper p)):
    cosFloor p≤Real.cos q:=by
  rw [←Real.cos_abs q]
  unfold cosFloor
  apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · have l:|lower p|<Real.pi/2:=by apply abs_lt.mpr;unfold lower;constructor <;>linarith [ha,p.απ]
    have u:|upper p|<Real.pi/2:=by apply abs_lt.mpr;unfold upper;constructor <;>linarith [hb,p.βπ]
    linarith [max_lt l u,Real.pi_pos]
  · apply abs_le.mpr
    constructor
    · linarith [hq.1,neg_abs_le (lower p),le_max_left |lower p| |upper p|]
    · linarith [hq.2,le_abs_self (upper p),le_max_right |lower p| |upper p|]

theorem sin_floor (p:Region)(ha:0<p.α)(hb:0<p.β){x y:ℝ}(hx:x∈Set.Icc (lower p) (upper p))
    (hy:y∈Set.Icc (lower p) (upper p))(hxy:x≤y):
    cosFloor p*(y-x)≤Real.sin y-Real.sin x:=by
  apply (convex_Icc (lower p) (upper p)).mul_sub_le_image_sub_of_le_deriv
    Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  · intro z hz
    rw [Real.deriv_sin]
    exact floor_bound p ha hb (interior_subset hz)
  · exact hx
  · exact hy
  · exact hxy

theorem sine_gaps (p:Region)(ha:0<p.α)(hb:0<p.β){q:ℝ}(hq:allowed p q):
    cosFloor p*(upper p-q)≤b p-Real.sin q ∧
      b p-Real.sin q≤upper p-q ∧
    cosFloor p*(q-lower p)≤a p+Real.sin q ∧
      a p+Real.sin q≤q-lower p:=by
  have l:Real.sin (lower p)= -a p:=by unfold lower a;rw [neg_add_eq_sub,Real.sin_sub_pi_div_two]
  have u:Real.sin (upper p)=b p:=by unfold upper b;rw [Real.sin_pi_div_two_sub]
  have hq':q∈Set.Icc (lower p) (upper p):=⟨hq.1.le,hq.2.le⟩
  have B:=sin_range hq
  have e:=sin_floor p ha hb hq' ⟨(hq.1.trans hq.2).le,le_rfl⟩ hq.2.le
  have f:=sin_floor p ha hb ⟨le_rfl,(hq.1.trans hq.2).le⟩ hq' hq.1.le
  have E:=Real.abs_sin_sub_sin_le (upper p) q
  have F:=Real.abs_sin_sub_sin_le q (lower p)
  rw [u] at e E
  rw [l,sub_neg_eq_add] at f F
  rw [abs_of_pos (by linarith [B.2] : 0<b p-Real.sin q),abs_of_pos (sub_pos.mpr hq.2)] at E
  rw [abs_of_pos (by linarith [B.1] : 0<Real.sin q+a p),abs_of_pos (sub_pos.mpr hq.1)] at F
  exact ⟨e,E,by linarith,by linarith⟩

theorem midpoint_gap_comparison (p:Region)(ha:0<p.α)(hb:0<p.β){x y:ℝ}(hx:allowed p x)(hy:allowed p y):
    cosFloor p/2*(b p-Real.sin x)≤b p-Real.sin ((x+y)/2) ∧
    cosFloor p/2*(a p+Real.sin x)≤a p+Real.sin ((x+y)/2):=by
  have hm:allowed p ((x+y)/2):=⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
  obtain ⟨a1,a2,a3,a4⟩:=sine_gaps p ha hb hx
  obtain ⟨b1,b2,b3,b4⟩:=sine_gaps p ha hb hm
  have C:0<cosFloor p:=floor_positive p ha hb
  constructor
  · apply le_trans _ b1
    nlinarith [mul_nonneg C.le (sub_nonneg.mpr a2),mul_nonneg C.le (sub_nonneg.mpr hy.2.le)]
  · apply le_trans _ b3
    nlinarith [mul_nonneg C.le (sub_nonneg.mpr a4),mul_nonneg C.le (sub_nonneg.mpr hy.1.le)]

theorem midpoint_slope_cap (p:Region)(ha:0<p.α)(hb:0<p.β)
    {x y:ℝ}(hx:allowed p x)(hy:allowed p y)(s:ℝ):
    -(coeff p (sa s ((x+y)/2))).im ≤
      (3/(cosFloor p)^2)* (-(coeff p (sa 0 x)).im) := by
  let C:=cosFloor p
  let z:=(x+y)/2
  have hc:0<C:=floor_positive p ha hb
  have hz:allowed p z:=⟨by unfold z;linarith [hx.1,hy.1],by unfold z;linarith [hx.2,hy.2]⟩
  have sx:=sin_range hx;have sz:=sin_range hz
  have ux:0<b p-Real.sin x:=by linarith
  have lx:0<a p+Real.sin x:=by linarith
  have uz:0<b p-Real.sin z:=by linarith
  have lz:0<a p+Real.sin z:=by linarith
  obtain ⟨U,L⟩:=midpoint_gap_comparison p ha hb hx hy
  have invU:1/(b p-Real.sin z)≤(2/C)*(1/(b p-Real.sin x)):=by
    apply (div_le_iff₀ uz).2
    have H: (C/2)*(b p-Real.sin x)≤b p-Real.sin z:=U
    apply (le_of_eq_of_le _ (mul_le_mul_of_nonneg_left H (show 0≤2/C*(1/(b p-Real.sin x)) by positivity)))
    field_simp
  have invL:1/(a p+Real.sin z)≤(2/C)*(1/(a p+Real.sin x)):=by
    apply (div_le_iff₀ lz).2
    have H: (C/2)*(a p+Real.sin x)≤a p+Real.sin z:=L
    apply (le_of_eq_of_le _ (mul_le_mul_of_nonneg_left H (show 0≤2/C*(1/(a p+Real.sin x)) by positivity)))
    field_simp
  have fx:C≤Real.cos x:=floor_bound p ha hb ⟨hx.1.le,hx.2.le⟩
  have N:0≤1/(b p-Real.sin x)+1/(a p+Real.sin x):=by positivity
  have A:0≤1/(b p-Real.sin z)+1/(a p+Real.sin z):=by positivity
  have cmp:1/(b p-Real.sin z)+1/(a p+Real.sin z) ≤
      (2/C)*(1/(b p-Real.sin x)+1/(a p+Real.sin x)):=by rw [mul_add];linarith
  calc
    _≤(3/2:ℝ)* (-(coeff p (sa 0 z)).im):=dissipation_cap hz s
    _=(3/2:ℝ)*(Real.cos z*(1/(b p-Real.sin z)+1/(a p+Real.sin z))):=by rw [diagonal_dissipation hz]
    _≤(3/2:ℝ)* (1/(b p-Real.sin z)+1/(a p+Real.sin z)):=by
      gcongr
      exact mul_le_of_le_one_left A (Real.cos_le_one _)
    _≤(3/2:ℝ)*((2/C)*(1/(b p-Real.sin x)+1/(a p+Real.sin x))):=by gcongr
    _=(3/C^2)*(C*(1/(b p-Real.sin x)+1/(a p+Real.sin x))):=by field_simp
    _≤(3/C^2)*(Real.cos x*(1/(b p-Real.sin x)+1/(a p+Real.sin x))):=by gcongr
    _=_:=by rw [diagonal_dissipation hx]

theorem genuine_row_bound {N:ℕ}{p:Region}{t η:ℝ}{w:Point N}
    (ha:0<p.α)(hb:0<p.β)(S:State p t η w)(i j:Fin N):
    pairDiss (fun i j=>coeff p (dif w i j)) i j ≤
      (3/(cosFloor p)^2)*pairDiss (fun i j=>coeff p (dif w i j)) i i := by
  have hx:=halfOk S i i
  have hy:=halfOk S j j
  rw [pairDiss,pairDiss,pairedDif S i j,pairedDif S i i,sub_self]
  have e:(apart w i+apart w i+(apart w j+apart w j))/2=apart w i+apart w j:=by ring
  simpa only [e] using midpoint_slope_cap p ha hb hx hy (rpart w j-rpart w i)

#print axioms genuine_row_bound
#print axioms midpoint_gap_comparison
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.FourPotential
