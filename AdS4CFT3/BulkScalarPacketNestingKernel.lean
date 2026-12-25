import AdS4CFT3.BulkScalarPacketStress

/-!
# Disk inclusion: exact modular-lapse comparison and BF shape positivity

For an off-center disk the modular lapse is proportional to
K=(R²-|X-A|²)/R. Comparing two disks rather than Taylor expanding gives
an exact completed square; it continues to hold at internal tangency.
For a moving disk with radius speed one and transverse center speed
at most one, the Hardy-improved shape derivative has a local positive
decomposition even for negative Klein–Gordon mass squared. The
shape result below is pointwise: identifying its integral with the
shape derivative requires the surface transport identity separately.
-/
noncomputable section
open Real
namespace AdS4CFT3.ScalarPacket

def ballLapse (a b R : ℝ) (p : Point) := (baseGap a b R p.1-p.2^2)/R
def includes (a b r A B R : ℝ) : Prop :=
  r≤R ∧ (A-a)^2+(B-b)^2≤(R-r)^2

theorem exact_lapse_comparison (a b A B : ℝ) {r R : ℝ} (rp : 0<r) (Rp : 0<R) (p : Point) :
    (R-r)*r*R*(ballLapse A B R p-ballLapse a b r p)=
    ((R-r)*(p.1.1-a)+r*(A-a))^2+((R-r)*(p.1.2-b)+r*(B-b))^2+
    ((R-r)*p.2)^2+r*R*((R-r)^2-(A-a)^2-(B-b)^2) := by
  unfold ballLapse baseGap; field_simp [rp.ne',Rp.ne'] <;> ring

theorem lapse_isotone (a b A B : ℝ) {r R : ℝ} (rp : 0<r) (inc : includes a b r A B R) (p : Point) :
    ballLapse a b r p≤ballLapse A B R p := by
  rcases inc with ⟨hr,hd⟩
  rcases hr.eq_or_lt with h|h
  · subst R
    have e : A=a := by nlinarith only [hd,sq_nonneg (B-b),sq_nonneg (A-a)]
    have f : B=b := by nlinarith only [hd,sq_nonneg (B-b),sq_nonneg (A-a)]
    rw [e,f]
  · have hR:=rp.trans h
    have ht : 0≤(R-r)^2-(A-a)^2-(B-b)^2 := by linarith only [hd]
    have K:=exact_lapse_comparison a b A B rp hR p
    have N : 0≤(R-r)*r*R*(ballLapse A B R p-ballLapse a b r p) := by
      rw [K]; positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right N (mul_pos (mul_pos (sub_pos.mpr h) rp) hR))

theorem self_lapse_derivative {R : ℝ} (rp : 0<R) (a b vx vy : ℝ) (p : Point) :
    HasDerivAt (fun t=>ballLapse (a+t*vx) (b+t*vy) (R+t) p)
      ((R^2+(p.1.1-a)^2+(p.1.2-b)^2+p.2^2+2*R*((p.1.1-a)*vx+(p.1.2-b)*vy))/R^2) 0 := by
  let xt:=fun t:ℝ=>p.1.1-(a+t*vx)
  let yt:=fun t:ℝ=>p.1.2-(b+t*vy)
  have T:=hasDerivAt_id' (0:ℝ)
  have hR:=T.const_add R
  have hx:=(T.mul_const vx).const_add a |>.const_sub p.1.1
  have hy:=(T.mul_const vy).const_add b |>.const_sub p.1.2
  have h:=((((hR.fun_pow 2).fun_sub (hx.fun_pow 2)).fun_sub (hy.fun_pow 2)).sub_const (p.2^2)).fun_div hR (by simpa using rp.ne')
  apply h.congr_deriv; simp only [zero_mul,add_zero,one_mul]; field_simp [rp.ne'] <;> ring

/-- Local coefficient multiplying squared time and spatial gradients. -/
def shapeWeight (R vx vy x y z : ℝ) := R^2+x^2+y^2+z^2+2*R*(x*vx+y*vy)
def boostDot (R vx vy x y z gx gy gz : ℝ) :=
  (x+R*vx)*gx+(y+R*vy)*gy+z*gz

theorem shape_weight_split (R vx vy x y z : ℝ) :
    shapeWeight R vx vy x y z=
    (x+R*vx)^2+(y+R*vy)^2+z^2+R^2*(1-vx^2-vy^2) := by unfold shapeWeight; ring

theorem causal_shape_weight {vx vy : ℝ} (causal : vx^2+vy^2≤1) (R x y z : ℝ) :
    0≤shapeWeight R vx vy x y z := by
  have h : 0≤1-vx^2-vy^2 := by linarith only [causal]
  rw [shape_weight_split]; positivity

/-- The three angular minors are required also for tilted/translated balls.
The negative mass term has canceled against the boost-divergence companion. -/
theorem shape_squares (R vx vy x y z d u vel gx gy gz : ℝ) :
    shapeWeight R vx vy x y z*(vel^2+gx^2+gy^2+gz^2)+
      4*d*u*boostDot R vx vy x y z gx gy gz+4*d^2*u^2=
    shapeWeight R vx vy x y z*vel^2+R^2*(1-vx^2-vy^2)*(gx^2+gy^2+gz^2)+
      (boostDot R vx vy x y z gx gy gz+2*d*u)^2+
      ((x+R*vx)*gy-(y+R*vy)*gx)^2+((x+R*vx)*gz-z*gx)^2+((y+R*vy)*gz-z*gy)^2 := by
  unfold shapeWeight boostDot; ring

theorem shape_nonnegative {vx vy : ℝ} (causal : vx^2+vy^2≤1)
    (R x y z d u vel gx gy gz : ℝ) :
    0≤shapeWeight R vx vy x y z*(vel^2+gx^2+gy^2+gz^2)+
      4*d*u*boostDot R vx vy x y z gx gy gz+4*d^2*u^2 := by
  have h : 0≤1-vx^2-vy^2 := by linarith only [causal]
  have w:=causal_shape_weight causal R x y z
  rw [shape_squares]; positivity

#print axioms lapse_isotone
#print axioms shape_nonnegative
end AdS4CFT3.ScalarPacket
