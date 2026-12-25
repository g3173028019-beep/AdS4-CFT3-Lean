import AdS4CFT3.TwistedABJMActualSplitContinuumEulerValue
/-! # Sharp pointwise split continuum Euler minimax, including both tails

The physical local polynomial is concave in the voltage and has
nonnegative value on the closed actual voltage interval. Adding the
chemical multiplier μ, its density stationarity is a convex quadratic
minimum; its angular stationarity is a concave quadratic maximum.
At each actual affine radial cell, the archived physical BAE
identities imply precisely these variational inequalities, including
the saturated outer walls and the vanishing-density exterior. This
justifies the actual three-cell continuum energy coefficient as the
minimax value, rather than merely evaluating a presumed stationary
ansatz. The density and voltage moments are independently computed.
-/
noncomputable section
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open scoped Classical
open Set Real AdS4CFT3.Twisted AdS4CFT3.Twisted.Charges

def actualSplitEulerLagrangian(D:Charges)(μ u r v:ℝ):ℝ:=
  r^2*bethePoly D v+u*r*v-μ*r

def actualSplitEulerPoint(D:Charges)(μ u r v:ℝ):Prop:=
  0≤r∧v∈Icc (-D.c) D.a∧
  (∀s:ℝ,0≤s→actualSplitEulerLagrangian D μ u r v≤actualSplitEulerLagrangian D μ u s v)∧
  (∀w:ℝ,w∈Icc (-D.c) D.a→actualSplitEulerLagrangian D μ u r w≤actualSplitEulerLagrangian D μ u r v)

theorem actual_split_bethe_poly_nonneg{D:Charges}(H:D.positive)(O:D.ordered)
    (Bal:D.sum=2*Real.pi){v:ℝ}(V:v∈Icc (-D.c) D.a):
    0≤bethePoly D v:=by
  rcases H with ⟨a,b,c,d⟩
  have E:2*bethePoly D (-D.c)=(D.d-D.c)*(D.a+D.c)*(D.b+D.c):=by
    rw [bethe_quadratic D Bal]
    unfold Charges.sum e T
    ring
  have F:2*bethePoly D D.a=(D.b-D.a)*(D.a+D.c)*(D.a+D.d):=by
    rw [bethe_quadratic D Bal]
    unfold Charges.sum e T
    ring
  have L:0≤bethePoly D (-D.c):=by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr O.2) (add_pos a c).le) (add_pos b c).le]
  have U:0≤bethePoly D D.a:=by nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr O.1) (add_pos a c).le) (add_pos a d).le]
  have S:0≤D.sum:=by unfold Charges.sum;positivity
  have Q:(D.a+D.c)*bethePoly D v=(D.a-v)*bethePoly D (-D.c)+(v+D.c)*bethePoly D D.a+
    (D.sum/2)*(D.a+D.c)*(v+D.c)*(D.a-v):=by
    rw [bethe_quadratic D Bal,bethe_quadratic D Bal,bethe_quadratic D Bal]
    ring
  have V1:0≤v+D.c:=by linarith [V.1]
  have V2:0≤D.a-v:=sub_nonneg.mpr V.2
  have AC:0<D.a+D.c:=add_pos a c
  have N:0≤(D.a+D.c)*bethePoly D v:=by rw [Q];positivity
  exact nonneg_of_mul_nonneg_right N AC

theorem actual_split_euler_point_from_KKT{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    (μ u r v:ℝ)(R:0≤r)(V:v∈Icc (-D.c) D.a)
    (Rad:μ≤u*v+2*r*bethePoly D v)(RadEq:0<r→μ=u*v+2*r*bethePoly D v)
    (Ang:∀w∈Icc (-D.c) D.a,(u+D.e*r-D.sum*r*v)*(w-v)≤0):
    actualSplitEulerPoint D μ u r v:=by
  have B:=actual_split_bethe_poly_nonneg H O Bal V
  refine ⟨R,V,fun s S=>?_,fun w W=>?_⟩
  · have E:actualSplitEulerLagrangian D μ u s v-actualSplitEulerLagrangian D μ u r v=
      bethePoly D v*(s-r)^2+(u*v+2*r*bethePoly D v-μ)*(s-r):=by
      unfold actualSplitEulerLagrangian;ring
    have N:0≤(u*v+2*r*bethePoly D v-μ)*(s-r):=by
      rcases R.eq_or_lt with h|h
      · rw [←h] at Rad ⊢
        rw [sub_zero]
        exact mul_nonneg (sub_nonneg.mpr Rad) S
      · rw [←RadEq h,sub_self,zero_mul]
    have F:=mul_nonneg B (sq_nonneg (s-r))
    linarith
  · have E:actualSplitEulerLagrangian D μ u r w-actualSplitEulerLagrangian D μ u r v=
      r*((u+D.e*r-D.sum*r*v)*(w-v))-D.sum/2*r^2*(w-v)^2:=by
      unfold actualSplitEulerLagrangian
      rw [bethe_quadratic D Bal,bethe_quadratic D Bal]
      ring
    have H1:=mul_nonpos_of_nonneg_of_nonpos R (Ang w W)
    have S:0≤D.sum:=by unfold Charges.sum;rcases H with ⟨a,b,c,d⟩;positivity
    have H2:0≤D.sum/2*r^2*(w-v)^2:=by positivity
    linarith

theorem actual_split_euler_left_cell{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {μ s:ℝ}(M:0<μ)(S:s∈Icc 0 1):
    actualSplitEulerPoint D μ (leftCell D μ s).1 (leftCell D μ s).2.1 (-D.c):=by
  let t:=(leftCell D μ s).1
  let r:=(leftCell D μ s).2.1
  let w:=(leftCell D μ s).2.2.1
  let Y:=(leftCell D μ s).2.2.2
  obtain ⟨W,E,J⟩:=left_bae_data H μ s
  change w= -D.c*r at W
  change μ= -D.c*t+(-D.sum*D.c^2-2*D.e*D.c+D.T)*r at E
  change -Y=residual D t r w at J
  have R:0≤r:=by
    have S0:=S.1
    have S1:=sub_nonneg.mpr S.2
    unfold r leftCell mix
    have P:0<L D μ:=by unfold L;rcases H with ⟨a,b,c,d⟩;positivity
    dsimp
    positivity
  have Y0:0≤Y:=by unfold Y leftCell mix;dsimp;have H1:=sub_nonneg.mpr S.2;have S0:=S.1;have C:=H.2.2.1;positivity
  have Eq:μ=t*(-D.c)+2*r*bethePoly D (-D.c):=by rw [bethe_quadratic D Bal];nlinarith [E]
  change actualSplitEulerPoint D μ t r (-D.c)
  apply actual_split_euler_point_from_KKT H O Bal μ t r (-D.c) R ⟨le_rfl,by linarith [H.1,H.2.2.1]⟩ Eq.le (fun _=>Eq)
  intro v V
  unfold residual at J
  rw [W] at J
  have B:t+D.e*r-D.sum*r*(-D.c)≤0:=by nlinarith
  exact mul_nonpos_of_nonpos_of_nonneg B (sub_nonneg.mpr V.1)

theorem actual_split_euler_right_cell{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {μ s:ℝ}(M:0<μ)(S:s∈Icc 0 1):
    actualSplitEulerPoint D μ (rightCell D μ s).1 (rightCell D μ s).2.1 D.a:=by
  let t:=(rightCell D μ s).1
  let r:=(rightCell D μ s).2.1
  let w:=(rightCell D μ s).2.2.1
  let Y:=(rightCell D μ s).2.2.2
  obtain ⟨W,E,J⟩:=right_bae_data H μ s
  change w=D.a*r at W
  change μ=D.a*t+(-D.sum*D.a^2+2*D.e*D.a+D.T)*r at E
  change Y=residual D t r w at J
  have R0:0≤r:=by
    unfold r rightCell mix
    have P:0<R D μ:=by unfold R;rcases H with ⟨a,b,c,d⟩;positivity
    dsimp
    have X:=sub_nonneg.mpr S.2
    have S0:=S.1
    positivity
  have Y0:0≤Y:=by unfold Y rightCell mix;dsimp;have C:=H.1;have S0:=S.1;have S1:=sub_nonneg.mpr S.2;positivity
  have Eq:μ=t*D.a+2*r*bethePoly D D.a:=by rw [bethe_quadratic D Bal];nlinarith [E]
  change actualSplitEulerPoint D μ t r D.a
  apply actual_split_euler_point_from_KKT H O Bal μ t r D.a R0 ⟨by linarith [H.1,H.2.2.1],le_rfl⟩ Eq.le (fun _=>Eq)
  intro v V
  unfold residual at J
  rw [W] at J
  have B:0≤t+D.e*r-D.sum*r*D.a:=by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos B (sub_nonpos.mpr V.2)

theorem actual_split_euler_mid_cell{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {μ s:ℝ}(M:0<μ)(S:s∈Icc 0 1):
    actualSplitEulerPoint D μ (midCell D μ s).1 (midCell D μ s).2.1
      ((midCell D μ s).2.2/(midCell D μ s).2.1):=by
  let t:=(midCell D μ s).1
  let r:=(midCell D μ s).2.1
  let w:=(midCell D μ s).2.2
  let v:=w/r
  obtain ⟨T,E⟩:=mid_bae_data H μ s
  change t=D.sum*w-D.e*r at T
  change μ=D.e*w+D.T*r at E
  have LP:0<L D μ:=by unfold L;rcases H with ⟨a,b,c,d⟩;positivity
  have RP:0<R D μ:=by unfold R;rcases H with ⟨a,b,c,d⟩;positivity
  have P:0<r:=by
    change 0<mix (L D μ) (R D μ) s
    unfold mix
    by_cases h:s=0
    · simpa [h]
    · have h':0<s:=lt_of_le_of_ne S.1 (Ne.symm h)
      have F:=mul_pos h' RP
      have G:=mul_nonneg (sub_nonneg.mpr S.2) LP.le
      linarith
  have V:v∈Icc (-D.c) D.a:=by
    change -D.c≤w/r∧w/r≤D.a
    rw [le_div_iff₀ P,div_le_iff₀ P]
    change -D.c*mix (L D μ) (R D μ) s≤mix (-D.c*L D μ) (D.a*R D μ) s∧
      mix (-D.c*L D μ) (D.a*R D μ) s≤D.a*mix (L D μ) (R D μ) s
    unfold mix
    constructor
    · nlinarith [mul_nonneg (mul_nonneg S.1 RP.le) (add_pos H.1 H.2.2.1).le]
    · nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr S.2) LP.le) (add_pos H.1 H.2.2.1).le]
  have W:r*v=w:=by unfold v;field_simp [P.ne']
  have Eq:μ=t*v+2*r*bethePoly D v:=by
    rw [bethe_quadratic D Bal,T,E]
    rw [←W]
    ring
  change actualSplitEulerPoint D μ t r v
  apply actual_split_euler_point_from_KKT H O Bal μ t r v P.le V Eq.le (fun _=>Eq)
  intro z _
  have Q:t+D.e*r-D.sum*r*v=0:=by rw [T,←W];ring
  rw [Q,zero_mul]

theorem actual_split_euler_exterior_left{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {μ t:ℝ}(T:t≤tA D μ):
    actualSplitEulerPoint D μ t 0 (-D.c):=by
  have C:=H.2.2.1
  have V:(-D.c)∈Icc (-D.c) D.a:=⟨le_rfl,by linarith [H.1,C]⟩
  have E:μ≤t*(-D.c):=by
    unfold tA at T
    have H1:=neg_le_neg ((le_div_iff₀ C).mp T)
    linarith
  refine ⟨le_rfl,V,fun s S=>?_,fun w W=>?_⟩
  · unfold actualSplitEulerLagrangian
    simp only [zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add,sub_self]
    have H1:=mul_nonneg (sq_nonneg s) (actual_split_bethe_poly_nonneg H O Bal V)
    have H2:=mul_nonneg (sub_nonneg.mpr E) S
    nlinarith
  · simp [actualSplitEulerLagrangian]

theorem actual_split_euler_exterior_right{D:Charges}(H:D.positive)(O:D.ordered)(Bal:D.sum=2*Real.pi)
    {μ t:ℝ}(T:tD D μ≤t):
    actualSplitEulerPoint D μ t 0 D.a:=by
  have V:D.a∈Icc (-D.c) D.a:=⟨by linarith [H.1,H.2.2.1],le_rfl⟩
  have E:μ≤t*D.a:=by unfold tD at T;exact (div_le_iff₀ H.1).mp T
  refine ⟨le_rfl,V,fun s S=>?_,fun w W=>?_⟩
  · unfold actualSplitEulerLagrangian
    simp only [zero_pow (by decide:2≠0),zero_mul,mul_zero,zero_add,sub_self]
    have H1:=mul_nonneg (sq_nonneg s) (actual_split_bethe_poly_nonneg H O Bal V)
    have H2:=mul_nonneg (sub_nonneg.mpr E) S
    nlinarith
  · simp [actualSplitEulerLagrangian]

#print axioms actual_split_euler_point_from_KKT
#print axioms actual_split_euler_left_cell
#print axioms actual_split_euler_mid_cell
#print axioms actual_split_euler_right_cell
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
