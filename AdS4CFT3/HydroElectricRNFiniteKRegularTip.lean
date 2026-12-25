import AdS4CFT3.HydroElectricRNFiniteKDeformedEnergy
/-!
# Genuine uniqueness at the regular future horizon, all causal frequencies

For a regular EF field Y, fY''+(f'−2s)Y'−VY=0. A zero horizon
amplitude cannot hide a second causal solution. Set x=1−u and
H=|Y|²+x|Y'|². Writing f=xg shows that H' in the u direction is
bounded from below by −CH on the entire interval, even though
the ODE itself is singular at u=1. No analytic expansion, prescribed
horizon derivative or small-frequency restriction is required.
-/
noncomputable section
open Real Set Complex
namespace AdS4CFT3.Planar.Hydro.FiniteKStability

def g (a u:ℝ):ℝ:=1+u+u^2-a*u^3
def gp (a u:ℝ):ℝ:=1+2*u-3*a*u^2
def gmin (a:ℝ):ℝ:=(3-a)/3
def gprimeCap (a:ℝ):ℝ:=3+3*a
def vCap (a K c:ℝ):ℝ:=|K|+|c|+4*a
def mixCap (a K c:ℝ):ℝ:=1+vCap a K c/gmin a
def tipCap (a K c:ℝ):ℝ:=(mixCap a K c)^2+2*gprimeCap a/gmin a

lemma g_lower {a u:ℝ} (ha:0≤a) (hot:a<3) (hu:u∈Icc (0:ℝ) 1):
    0<gmin a ∧ gmin a≤g a u:=by
  have u2:u^2≤u:=by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have u3:u^3≤u^2:=by nlinarith [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu.2)]
  have B:3*u^3≤1+u+u^2:=by linarith [hu.2]
  have N:=mul_le_mul_of_nonneg_left B ha
  have e:0≤(3-a)*(u+u^2):=mul_nonneg (sub_nonneg.mpr hot.le) (add_nonneg hu.1 (sq_nonneg _))
  unfold gmin g;constructor <;>linarith

lemma factored_deriv (a u:ℝ):
    f a u=(1-u)*g a u ∧ fp a u= -g a u+(1-u)*gp a u:=by
  unfold f fp g gp;constructor <;>ring

lemma gprime_bound {a u:ℝ} (ha:0≤a) (hu:u∈Icc (0:ℝ) 1):
    |gp a u|≤gprimeCap a:=by
  have u2:u^2≤1:=by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have e:=mul_le_mul_of_nonneg_left u2 (show 0≤3*a by positivity)
  have n:0≤3*a*u^2:=by positivity
  unfold gp gprimeCap;rw [abs_le];constructor <;>linarith [hu.1,hu.2]

lemma potential_bound {a K c u:ℝ} (ha:0≤a) (hu:u∈Icc (0:ℝ) 1):
    |V a K c u|≤vCap a K c:=by
  have u2:u^2≤1:=by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr hu.2)]
  have ub:|c*u|≤|c|:=by
    rw [abs_mul,abs_of_nonneg hu.1];nlinarith [mul_le_mul_of_nonneg_left hu.2 (abs_nonneg c)]
  obtain ⟨lo,hi⟩:=abs_le.mp ub
  have b:=mul_le_mul_of_nonneg_left u2 (show 0≤4*a by positivity)
  have n:0≤4*a*u^2:=by positivity
  unfold V vCap
  rw [abs_le];constructor <;> linarith [neg_abs_le K,le_abs_self K]

lemma ratio_bound {a K c u:ℝ} (ha:0≤a) (hot:a<3) (hu:u∈Icc (0:ℝ) 1):
    |1+V a K c u/g a u|≤mixCap a K c ∧ gp a u/g a u≤gprimeCap a/gmin a:=by
  obtain ⟨b,d⟩:=g_lower ha hot hu
  have g0:=b.trans_le d
  have n:0≤vCap a K c:=by unfold vCap;positivity
  have m:0≤gprimeCap a:=by unfold gprimeCap;positivity
  constructor
  · unfold mixCap
    calc |1+V a K c u/g a u|≤|(1:ℝ)|+|V a K c u/g a u|:=abs_add_le _ _
      _=1+|V a K c u|/g a u:=by rw [abs_one,abs_div,abs_of_nonneg g0.le]
      _≤_:=add_le_add_right (div_le_div_of_nonneg_right (potential_bound ha hu) g0.le |>.trans
        (div_le_div_of_nonneg_left n b d)) _
  · exact (div_le_div_of_nonneg_right ((le_abs_self _).trans (gprime_bound ha hu)) g0.le).trans
      (div_le_div_of_nonneg_left m b d)

structure RegularEF (a K c:ℝ) (s:ℂ) (Y D:ℝ→ℂ):Prop where
  fieldC : ContinuousOn Y (Icc 0 1)
  slopeC : ContinuousOn D (Icc 0 1)
  equation : ∀u∈Ioo (0:ℝ) 1,
    ∃Z:ℂ,HasDerivAt Y (D u) u ∧ HasDerivAt D Z u ∧
      (f a u:ℂ)*Z+((fp a u:ℂ)-2*s)*D u-(V a K c u:ℂ)*Y u=0

def tipEnergy (Y D:ℝ→ℂ) (u:ℝ):ℝ:=normSq (Y u)+(1-u)*normSq (D u)

lemma normSqD {Y:ℝ→ℂ} {v:ℂ} {u:ℝ} (A:HasDerivAt Y v u):
    HasDerivAt (fun t=>normSq (Y t)) (2*dot (Y u) v) u:=by
  have p:=dotD A A
  have h:(fun t=>normSq (Y t))=fun t=>dot (Y t) (Y t):=by funext t;simp [normSq_apply,dot]
  rw [h];apply p.congr_deriv
  unfold dot;ring

lemma slope_eq {a K c u:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a K c s Y D) (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt D ((((2*s-(fp a u:ℂ))*D u+(V a K c u:ℂ)*Y u)*((f a u)⁻¹:ℝ))) u:=by
  obtain ⟨Z,_,B,e⟩:=A.equation u hu
  apply B.congr_deriv
  have f0: (f a u:ℂ)≠0:=ofReal_ne_zero.mpr (exterior_positive ha hot ⟨hu.1.le,hu.2⟩).ne'
  push_cast
  field_simp [f0]
  linear_combination (norm:=ring) e

def rate (a K c u:ℝ) (s y v:ℂ):ℝ:=
  (1+4*s.re/g a u-2*(1-u)*gp a u/g a u)*normSq v+
  2*(1+V a K c u/g a u)*dot y v

theorem tipD {a K c u:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (A:RegularEF a K c s Y D) (hu:u∈Ioo (0:ℝ) 1):
    HasDerivAt (tipEnergy Y D) (rate a K c u s (Y u) (D u)) u:=by
  obtain ⟨_,B,_,_⟩:=A.equation u hu
  have p:=normSqD B
  have q:=normSqD (slope_eq ha hot A hu)
  apply (p.fun_add (((hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_id' u)).fun_mul q)).congr_deriv
  unfold rate
  simp only [normSq_apply,dot,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    pow_two]
  norm_num
  rw [(factored_deriv a u).1,(factored_deriv a u).2]
  field_simp [(sub_ne_zero.mpr hu.2.ne'),(g_lower ha hot ⟨hu.1.le,hu.2.le⟩).1.trans_le
    (g_lower ha hot ⟨hu.1.le,hu.2.le⟩).2 |>.ne']
  <;>ring

lemma dot_square (B:ℝ) (y v:ℂ):
    0≤normSq v+2*B*dot y v+B^2*normSq y:=by
  have e:=normSq_nonneg (v+(B:ℂ)*y)
  simp only [normSq_apply,dot,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.add_re,Complex.add_im,pow_two] at e ⊢
  nlinarith

theorem tip_growth {a K c u:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re) (hu:u∈Ioo (0:ℝ) 1):
    -(tipCap a K c)*tipEnergy Y D u≤rate a K c u s (Y u) (D u):=by
  have G:=g_lower ha hot ⟨hu.1.le,hu.2.le⟩
  have g0:=G.1.trans_le G.2
  obtain ⟨buf,bp⟩:=ratio_bound (K:=K) (c:=c) ha hot ⟨hu.1.le,hu.2.le⟩
  have L:0≤mixCap a K c:=le_trans (abs_nonneg _) buf
  have C:0≤2*gprimeCap a/gmin a:=by unfold gprimeCap gmin;positivity
  have sq:(1+V a K c u/g a u)^2≤(mixCap a K c)^2:=by
    rw [←sq_abs (1+V a K c u/g a u)]
    exact pow_le_pow_left₀ (abs_nonneg _) buf 2
  have sm:=mul_le_mul_of_nonneg_right sq (normSq_nonneg (Y u))
  have cross:=dot_square (1+V a K c u/g a u) (Y u) (D u)
  have mm:=mul_le_mul_of_nonneg_left bp (show 0≤2*(1-u) by linarith [hu.2])
  have mm':2*(1-u)*gp a u/g a u≤(2*gprimeCap a/gmin a)*(1-u):=by
    calc 2*(1-u)*gp a u/g a u=2*(1-u)*(gp a u/g a u):=by ring
      _≤_:=mm.trans_eq (by ring)
  have b:=mul_le_mul_of_nonneg_right mm' (normSq_nonneg (D u))
  have p:0≤(4*s.re/g a u)*normSq (D u):=mul_nonneg (div_nonneg (mul_nonneg (by norm_num) causal) g0.le) (normSq_nonneg _)
  have ry:=mul_nonneg C (normSq_nonneg (Y u))
  have rd:=mul_nonneg (sq_nonneg (mixCap a K c)) (mul_nonneg (sub_nonneg.mpr hu.2.le) (normSq_nonneg (D u)))
  unfold tipCap tipEnergy rate
  simp only [div_eq_mul_inv] at *
  nlinarith only [sm,cross,b,p,ry,rd]

theorem regular_zero_tip {a K c:ℝ} {s:ℂ} {Y D:ℝ→ℂ}
    (ha:0≤a) (hot:a<3) (causal:0≤s.re) (A:RegularEF a K c s Y D) (tip:Y 1=0):
    ∀u∈Icc (0:ℝ) 1,Y u=0:=by
  let E:=fun u:ℝ=>Real.exp (tipCap a K c*u)*tipEnergy Y D u
  have m:MonotoneOn E (Icc 0 1):=by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
    · exact ((continuous_const.mul continuous_id).rexp.continuousOn).mul
        ((Complex.continuous_normSq.comp_continuousOn A.fieldC).add
          ((continuousOn_const.sub continuousOn_id).mul (Complex.continuous_normSq.comp_continuousOn A.slopeC)))
    · intro u U;rw [interior_Icc] at U
      exact ((((hasDerivAt_id' u).const_mul (tipCap a K c)).exp).fun_mul
        (tipD ha hot A U)).differentiableAt.differentiableWithinAt
    · intro u U;rw [interior_Icc] at U
      have B:=(((hasDerivAt_id' u).const_mul (tipCap a K c)).exp).fun_mul (tipD ha hot A U)
      rw [show deriv E u=_ from B.deriv]
      have H:=tip_growth (Y:=Y) (D:=D) (K:=K) (c:=c) ha hot causal U
      have z:0≤tipCap a K c*tipEnergy Y D u+rate a K c u s (Y u) (D u):=by linarith
      simpa only [mul_one,←mul_add,mul_comm (tipCap a K c) (Real.exp (tipCap a K c*u)),mul_assoc] using
        mul_nonneg (Real.exp_pos (tipCap a K c*u)).le z
  intro u U
  have B:=m U (show (1:ℝ)∈Icc 0 1 by norm_num) U.2
  have R:E 1=0:=by simp [E,tipEnergy,tip]
  rw [R] at B
  have y:0≤normSq (Y u):=normSq_nonneg _
  have d:0≤(1-u)*normSq (D u):=mul_nonneg (sub_nonneg.mpr U.2) (normSq_nonneg _)
  have H:tipEnergy Y D u≤0:=nonpos_of_mul_nonpos_right B (Real.exp_pos _)
  apply Complex.normSq_eq_zero.mp;unfold tipEnergy at H;linarith

end AdS4CFT3.Planar.Hydro.FiniteKStability
