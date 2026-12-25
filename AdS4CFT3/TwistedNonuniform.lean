import AdS4CFT3.TwistedLattice
/-! # Quantitative stability of microscopic Bethe interactions on a nonuniform mesh
The separations and amplitudes at every finite neighbouring pair can vary.
A common lower slope c makes the radial kernel coercive; quadratic position
errors and linear amplitude errors give an explicit uniform O(ε) estimate.
This module bounds actual finite sums, not continuum integrals. -/
noncomputable section
namespace AdS4CFT3.Twisted
open Finset Filter Set
open scoped Topology
private lemma decay_ordered {x y t:ℝ}(ht:t≤x)(h:x≤y):
    |Real.exp (-x)-Real.exp (-y)|≤|x-y| *Real.exp (-t):=by
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
    abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  calc
    _=(1-Real.exp (x-y))*Real.exp (-x):=by
      rw [sub_mul,one_mul,←Real.exp_add];congr 2;ring
    _≤(y-x)*Real.exp (-t):=by
      apply mul_le_mul _ (Real.exp_le_exp.mpr (neg_le_neg ht)) (Real.exp_pos _).le (sub_nonneg.mpr h)
      linarith [Real.add_one_le_exp (x-y)]
theorem decay_stability {x y t:ℝ}(hx:t≤x)(hy:t≤y):
    |Real.exp (-x)-Real.exp (-y)|≤|x-y| *Real.exp (-t):=by
  rcases le_total x y with h|h
  · exact decay_ordered hx h
  · rw [abs_sub_comm,abs_sub_comm x y];exact decay_ordered hy h
def momentMajor (j:ℕ)(b:ℝ):ℝ:=j.factorial/(b/2)^j
private theorem moment_decay (j:ℕ){b s:ℝ}(hb:0<b)(hs:0≤s):
    s^j*Real.exp (-b*s)≤momentMajor j b*Real.exp (-(b/2)*s):=by
  have hbp:0<b/2:=by positivity
  have hfac:0<(j.factorial:ℝ):=by positivity
  have hh:=Real.pow_div_factorial_le_exp ((b/2)*s) (mul_nonneg hbp.le hs) j
  rw [div_le_iff₀ hfac,mul_pow] at hh
  have hs':s^j≤momentMajor j b*Real.exp ((b/2)*s):=by
    unfold momentMajor;rw [div_mul_eq_mul_div,le_div_iff₀ (pow_pos hbp j)];nlinarith [hh]
  calc
    _≤(momentMajor j b*Real.exp ((b/2)*s))*Real.exp (-b*s):=by gcongr
    _= _:=by rw [mul_assoc,←Real.exp_add];congr 2;ring
def sample (h:ℝ)(j:ℕ):ℝ:=h*((j:ℝ)+1)
def finiteMoment (j:ℕ)(b h:ℝ)(m:ℕ):ℝ:=h*∑l∈range m,(sample h l)^j*Real.exp (-b*sample h l)
theorem finite_moment_bound (j:ℕ){b h:ℝ}(hb:0<b)(hh:0<h)(m:ℕ):
    finiteMoment j b h m≤momentMajor j b*(1/(b/2)):=by
  have hC:0≤momentMajor j b:=by unfold momentMajor;positivity
  calc
    _≤h*∑l∈range m,momentMajor j b*Real.exp (-(b/2)*sample h l):=by
      unfold finiteMoment;apply mul_le_mul_of_nonneg_left _ hh.le;apply Finset.sum_le_sum;intro i _;apply moment_decay j hb;unfold sample;positivity
    _=momentMajor j b*meshMass (b/2) h m:=by
      rw [mesh_as_exponentials,←Finset.mul_sum]
      have eq (i:ℕ): -(b/2)*sample h i= -(b/2)*h*(i+1):=by unfold sample;ring
      simp_rw [eq];ring
    _≤ _:=mul_le_mul_of_nonneg_left (mesh_bounds (by positivity) hh m).2 hC
def movingMode (h:ℝ)(m:ℕ)(A Y:ℕ→ℝ)(b:ℝ):ℝ:=
  h*∑j∈range m,A j*Real.exp (-b*Y j)
def driftMajor (b c L M K:ℝ):ℝ:=
  L*(momentMajor 1 (b*c)*(1/(b*c/2)))+
    M*b*K*(momentMajor 2 (b*c)*(1/(b*c/2)))
theorem moving_mode_error {h ε b c D L K A₀:ℝ}{A Y:ℕ→ℝ}{m:ℕ}
    (hh:0<h)(hε:0≤ε)(hb:0<b)(hc:0<c)(hd:c≤D)(hL:0≤L)(hK:0≤K)
    (low:∀j<m,c*sample h j≤Y j)
    (place:∀j<m,|Y j-D*sample h j|≤K*ε*(sample h j)^2)
    (ampl:∀j<m,|A j-A₀|≤L*ε*sample h j):
    |movingMode h m A Y b -A₀*meshMass (b*D) h m|≤ε*driftMajor b c L |A₀| K:=by
  let S:=sample h
  have hs (j:ℕ):0≤S j:=by dsimp [S,sample];positivity
  have per (j:ℕ)(hj:j<m):
      |A j*Real.exp (-b*Y j)-A₀*Real.exp (-(b*D)*S j)|≤
      L*ε*((S j)^1*Real.exp (-(b*c)*S j))+
      |A₀| *b*K*ε*((S j)^2*Real.exp (-(b*c)*S j)):=by
    have lb1:b*c*S j≤b*Y j:=by rw [mul_assoc];exact mul_le_mul_of_nonneg_left (low j hj) hb.le
    have hsj:0≤S j:=hs j
    have lb2:b*c*S j≤b*D*S j:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hb.le) hsj
    have e1:Real.exp (-b*Y j)≤Real.exp (-(b*c)*S j):=by apply Real.exp_le_exp.mpr;linarith
    have e2:|Real.exp (-b*Y j)-Real.exp (-(b*D)*S j)|≤
        (b*(K*ε*(S j)^2))*Real.exp (-(b*c)*S j):=by
      simp only [neg_mul]
      apply (decay_stability lb1 lb2).trans
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [show b*Y j-b*D*S j=b*(Y j-D*S j) by ring,abs_mul,abs_of_pos hb]
      exact mul_le_mul_of_nonneg_left (place j hj) hb.le
    calc
      _=|(A j-A₀)*Real.exp (-b*Y j)+A₀*(Real.exp (-b*Y j)-Real.exp (-(b*D)*S j))|:=by congr 1;ring
      _≤|(A j-A₀)*Real.exp (-b*Y j)|+|A₀*(Real.exp (-b*Y j)-Real.exp (-(b*D)*S j))|:=abs_add_le _ _
      _≤(L*ε*S j)*Real.exp (-(b*c)*S j)+|A₀| *((b*(K*ε*(S j)^2))*Real.exp (-(b*c)*S j)):=by
        rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact add_le_add (mul_le_mul (ampl j hj) e1 (Real.exp_pos _).le (by positivity))
          (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
      _= _:=by ring
  have asMesh:meshMass (b*D) h m=h*∑j∈range m, Real.exp (-(b*D)*S j):=by
    rw [mesh_as_exponentials];congr 1;apply Finset.sum_congr rfl;intro i _;congr 1;dsimp [S,sample];ring
  rw [movingMode,asMesh,show A₀*(h*∑j∈range m, Real.exp (-(b*D)*S j))=
    h*(∑j∈range m,A₀*Real.exp (-(b*D)*S j)) by rw [←Finset.mul_sum];ring,←mul_sub,←Finset.sum_sub_distrib,abs_mul,abs_of_pos hh]
  calc
    _≤h*∑j∈range m,|A j*Real.exp (-b*Y j)-A₀*Real.exp (-(b*D)*S j)|:=
      mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hh.le
    _≤h*∑j∈range m,(L*ε*((S j)^1*Real.exp (-(b*c)*S j))+
        |A₀| *b*K*ε*((S j)^2*Real.exp (-(b*c)*S j))):=by
      apply mul_le_mul_of_nonneg_left _ hh.le;apply Finset.sum_le_sum;intro i hi;exact per i (Finset.mem_range.mp hi)
    _=L*ε*finiteMoment 1 (b*c) h m + |A₀| *b*K*ε*finiteMoment 2 (b*c) h m:=by
      unfold finiteMoment;rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum];dsimp only [S];ring
    _≤L*ε*(momentMajor 1 (b*c)*(1/((b*c)/2)))+
       |A₀| *b*K*ε*(momentMajor 2 (b*c)*(1/((b*c)/2))):=by
      exact add_le_add (mul_le_mul_of_nonneg_left (finite_moment_bound 1 (mul_pos hb hc) hh m) (by positivity))
        (mul_le_mul_of_nonneg_left (finite_moment_bound 2 (mul_pos hb hc) hh m) (by positivity))
    _= _:=by unfold driftMajor;ring
#print axioms moving_mode_error
end AdS4CFT3.Twisted

