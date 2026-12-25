import AdS4CFT3.MABJMMagneticMap
/-! Quadratic inverse of the positive magnetic flux map. The two
roots merge at the first discriminant zero. Crucially a path
with one upper root starts below sum=1 for small positive p,
whereas the adjacent path with two upper roots starts above.
This supplies an analytical existence argument across the
entire positive flux simplex, beyond pointwise numerical checks. -/
noncomputable section
namespace AdS4CFT3.MABJM.Magnetic
open Real Set Filter
open scoped Topology

def disc (v p:ℝ):ℝ:=(1-p)^2-4*p*v
def lowerRoot (v p:ℝ):ℝ:=(1-p-sqrt (disc v p))/2
def upperRoot (v p:ℝ):ℝ:=(1-p+sqrt (disc v p))/2

theorem disc_zero (v:ℝ):disc v 0=1:=by norm_num [disc]

theorem disc_cont (v:ℝ):Continuous (disc v):=by unfold disc;fun_prop
theorem lower_cont (v:ℝ):Continuous (lowerRoot v):=by unfold lowerRoot disc;fun_prop
theorem upper_cont (v:ℝ):Continuous (upperRoot v):=by unfold upperRoot disc;fun_prop

theorem disc_decreasing {v p q:ℝ}(hv:0<v)(hp:p∈Icc 0 (1/3))(hq:q∈Icc p (1/3)):
    disc v q≤disc v p:=by
  unfold disc
  have a:0≤q-p:=sub_nonneg.mpr hq.1
  have b:0≤2-p-q+4*v:=by linarith [hp.2,hq.2]
  nlinarith [mul_nonneg a b]

theorem disc_first_zero {v:ℝ}(hv:1/3≤v):
    ∃ p∈Ioc 0 (1/3),disc v p=0:=by
  have a:disc v (1/3)≤0:=by unfold disc;nlinarith
  have b:0≤disc v 0:=by simp [disc_zero]
  have h:0∈disc v '' Icc 0 (1/3):=intermediate_value_Icc' (by norm_num) (disc_cont v).continuousOn ⟨a,b⟩
  obtain ⟨p,hp,hp0⟩:=h
  have pos:0<p:=lt_of_le_of_ne hp.1 (fun e=>by rw [←e,disc_zero] at hp0;norm_num at hp0)
  exact ⟨p,⟨pos,hp.2⟩,hp0⟩

theorem disc_other_nonneg {u v p q:ℝ}(hu:0<u)(hv:v≤u)(hp:p∈Icc 0 q)
    (hq:q∈Ioc 0 (1/3))(hz:disc u q=0):0≤disc v p:=by
  have h1:disc u q≤disc u p:=disc_decreasing hu ⟨hp.1,hp.2.trans hq.2⟩ ⟨hp.2,hq.2⟩
  have h2:disc u p≤disc v p:=by unfold disc;nlinarith [mul_nonneg hp.1 (sub_nonneg.mpr hv)]
  exact (hz ▸ h1).trans h2

theorem roots_zero (v:ℝ):lowerRoot v 0=0 ∧ upperRoot v 0=1:=by norm_num [lowerRoot,upperRoot,disc_zero]

theorem roots_positive {v p:ℝ}(hv:0<v)(hp:p∈Ioc 0 (1/3))(hd:0≤disc v p):
    0<lowerRoot v p ∧ 0<upperRoot v p:=by
  have r:0<1-p:=by linarith [hp.2]
  have s:=sq_sqrt hd
  have sl:sqrt (disc v p)<1-p:=by
    apply (sq_lt_sq₀ (sqrt_nonneg _) r.le).mp
    rw [s]
    unfold disc
    nlinarith [mul_pos hp.1 hv]
  unfold lowerRoot upperRoot
  exact ⟨div_pos (sub_pos.mpr sl) (by norm_num),div_pos (add_pos_of_pos_of_nonneg r (sqrt_nonneg _)) (by norm_num)⟩

theorem roots_equation {v p:ℝ}(hd:0≤disc v p):
    lowerRoot v p*(1-p-lowerRoot v p)=p*v ∧ upperRoot v p*(1-p-upperRoot v p)=p*v:=by
  have s:=sq_sqrt hd
  unfold lowerRoot upperRoot
  unfold disc at s ⊢
  constructor <;>nlinarith

theorem lower_deriv_zero (v:ℝ):HasDerivAt (lowerRoot v) v 0:=by
  have D:HasDerivAt (disc v) (-2-4*v) 0:=by
    unfold disc
    convert (((hasDerivAt_id' (0:ℝ)).const_sub 1).pow 2).fun_sub
      (((hasDerivAt_id' (0:ℝ)).const_mul 4).mul_const v) using 1 <;> norm_num <;> ring
  have h:=D.sqrt (by rw [disc_zero];norm_num)
  unfold lowerRoot
  convert (((hasDerivAt_id' (0:ℝ)).const_sub 1).fun_sub h).div_const 2 using 1
  rw [disc_zero]
  norm_num;ring

theorem upper_deriv_zero (v:ℝ):HasDerivAt (upperRoot v) (-1-v) 0:=by
  have e:upperRoot v=(fun p=>1-p-lowerRoot v p):=by funext p;unfold upperRoot lowerRoot;ring
  rw [e]
  convert ((hasDerivAt_id' (0:ℝ)).const_sub 1).fun_sub (lower_deriv_zero v) using 1

def sumSingle (u v w p:ℝ):ℝ:=lowerRoot u p+upperRoot v p+lowerRoot w p
def sumDouble (u v w p:ℝ):ℝ:=upperRoot u p+upperRoot v p+lowerRoot w p

theorem single_zero (u v w:ℝ):sumSingle u v w 0=1:=by simp [sumSingle,(roots_zero u).1,(roots_zero v).2,(roots_zero w).1]
theorem double_zero (u v w:ℝ):sumDouble u v w 0=2:=by norm_num [sumDouble,(roots_zero u).2,(roots_zero v).2,(roots_zero w).1]
theorem terminal_equal {u v w p:ℝ}(h:disc u p=0):sumSingle u v w p=sumDouble u v w p:=by
  unfold sumSingle sumDouble lowerRoot upperRoot
  rw [h,sqrt_zero];ring

theorem single_cont (u v w:ℝ):Continuous (sumSingle u v w):=
  ((lower_cont u).add (upper_cont v)).add (lower_cont w)
theorem double_cont (u v w:ℝ):Continuous (sumDouble u v w):=
  ((upper_cont u).add (upper_cont v)).add (lower_cont w)

theorem single_initial_slope {u v w:ℝ}(h:u+v+w=1):
    HasDerivAt (sumSingle u v w) (-2*v) 0:=by
  unfold sumSingle
  convert (((lower_deriv_zero u).fun_add (upper_deriv_zero v)).fun_add (lower_deriv_zero w)) using 1
  linarith

theorem single_starts_below {u v w p:ℝ}(hv:0<v)(h:u+v+w=1)(hp:0<p):
    ∃ q∈Ioo 0 p,sumSingle u v w q<1:=by
  have e:HasDerivAt (fun q=>1-sumSingle u v w q) (2*v) 0:=by
    convert (single_initial_slope h).const_sub 1 using 1 <;>ring
  have ss:=positive_right_of_deriv (f:=fun q=>1-sumSingle u v w q) (by rw [single_zero];ring) e (by positivity)
  have before:∀ᶠ q in 𝓝[>] (0:ℝ),q<p:=nhdsWithin_le_nhds (Iio_mem_nhds hp)
  obtain ⟨q,⟨h1,h2⟩,h3⟩:=(ss.and (self_mem_nhdsWithin (a:=0) (s:=Ioi 0))).and before |>.exists
  exact ⟨q,⟨h2,h3⟩,sub_pos.mp h1⟩

#print axioms disc_first_zero
#print axioms single_initial_slope
#print axioms single_starts_below
end AdS4CFT3.MABJM.Magnetic
