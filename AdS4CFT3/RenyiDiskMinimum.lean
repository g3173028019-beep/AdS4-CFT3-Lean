import AdS4CFT3.RenyiDiskJacobi
/-! # The disk Jacobi solution minimizes the actual mode energy
On every compact annulus the endpoint-fixed energy difference is exactly the
positive energy of the difference. This proves stability against arbitrary
smooth compactly supported variations, not merely the stationary equation. -/
noncomputable section
namespace AdS4CFT3.Renyi.Disk
open Real Set
def E(n x u v:ℝ):=p x*v^2+n^2*w x*u^2
lemma E_nonneg {x:ℝ}(h0:0<x)(h1:x<1)(n u v:ℝ):0≤E n x u v:=by
  have:=gap h0.le h1;unfold E p w;positivity
theorem minimizes(n:ℝ){a b:ℝ}(ha:0<a)(hab:a≤b)(hb:b<1)(e de:ℝ→ℝ)
    (d:∀x∈uIcc a b,HasDerivAt e (de x) x)(dc:ContinuousOn de (uIcc a b))(za:e a=0)(zb:e b=0):
    (∫x in a..b,E n x (U n x+e x) (deriv (U n) x+de x))-
       (∫x in a..b,energy n x)=(∫x in a..b,E n x (e x) (de x)) ∧
    (∫x in a..b,energy n x)≤(∫x in a..b,E n x (U n x+e x) (deriv (U n) x+de x)):=by
  have domain(x)(hx:x∈uIcc a b):0<x ∧ x<1:=by rw [uIcc_of_le hab] at hx;exact ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have dh:ContinuousOn e (uIcc a b):=fun x hx=>(d x hx).continuousAt.continuousWithinAt
  let cross:=fun x=>2*(de x*J n x+e x*(n^2*w x*U n x))
  have cc:ContinuousOn cross (uIcc a b):=by
    intro x hx;obtain ⟨h0,h1⟩:=domain x hx
    have j:ContinuousWithinAt (J n) (uIcc a b) x:=(JD n h0 h1).continuousAt.continuousWithinAt
    have u:ContinuousWithinAt (U n) (uIcc a b) x:=(UD n h0.le h1).continuousAt.continuousWithinAt
    have d':=dc x hx;have e':=dh x hx
    unfold cross w;fun_prop (disch:=first | exact dc x hx | exact dh x hx | exact mul_ne_zero (pow_ne_zero 2 h0.ne') (gap h0.le h1).ne')
  have cf:∫x in a..b,cross x=0:=by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x=>2*(e x*J n x))
      (fun x hx=>by obtain ⟨a,b⟩:=domain x hx;apply (((d x hx).fun_mul (JD n a b)).const_mul 2).congr_deriv;unfold cross;ring) cc.intervalIntegrable,za,zb];ring
  have ce:ContinuousOn (fun x=>E n x (e x) (de x)) (uIcc a b):=by
    intro x hx;obtain ⟨h0,h1⟩:=domain x hx;have d':=dc x hx;have e':=dh x hx;unfold E p w
    fun_prop (disch:=first | exact dc x hx | exact dh x hx | exact pow_ne_zero 2 h0.ne' | exact mul_ne_zero (pow_ne_zero 2 h0.ne') (gap h0.le h1).ne')
  have cu:ContinuousOn (energy n) (uIcc a b):=by
    intro x hx;obtain ⟨a,b⟩:=domain x hx;exact (energy_cont n a b).continuousWithinAt
  have si:IntervalIntegrable (fun x=>energy n x+E n x (e x) (de x)) MeasureTheory.volume a b:=(cu.add ce).intervalIntegrable
  have eq:(∫x in a..b,E n x (U n x+e x) (deriv (U n) x+de x))=
      (∫x in a..b,energy n x)+(∫x in a..b,E n x (e x) (de x)):=by
    rw [←intervalIntegral.integral_add cu.intervalIntegrable ce.intervalIntegrable,←add_zero (∫x in a..b,energy n x+E n x (e x) (de x)),←cf,
       ←intervalIntegral.integral_add si cc.intervalIntegrable]
    apply intervalIntegral.integral_congr;intro x hx;obtain ⟨a,b⟩:=domain x hx
    dsimp only [E,energy,cross];rw [←current n a b];ring
  have le:0≤∫x in a..b,E n x (e x) (de x):=by
    apply intervalIntegral.integral_nonneg hab;intro x hx
    exact E_nonneg (ha.trans_le hx.1) (hx.2.trans_lt hb) _ _ _
  rw [eq];constructor <;> linarith
end AdS4CFT3.Renyi.Disk
