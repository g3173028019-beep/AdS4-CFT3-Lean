import AdS4CFT3.MellinMixedKKInvisibleSevenMoments
/-!
# Divided-difference certificate for the seventh angular blind direction
As a polynomial in u=(1+t²)/2 the unobserved Legendre wave has degree
seven. At an exterior point w>1 its Stieltjes transform against the flat
angular law can be reduced to the transform of its *square*: the
divided difference has degree only six and integrates to zero against
the mode. This proves a sign result, not merely a Taylor coefficient.
-/
namespace AdS4CFT3.MellinMixedKKAngularDividedDifference
open MeasureTheory Finset
open scoped Interval
open MellinMixedKKSeventhAngularMode (mode leg)
open MellinMixedKKInvisibleSevenMoments (u)
noncomputable section
def poly (w:ℝ) : ℝ := (-251701/8)+w*((5037165/16)+w*(-1336965+w*((49979405/16)+w*((-34695045/8)+w*((57255303/16)+w*((-6500375/4)+w*((5014575/16))))))))
def coeff (w:ℝ) : Fin 7 → ℝ := ![(5037165/16)+w*(-1336965+w*((49979405/16)+w*((-34695045/8)+w*((57255303/16)+w*((-6500375/4)+w*((5014575/16))))))),
    -1336965+w*((49979405/16)+w*((-34695045/8)+w*((57255303/16)+w*((-6500375/4)+w*((5014575/16)))))),
    (49979405/16)+w*((-34695045/8)+w*((57255303/16)+w*((-6500375/4)+w*((5014575/16))))),
    (-34695045/8)+w*((57255303/16)+w*((-6500375/4)+w*((5014575/16)))),
    (57255303/16)+w*((-6500375/4)+w*((5014575/16))),
    (-6500375/4)+w*((5014575/16)),
    (5014575/16)]
def divided (w y:ℝ) : ℝ := ∑i:Fin 7,coeff w i*y^(i:ℕ)
theorem source (t:ℝ) : poly (u t)=mode t := by
  norm_num [poly,u,mode,leg];ring
theorem difference (w y:ℝ) : poly w - poly y=(w-y)*divided w y := by
  norm_num [poly,divided,coeff,Fin.sum_univ_succ];ring
theorem at_one (w:ℝ) :
    poly w=1+105*(w-1)+5355/2*(w-1)^2+56525/2*(w-1)^3+
      1187025/8*(w-1)^4+3276189/8*(w-1)^5+9100525/16*(w-1)^6+5014575/16*(w-1)^7 := by
  unfold poly;ring
theorem exterior {w:ℝ} (hw:1≤w) : 0<poly w := by rw [at_one];positivity [sub_nonneg.mpr hw]

theorem overlap {n:ℕ} (hn:n≤6) : (∫t in (0:ℝ)..1,mode t*(u t)^n)=0 := by
  let R:=MellinMixedKKInvisibleSevenMoments.source
  let A:=MellinMixedKKInvisibleSevenMoments.angle
  have E:(fun t:ℝ=>mode t*(u t)^n)=MellinMixedKKAngularMomentPrimitive.eval
    (MellinMixedKKAngularMomentPrimitive.product R (MellinMixedKKAngularMomentPrimitive.power A n)):=by
    funext t
    rw [MellinMixedKKAngularMomentPrimitive.eval_product,MellinMixedKKAngularMomentPrimitive.eval_power]
    rw [MellinMixedKKInvisibleSevenMoments.source_eval,MellinMixedKKInvisibleSevenMoments.angle_eval]
  rw [E,MellinMixedKKAngularMomentPrimitive.zeroth]
  change (MellinMixedKKInvisibleSevenMoments.delta n:ℝ)=0
  rw [MellinMixedKKInvisibleSevenMoments.silent_table ⟨n,by omega⟩];norm_num
theorem orthogonal (c:Fin 7→ℝ) :
    (∫t in (0:ℝ)..1,mode t*(∑i:Fin 7,c i*(u t)^(i:ℕ)))=0 := by
  let f (i:Fin 7) (t:ℝ):=c i*(mode t*(u t)^(i:ℕ))
  have I (i:Fin 7) : IntervalIntegrable (f i) volume 0 1 := by
    have M:Continuous mode:=leg.continuous
    have U:Continuous u:=by unfold u;fun_prop
    exact ((continuous_const (y:=c i)).mul (M.mul (U.pow (i:ℕ)))).intervalIntegrable _ _
  have E:(fun t:ℝ=>mode t*(∑i:Fin 7,c i*(u t)^(i:ℕ))) = (fun t=>∑i:Fin 7,f i t):=by
    funext t;rw [mul_sum];apply sum_congr rfl;intro i _;unfold f;ring
  rw [E,intervalIntegral.integral_finsetSum (fun i _=>I i)]
  apply sum_eq_zero;intro i _
  unfold f
  rw [intervalIntegral.integral_const_mul,overlap (by have:=i.isLt;omega),mul_zero]
theorem divided_zero (w:ℝ) : (∫t in (0:ℝ)..1,mode t*divided w (u t))=0 :=orthogonal (coeff w)
theorem quadratic_norm : (∫t in (0:ℝ)..1,mode t*mode t)=1/29 := by
  have E:(fun t:ℝ=>mode t*mode t)=MellinMixedKKAngularMomentPrimitive.eval
    (MellinMixedKKAngularMomentPrimitive.product MellinMixedKKInvisibleSevenMoments.source
      MellinMixedKKInvisibleSevenMoments.source):=by
    funext t;rw [MellinMixedKKAngularMomentPrimitive.eval_product,MellinMixedKKInvisibleSevenMoments.source_eval]
  rw [E,MellinMixedKKAngularMomentPrimitive.zeroth,MellinMixedKKInvisibleSevenMoments.squared_norm];norm_num
end
end AdS4CFT3.MellinMixedKKAngularDividedDifference
