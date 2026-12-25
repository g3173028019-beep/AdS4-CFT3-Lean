import AdS4CFT3.HydroElectricRNFiniteKPolarEinsteinPropagationCore
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
/-!
# Actual derivative interpretation of the polar transport jets

The compatibility algebra is connected to genuine radial
functions. The background, original components and invariant
forcing are all differentiated in their actual radius, with
both invariant second derivatives supplied by the true
coupled equation. No independent freely chosen jets are
introduced. The scalar residuals therefore satisfy the
closed homogeneous propagation ODE.
-/
noncomputable section
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat

structure Profile where
  a : ℂ
  q : ℂ
  w : ℂ
  f : ℝ→ℂ
  H : ℝ→ℂ
  S : ℝ→ℂ
  Y : ℝ→ℂ
  T : ℝ→ℂ
  X : ℝ→ℂ
  t : ℝ→ℂ
  l : ℝ→ℂ
  Φ : ℝ→ℂ
  Φd : ℝ→ℂ
  V : ℝ→ℂ
  Vd : ℝ→ℂ

def Profile.b (A:Profile) (u:ℝ):Background:=⟨A.a,A.q,A.w,u,A.f u,A.H u⟩
def Profile.p (A:Profile) (u:ℝ):State:=
  ⟨A.S u,A.Y u,A.T u,A.X u,A.t u,A.l u,A.Φ u,A.Φd u,A.V u,A.Vd u⟩
def Profile.d (A:Profile) (u:ℝ):State:=first (A.b u) (A.p u)
def Profile.e (A:Profile) (u:ℝ):Second:=second (A.b u) (A.p u)
def Profile.C (A:Profile) (u:ℝ):ℂ:=compatC (A.b u) (A.p u)
def Profile.D (A:Profile) (u:ℝ):ℂ:=compatD (A.b u) (A.p u)

structure ActualJet (A:Profile) (u:ℝ):Prop where
  regular : Nonzero (A.b u)
  fd : HasDerivAt A.f (A.b u).fp u
  Hd : HasDerivAt A.H (A.b u).Hd u
  Sd : HasDerivAt A.S (A.d u).S u
  Yd : HasDerivAt A.Y (A.d u).Y u
  Td : HasDerivAt A.T (A.d u).T u
  Xd : HasDerivAt A.X (A.d u).X u
  td : HasDerivAt A.t (A.d u).t u
  ld : HasDerivAt A.l (A.d u).l u
  φd : HasDerivAt A.Φ (A.d u).Φ u
  φdd : HasDerivAt A.Φd (A.d u).Φd u
  vd : HasDerivAt A.V (A.d u).V u
  vdd : HasDerivAt A.Vd (A.d u).Vd u

lemma clockD (u:ℝ):HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=Complex.ofRealCLM.hasDerivAt

lemma ActualJet.fpD {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.b r).fp) (A.b u).fpp u:=by
  apply ((clockD u).mul ((hasDerivAt_const u (A.a*A.q^2)).sub J.Hd)).congr_deriv
  dsimp [Profile.b,Background.fp,Background.Hd,Background.fpp,Background.K] at *
  have n:(u:ℂ)≠0:=J.regular.x
  field_simp [n]
  ring

lemma ActualJet.Hdd {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.b r).Hd) (A.b u).Hdd u:=by
  have n:(u:ℂ)≠0:=J.regular.x
  apply ((((J.Hd.sub (hasDerivAt_const u (A.a*A.q^2))).fun_div (clockD u) n).sub
    ((clockD u).const_mul (4*A.a)))).congr_deriv
  dsimp [Profile.b,Background.Hd,Background.Hdd,Background.K] at *
  field_simp [n]
  ring

lemma ActualJet.Wd {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.p r).W (A.b r)) ((A.d u).W (A.b u)) u:=
  (J.td.const_mul A.q).add (J.ld.const_mul A.w)

lemma ActualJet.sumSlopeD {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.d r).S) (A.e u).S u:=by
  have N:(A.f u)≠0:=J.regular.f
  have P:=((clockD u).mul J.Hd).fun_div J.fd N
  have Q:=((clockD u).mul J.φd).sub J.Yd
  apply (P.mul Q).congr_deriv
  change _=( ((A.H u+(u:ℂ)*(A.b u).Hd)*A.f u-(u:ℂ)*A.H u*(A.b u).fp)/(A.f u)^2*
      ((u:ℂ)*A.Φ u-A.Y u)+(u:ℂ)*A.H u/A.f u*(A.Φ u+(u:ℂ)*A.Φd u-(A.d u).Y))
  -- The Φ slope in the first-order invariant state is exactly Φ'.
  have h:(A.d u).Φ=A.Φd u:=rfl
  rw [h]
  simp only [Pi.mul_apply,Pi.sub_apply]
  ring

lemma ActualJet.ySlopeD {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.d r).Y) (A.e u).Y u:=by
  have N:(A.f u)≠0:=J.regular.f
  apply (((J.vdd.div_const A.a).add (J.sumSlopeD.div_const 2)).add
    ((J.Wd.const_mul A.q).fun_div J.fd N)).congr_deriv
  -- Directly compare the product-rule expansion with second.Y.
  change _=(A.d u).Vd/A.a+(A.e u).S/2+A.q*(A.d u).W (A.b u)/A.f u-
    A.q*(A.p u).W (A.b u)*(A.b u).fp/(A.f u)^2
  field_simp [N]
  ring

lemma ActualJet.xSlopeD {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.d r).X) (A.e u).X u:=by
  have N:(A.f u)≠0:=J.regular.f
  have B:=J.fpD.fun_div J.fd N
  have U:=J.Xd.add (J.Sd.const_mul (A.w/(2*A.q)))
  have h:=((B.mul U).sub (J.sumSlopeD.const_mul (A.w/A.q)))
  apply h.congr_deriv
  change _=(A.b u).fpp/A.f u*(A.X u+A.w/(2*A.q)*A.S u)-
    A.w/(2*A.q)*(A.b u).fp/A.f u*(A.d u).S-A.w/A.q*(A.e u).S
  have e:(A.d u).X=(A.b u).fp/A.f u*(A.X u+A.w/(2*A.q)*A.S u)-
      A.w/A.q*(A.d u).S:=rfl
  rw [e]
  simp only [Pi.add_apply]
  have qn:A.q≠0:=J.regular.q
  field_simp [N,qn]
  ring

lemma ActualJet.tSlopeD {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt (fun r=>(A.d r).T) (A.e u).T u:=by
  have N:(A.f u)≠0:=J.regular.f
  have qn:A.q≠0:=J.regular.q
  have Xcoef:HasDerivAt (fun r=>A.w/(A.q*A.f r))
      (-A.w*(A.b u).fp/(A.q*(A.f u)^2)) u:=by
    apply ((hasDerivAt_const u A.w).fun_div (J.fd.const_mul A.q) (mul_ne_zero qn N)).congr_deriv
    field_simp [N,qn]
    ring
  have Tcoef:HasDerivAt (fun r=>(A.b r).fp/(2*A.f r))
      (((A.b u).fpp*A.f u-(A.b u).fp^2)/(2*(A.f u)^2)) u:=by
    apply (J.fpD.fun_div (J.fd.const_mul 2) (mul_ne_zero (by norm_num) N)).congr_deriv
    field_simp [N] <;> ring
  have Wcoef:HasDerivAt (fun r:ℝ=>(r:ℂ)^2/A.f r)
      (2*(u:ℂ)/A.f u-(u:ℂ)^2*(A.b u).fp/(A.f u)^2) u:=by
    apply (((clockD u).pow 2).fun_div J.fd N).congr_deriv
    simp only [Pi.pow_apply]
    field_simp [N] <;> ring
  have T:=(((Xcoef.mul J.xSlopeD).sub (Tcoef.mul J.Td)).sub
    ((Wcoef.mul J.Wd).const_mul (4/A.q))).sub J.ySlopeD
  apply (T.congr_of_eventuallyEq ?_).congr_deriv
  · change _=A.w/(A.q*A.f u)*(A.e u).X-A.w*(A.b u).fp/(A.q*(A.f u)^2)*(A.d u).X-
      ((A.b u).fpp*A.f u-(A.b u).fp^2)/(2*(A.f u)^2)*A.T u-
      (A.b u).fp/(2*A.f u)*(A.d u).T-
      4/A.q*((2*(u:ℂ)/A.f u-(u:ℂ)^2*(A.b u).fp/(A.f u)^2)*(A.p u).W (A.b u)+
        (u:ℂ)^2/A.f u*(A.d u).W (A.b u))-(A.e u).Y
    ring
  · filter_upwards [] with r
    change A.w/(A.q*A.f r)*(A.d r).X-(A.b r).fp/(2*A.f r)*A.T r-
      4*(r:ℂ)^2*(A.p r).W (A.b r)/(A.q*A.f r)-(A.d r).Y =
      A.w/(A.q*A.f r)*(A.d r).X-(A.b r).fp/(2*A.f r)*A.T r-
      4/A.q*((r:ℂ)^2/A.f r*(A.p r).W (A.b r))-(A.d r).Y
    ring

/-- C's derivative is an actual differentiation of the physical
compatibility function, rather than a formal state-space derivative. -/
lemma ActualJet.C_product_rule {A:Profile} {u:ℝ} (J:ActualJet A u):
    HasDerivAt A.C (cDerivative (A.b u) (A.p u)) u:=by
  have F:(A.f u)≠0:=J.regular.f
  have h:=J.Hdd.mul J.φd |>.add (J.Hd.mul J.φdd)
  have Q:HasDerivAt (fun r=>(A.b r).Hd*A.Φ r+A.H r*A.Φd r)
      ((A.b u).Hdd*A.Φ u+2*(A.b u).Hd*A.Φd u+A.H u*(A.d u).Φd) u:=by
    apply h.congr_deriv
    have e:(A.d u).Φ=A.Φd u:=rfl
    rw [e]
    ring
  have Hcoef:=J.Hd.fun_div J.fd F
  have D:=((((((clockD u).mul Q).sub (J.sumSlopeD.const_mul (A.a*A.q^2/2))).sub
    ((J.Hd.mul J.vdd).div_const A.a)).sub ((Hcoef.mul J.Wd).const_mul A.q)).add
    (((clockD u).mul J.vd).const_mul 4))
  apply (D.congr_of_eventuallyEq ?_).congr_deriv
  · change _=(A.b u).Hd*A.Φ u+A.H u*A.Φd u+
      (u:ℂ)*((A.b u).Hdd*A.Φ u+2*(A.b u).Hd*A.Φd u+A.H u*(A.d u).Φd)-
      (A.a*A.q^2)/2*(A.e u).S-((A.b u).Hd*A.Vd u+A.H u*(A.d u).Vd)/A.a-
      A.q*((A.b u).Hd*A.f u-A.H u*(A.b u).fp)/(A.f u)^2*(A.p u).W (A.b u)-
      A.H u*A.q/A.f u*(A.d u).W (A.b u)+4*A.V u+4*(u:ℂ)*A.Vd u
    have e:(A.d u).V=A.Vd u:=rfl
    rw [e]
    ring
  · filter_upwards [] with r
    change (r:ℂ)*((A.b r).Hd*A.Φ r+A.H r*A.Φd r)-A.a*A.q^2/2*(A.d r).S-
      A.H r*A.Vd r/A.a-A.H r*A.q*(A.p r).W (A.b r)/A.f r+4*(r:ℂ)*A.V r =
      (r:ℂ)*((A.b r).Hd*A.Φ r+A.H r*A.Φd r)-A.a*A.q^2/2*(A.d r).S-
      A.H r*A.Vd r/A.a-A.q*(A.H r/A.f r*(A.p r).W (A.b r))+4*((r:ℂ)*A.V r)
    ring

end AdS4CFT3.Planar.Hydro.FiniteKStability.Polar.ComponentCompat
