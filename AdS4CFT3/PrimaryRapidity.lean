import AdS4CFT3.PrimaryGenerator
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Finite-rapidity matrix elements of the true global AdS boost
An exact solution of the closed-generator evolution is identified with
the independently constructed global unitary group. -/
namespace AdS4CFT3.PrimaryRapidity
open HilbertPackets BoostBounds BoostAnalytic BoostUnitary BoostGroup BoostClosure BoostDeficiency BoostStone
open PrimaryAxis PrimaryTransport PrimaryGenerator Filter Set
open scoped Topology BigOperators InnerProductSpace
noncomputable section
set_option maxHeartbeats 650000
local instance (d : Dimension) : NormedSpace ℝ (H d) := BoostDynamics.realH d
local instance (priority := 2000) (d : Dimension) : Module ℝ (H d) := (BoostDynamics.realH d).toModule
local instance (d : Dimension) : IsScalarTower ℝ ℂ (H d) := IsScalarTower.restrictScalars ℝ ℂ (H d)

theorem graph_skew (d : Dimension) (i : Fin 3) (c : ℂ) {u v x y : H d}
    (hu : (u,v)∈G d i c) (hx : (x,y)∈G d i c) :
    inner ℂ v x = -inner ℂ u y := by
  have hc : IsClosed {w:F d | inner ℂ v w.1= -inner ℂ u w.2} :=
    isClosed_eq (continuous_const.inner continuous_fst) (continuous_const.inner continuous_snd).neg
  apply closure_minimal (s:=((G0 d i c):Set (F d))) _ hc hx
  rintro _ ⟨p,rfl⟩;exact weak_of_mem d i c hu p

theorem orbit_graph (d : Dimension) (i : Fin 3) {c : ℂ} (hc : ‖c‖≤1) (t : ℝ) (p : Boundary d) :
    ((boost d i hc t) (j d p),(boost d i hc t) (j d (T d i c p)))∈G d i c := by
  have h:=derivative_iff_graph d i hc ((boost d i hc t) (j d p)) ((boost d i hc t) (j d (T d i c p)))
  rw [BoostSelfAdjoint.closure_eq,BoostSelfAdjoint.closed_graph] at h
  apply h.mp
  let A:=((boost d i hc t).toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ
  have hd:=A.hasFDerivAt.comp_hasDerivAt 0 (BoostDynamics.generator d i hc p)
  apply hd.congr_of_eventuallyEq;apply Eventually.of_forall;intro s
  change (boost d i hc s * boost d i hc t) (j d p)=(boost d i hc t * boost d i hc s) (j d p)
  rw [←boost_add,←boost_add,add_comm]

/-- Uniqueness applies to arbitrary solved curves in the strong domain. -/
theorem unique (d : Dimension) (i : Fin 3) {c : ℂ} (hc : ‖c‖≤1) (f g : ℝ→H d)
    (hd : ∀ t,HasDerivAt f (g t) t) (hg : ∀ t,(f t,g t)∈G d i c) (t : ℝ) :
    f t=boost d i hc t (f 0) := by
  let U:=boost d i hc t
  suffices h : U.symm (f t)=f 0 by simpa [U] using congrArg U h
  apply UniformSpace.Completion.denseRange_coe.eq_of_inner_right ℂ;intro p
  change inner ℂ (j d p) (U.symm (f t))=inner ℂ (j d p) (f 0)
  rw [←U.inner_map_eq_flip]
  let F0 : ℝ→ℂ:=fun s=>inner ℂ (boost d i hc s (j d p)) (f s)
  have dd (s : ℝ) : HasDerivAt F0 0 s := by
    have h1:=move_derivative d i hc (BoostDynamics.generator d i hc p) s
    have h2:=h1.inner ℂ (hd s)
    apply h2.congr_deriv
    change inner ℂ (boost d i hc s (j d p)) (g s)+inner ℂ (boost d i hc s (j d (T d i c p))) (f s)=0
    rw [graph_skew d i c (orbit_graph d i hc s p) (hg s),add_neg_cancel]
  simpa only [F0,U,boost_zero,LinearIsometryEquiv.coe_one,id_eq] using
    (is_const_of_deriv_eq_zero (fun s=>(dd s).differentiableAt) (fun s=>(dd s).deriv) t 0)

def r (t : ℝ) := Real.tanh (t/2)
def pref (d : Dimension) (t : ℝ) := Real.cosh (t/2)^(-2*d.val)

theorem cosh_half_der (t : ℝ) :
    HasDerivAt (fun s:ℝ=>Real.cosh (s/2)) (Real.sinh (t/2)*(1/2)) t := by
  have ht : HasDerivAt (fun s:ℝ=>s/2) (1/2) t := (hasDerivAt_id t).div_const 2
  exact (Real.hasDerivAt_cosh (t/2)).comp (h:=fun s:ℝ=>s/2) t ht

theorem sinh_half_der (t : ℝ) :
    HasDerivAt (fun s:ℝ=>Real.sinh (s/2)) (Real.cosh (t/2)*(1/2)) t := by
  have ht : HasDerivAt (fun s:ℝ=>s/2) (1/2) t := (hasDerivAt_id t).div_const 2
  exact (Real.hasDerivAt_sinh (t/2)).comp (h:=fun s:ℝ=>s/2) t ht

theorem r_der (t : ℝ) : HasDerivAt r ((1-r t^2)/2) t := by
  have h:=(sinh_half_der t).fun_div (cosh_half_der t) (Real.cosh_pos (t/2)).ne'
  have hd : (Real.cosh (t/2)*(1/2)*Real.cosh (t/2)-Real.sinh (t/2)*(Real.sinh (t/2)*(1/2)))/Real.cosh (t/2)^2=(1-r t^2)/2 := by
    rw [r,Real.tanh_eq_sinh_div_cosh];field_simp [(Real.cosh_pos (t/2)).ne'] <;>ring
  exact (h.congr_deriv hd).congr_of_eventuallyEq (Eventually.of_forall fun s=>Real.tanh_eq_sinh_div_cosh (s/2))

theorem pref_der (d : Dimension) (t : ℝ) : HasDerivAt (pref d) (-d.val*r t*pref d t) t := by
  let p : ℝ := -2*d.val
  have h0 : HasDerivAt (fun x:ℝ=>x^p) (p*Real.cosh (t/2)^(p-1)) (Real.cosh (t/2)) :=
    Real.hasDerivAt_rpow_const (Or.inl (Real.cosh_pos (t/2)).ne')
  have h1 : HasDerivAt (fun s:ℝ=>Real.cosh (s/2)^p) ((p*Real.cosh (t/2)^(p-1))*(Real.sinh (t/2)*(1/2))) t :=
    h0.comp (h:=fun s:ℝ=>Real.cosh (s/2)) t (cosh_half_der t)
  have hd : ((p*Real.cosh (t/2)^(p-1))*(Real.sinh (t/2)*(1/2)))= -d.val*r t*pref d t := by
    rw [Real.rpow_sub_one (Real.cosh_pos _).ne',pref,r,Real.tanh_eq_sinh_div_cosh];dsimp [p];ring
  exact h1.congr_deriv hd

def ray (d : Dimension) (i : Fin 3) (t : ℝ) : H d := pref d t • V d i (r t)
def tangent (d : Dimension) (i : Fin 3) (t : ℝ) : H d :=
  pref d t • (((1-r t^2)/2) • D d i (r t)-(d.val*r t) • V d i (r t))

theorem ray_der (d : Dimension) (i : Fin 3) (t : ℝ) : HasDerivAt (ray d i) (tangent d i t) t := by
  have ht : HasDerivAt (fun s=>V d i (r s)) (((1-r t^2)/2) • D d i (r t)) t :=
    (V_der d i (r:=r t) (Real.abs_tanh_lt_one (t/2))).scomp t (r_der t)
  have h:=(pref_der d t).smul ht
  apply h.congr_deriv;unfold tangent;module

theorem ray_graph (d : Dimension) (i : Fin 3) (t : ℝ) : (ray d i t,tangent d i t)∈G d i a :=
  (G d i a).smul_mem (pref d t:ℂ) (graph d i (Real.abs_tanh_lt_one (t/2)))

theorem V_zero (d : Dimension) (i : Fin 3) : V d i 0=j d (vac d) := by
  unfold V;rw [tsum_eq_single 0]
  · simp [vector,coefficient,level]
  · intro n hn;simp [vector,coefficient,zero_pow hn]

/-- Exact finite action, with no small-rapidity hypothesis. -/
theorem finite (d : Dimension) (i : Fin 3) (t : ℝ) :
    boost d i a_bound t (j d (vac d))=pref d t • V d i (r t) := by
  have h:=unique d i a_bound (ray d i) (tangent d i) (ray_der d i) (ray_graph d i) t
  simpa [ray,pref,r,V_zero] using h.symm

/-- Genuine global spherical primary coefficient, not a formal generator identity. -/
theorem coefficient (d : Dimension) (i : Fin 3) (t : ℝ) :
    inner ℂ (j d (vac d)) (boost d i a_bound t (j d (vac d)))=(Real.cosh (t/2)^(-2*d.val):ℝ) := by
  rw [finite]
  change inner ℂ (j d (vac d)) ((pref d t:ℂ) • V d i (r t))=_
  rw [inner_smul_right,←V_zero d i,V_eq,V_eq]
  have h:=two_point d i (z:=(0:ℝ)) (w:=(r t:ℂ)) (by simp)
    (by rw [Complex.norm_real,Real.norm_eq_abs];exact Real.abs_tanh_lt_one _)
  rw [h];simp [pref]

#print axioms coefficient
end
end AdS4CFT3.PrimaryRapidity
