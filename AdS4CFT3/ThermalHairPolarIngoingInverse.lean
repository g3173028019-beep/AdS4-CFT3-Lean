import AdS4CFT3.ThermalHairJostOscillatoryTip
import AdS4CFT3.ThermalHairJostBackground

/-!
# The true bounded inverse of the singular advanced radial transport

Both the scalar slope and the regular shift solve a first-order weighted
equation (w p h)′=w f, with a simple zero of p but a possibly oscillating
optical weight w. The horizon trace is f_H/m_H for m=(wp)′/w, even when
w has no limit. No complex l'Hôpital rule and no assumed Taylor series
is used. This kernel is shared by the two different optical weights.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Ingoing
open Jost Set Filter MeasureTheory
open scoped Topology Interval

structure InverseData (R b lower normal : ℝ) (w : ℝ→ℂ) (p : ℝ→ℝ) (m : ℝ→ℂ) (mH : ℂ) : Prop where
  slab : Patch R b lower 1 w (fun _=>1) p
  simple : 0<normal
  normalTrace : Tendsto (fun r=>p r/(r-R)) (𝓝[>]R) (𝓝 normal)
  weighted : ∀ x∈Ioo R b,HasDerivAt (fun t=>w t*(p t:ℂ)) (w x*m x) x
  loadTrace : Tendsto m (𝓝[>]R) (𝓝 mH)
  inversion : mH≠0

variable {R b l k : ℝ} {w m : ℝ→ℂ} {p : ℝ→ℝ} {mH : ℂ}

def raw (R b : ℝ) (w : ℝ→ℂ) (p : ℝ→ℝ) (f : ℝ→ℂ) := flux R b w (fun _=>1) p f

theorem InverseData.trace (A : InverseData R b l k w p m mH) {f : ℝ→ℂ} (F : Continuous f) :
    Tendsto (raw R b w p f) (𝓝[>]R) (𝓝 (f R/mH)) := by
  let J:=inner R b w (fun _=>1) f
  let h:=f R/mH
  let err:=fun t=>J t-w t*(p t:ℂ)*h
  let q:=fun t=>f t-m t*h
  have ir:Tendsto (fun x : ℝ=>x) (𝓝[>]R) (𝓝 R):=tendsto_id.mono_left nhdsWithin_le_nhds
  have pc:Tendsto (fun t=>((p t/(t-R):ℝ):ℂ)) (𝓝[>]R) (𝓝 (k:ℂ)):=
    (Complex.continuous_ofReal.tendsto k).comp A.normalTrace
  have J0:Tendsto J (𝓝[>]R) (𝓝 0):=by
    have j:J R=0:=by simp [J,Jost.inner]
    exact j ▸ (A.slab.inner_continuous F).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have small:Tendsto q (𝓝[>]R) (𝓝 0):=by
    have h0:f R-mH*h=0:=by dsimp [h];field_simp [A.inversion] <;> ring
    exact h0 ▸ ((F.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).sub (A.loadTrace.mul_const h))
  have wp:Tendsto (fun t=>w t*(p t:ℂ)) (𝓝[>]R) (𝓝 0):=by
    have j:=(vanishing_weighted_radius A.slab.width A.slab.order).mul pc
    rw [zero_mul] at j
    apply j.congr'
    filter_upwards [self_mem_nhdsWithin] with x e
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (sub_pos.mpr (show R<x from e)).ne',
      show (x:ℂ)-(R:ℂ)≠0 by exact_mod_cast (sub_pos.mpr (show R<x from e)).ne']
  have err0:Tendsto err (𝓝[>]R) (𝓝 0):=by simpa [err] using J0.sub (wp.mul_const h)
  have ed r (e : r∈Ioo R b) : HasDerivAt err (w r*q r) r:=by
    apply ((A.slab.inner_jet F e).fun_sub ((A.weighted r e).mul_const h)).congr_deriv
    dsimp [q];ring
  have t:=oscillatory_remainder_limit A.slab.width A.slab.order A.slab.nonzero ed err0 small
  have n:=t.div pc (Complex.ofReal_ne_zero.mpr A.simple.ne')
  rw [zero_div] at n
  have ans:=n.add_const h;rw [zero_add] at ans
  apply ans.congr'
  filter_upwards [Ioo_mem_nhdsGT A.slab.width] with x e
  have u:x∈Ioc R b:=⟨e.1,e.2.le⟩
  dsimp [raw,flux,trim,err,J] 
  rw [if_pos u]
  push_cast
  field_simp [A.slab.nonzero x u,Complex.ofReal_ne_zero.mpr (A.slab.positive u).ne',
    show (x:ℂ)-(R:ℂ)≠0 by exact_mod_cast (sub_pos.mpr e.1).ne'] <;> ring

def filled (R b : ℝ) (w : ℝ→ℂ) (p : ℝ→ℝ) (mH : ℂ) (f : ℝ→ℂ) (x : ℝ) :=
  if x=R then f R/mH else raw R b w p f x

theorem InverseData.filled_cont (A : InverseData R b l k w p m mH) {f : ℝ→ℂ} (F : Continuous f) :
    ContinuousOn (filled R b w p mH f) (Icc R b) := by
  intro x e
  rcases e.1.eq_or_lt with eq|lt
  · subst x
    apply (continuousWithinAt_Ioi_iff_Ici.mp ?_).mono Icc_subset_Ici_self
    change Tendsto (filled R b w p mH f) (𝓝[>]R) (𝓝 (filled R b w p mH f R))
    simp only [filled,if_pos rfl]
    apply (A.trace F).congr'
    filter_upwards [self_mem_nhdsWithin] with t ht using (if_neg (show R<t from ht).ne').symm
  · have U:=((A.slab.inner_continuous F).continuousOn.div
      (A.slab.phase.mul (Complex.continuous_ofReal.comp_continuousOn A.slab.principal))
      (fun t ht=>mul_ne_zero (A.slab.nonzero t ht) (Complex.ofReal_ne_zero.mpr (A.slab.positive ht).ne')))
    have eq:EqOn (filled R b w p mH f) (fun t=>inner R b w (fun _=>1) f t/(w t*(p t:ℂ))) (Ioc R b):=by
      intro t ht;simp [filled,raw,flux,trim,ht.1.ne',ht]
    have val: x∈Ioc R b:=⟨lt,e.2⟩
    exact ((U.congr eq) x val).mono_of_mem_nhdsWithin
      (mem_of_superset (inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds lt)) self_mem_nhdsWithin)
        (fun y h=>⟨h.1,h.2.2⟩))

#print axioms InverseData.trace
end AdS4CFT3.Scalar.Thermal.Polar.Ingoing
