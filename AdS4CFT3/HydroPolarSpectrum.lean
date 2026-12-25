import AdS4CFT3.HydroRemovedSource
import AdS4CFT3.HydroSoundComplete
import AdS4CFT3.HydroChargeComplete
/-! # Both algebraically special RN frequencies are removable, not physical polar modes
At each small nonzero momentum one must normalize the physical incoming
field to unit value at the EF horizon before imposing the UV Robin source.
Its genuine limiting source is finite and nonzero at both Darboux zeros. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro
def regularSource{a:ℝ}(ha:a<3)(p:E):Prop:=
 ∃v:ℂ,v≠0 ∧ Tendsto (fun s:ℂ=>Sound.ev ha (Double.freq p s)/Sound.W ha (Double.freq p s) 1) (𝓝[≠]p.2) (𝓝 v)
namespace Sound.Iso
open Variation
theorem exceptional_is_not_a_QNM{a:ℝ}(h:0<a)(ha:a<3):
 ∀ᶠq in 𝓝[≠](0:ℂ),regularSource ha (raw h ha (Graph.ray (bFake h ha) q)):=by
 have n:IFT.B (Graph.form (monic h ha) 0)≠0:=by rw[grad];norm_num
 have z:=detZero h ha (fakeLimit h ha) ((artifact h ha).mono (fun _ m=>m.1))
 have l:=Graph.multiply (f:=fun w=>ev ha (raw h ha w)) 3 (chartA h ha 0) n (gA' h ha) (g0 h ha ▸ one_ne_zero) (fakeLimit h ha) z (full_source h ha)
 have rt:=Graph.rayT (fakeLimit h ha)
 have ca:ContinuousAt (fun w:E=>w.1^2+Cp h ha w) 0:=sqA.continuousAt.add (cA h ha).continuousAt
 have n0:(0:E).1^2+Cp h ha 0≠0:=by rw[sq0,C0,zero_add];exact cn h
 filter_upwards[l,(rt.eventually (parameters h ha)).filter_mono nhdsWithin_le_nhds,(rt.eventually (ca.tendsto.eventually_ne n0)).filter_mono nhdsWithin_le_nhds] with q li v kcn
 obtain ⟨v0,vn,lim⟩:=li;let p:=raw h ha (Graph.ray (bFake h ha) q)
 have k:K a p.1=q^2:=v.1
 have sp:p.2= -beta a p:=by
   unfold beta;rw[k];change q*(-q^3/(2*mix a p.1))= -((q^2)^2/(2*mix a p.1));ring
 have kc:K a p.1+mix a p.1≠0:=by rw[k];exact kcn
 exact Graph.unit_horizon ha vn kc sp lim
end Sound.Iso
namespace Charge.Iso
open Sound Variation
theorem exceptional_is_not_a_QNM{a:ℝ}(h:0<a)(ha:a<3):
 ∀ᶠx in 𝓝[≠](0:ℂ),regularSource ha (mm h ha (Graph.ray (fake h ha) x)):=by
 have g:IFT.B (Graph.form (H h ha) (special a))≠0:=by rw[grad];intro e;apply separation h;linear_combination (norm:=ring) e
 have l:=Graph.multiply (f:=fun w=>ev ha (mm h ha w)) 2 (H:=H h ha) (chartA h ha (special a)) g (sA h ha) (nz h ha).1 (fakeT h ha) (fake_root h ha) (mode_source h ha)
 have rt:=Graph.rayT (fakeT h ha)
 have ca:ContinuousAt (fun w:E=>1-tau h ha w) 0:=continuousAt_const.sub (ta h ha).continuousAt
 have t0:tau h ha 0=(DC.b a:ℂ):=tLine h ha 0
 have n0:1-tau h ha 0≠0:=by rw[t0];exact_mod_cast (hb h ▸ (DC.hp h.le ha).ne')
 filter_upwards[l,(rt.eventually (realparams h ha)).filter_mono nhdsWithin_le_nhds,(rt.eventually (ca.tendsto.eventually_ne n0)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin (s:=({0}ᶜ:Set ℂ))] with x li v tcPos qn
 obtain ⟨v0,vn,lim⟩:=li;let p:=mm h ha (Graph.ray (fake h ha) x);have xn:x≠0:=qn
 obtain ⟨k,c,tn,_,_⟩:=v;change K a p.1=x at k;change mix a p.1= -x*tc h ha x at c
 have kc:K a p.1+mix a p.1≠0:=by rw[k,c];rw[show x+ -x*tc h ha x=x*(1-tc h ha x) by ring];exact mul_ne_zero xn tcPos
 have sp:p.2= -beta a p:=by
   unfold beta;rw[k,c];change tc h ha x≠0 at tn;change x*(1/(2*tc h ha x))=_;field_simp[xn,tn] <;> ring
 exact Graph.unit_horizon ha vn kc sp lim
end Charge.Iso
end AdS4CFT3.Planar.Hydro
