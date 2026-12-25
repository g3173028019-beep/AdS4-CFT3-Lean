import AdS4CFT3.HydroDensityMixedOnsager

/-!
# Sound linewidth of the complete energy/charge response, not only its residue

Near s=αq+ζq² the previously computed electric retarded function
controls a rank-one part. We eliminate the acoustic master mode exactly
from every source/readout channel. The remaining master solution vanishes
regularly at this scaling, as follows from its separate radial traces.
-/
noncomputable section
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.Mixed
open Sound Charge Variation Density

def acousticVertex (ν c : ℂ) (u v : E) : ℂ := lin c ν u*lin c ν v/ν^2

def spectatorVertex (ν c m : ℂ) (u v : E) : ℂ :=
  c/(ν^2*(c-m))*(lin c ν u*lin c ν v-lin m ν u*lin m ν v)

/-- Explicit Schur elimination of the singular acoustic master response
in favour of the genuinely sourced electric diagonal. -/
theorem electric_split {a : ℝ} (ap : 0<a) (hot : a<3) {ν : ℂ} (nn : ν≠0)
    (p u v : E) (gn : gap a p ≠ 0) :
    response hot ν p u v =
      acousticVertex ν (cplus a p) u v*Density.ret hot ν p +
      spectatorVertex ν (cplus a p) (cminus a p) u v*mode hot (Double.other a p) := by
  rw [← electric_diagonal,exact_pair ap hot nn _ _ _ gn,exact_pair ap hot nn _ _ _ gn]
  unfold spectralPair acousticVertex spectatorVertex
  change _ = _ + (cplus a p)/(ν^2*gap a p)*
    (lin (cplus a p) ν u*lin (cplus a p) ν v-lin (cminus a p) ν u*lin (cminus a p) ν v)*
      mode hot (Double.other a p)
  have l (c : ℂ) : lin c ν ((0,1):E)= -ν := by simp [lin]
  rw [l,l]
  field_simp [nn,gn]; ring

/-- The complementary polar master has no singular sound response,
including at nonzero detuning; this is not inferred from positivity of
a spectral measure. -/
theorem spectator_vanishes {a : ℝ} (ap : 0<a) (hot : a<3) {α : ℂ} (an : α≠0) (ζ : ℂ) :
    Tendsto (fun w : E => mode hot (Charge.Iso.mm ap hot (inner α w))) (near ζ) (𝓝 0) := by
  obtain ⟨_,_,seed,uv⟩ := wave_seed ap hot α
  have hn : (DC.h a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (DC.hp ap.le hot).ne'
  have sn : specHat ap hot α 0≠0 := seed ▸ div_ne_zero (pow_ne_zero _ an) hn
  have ct := cornerT ζ
  have ratio := (((negUVA ap hot α).continuousAt.tendsto.div
    (specA ap hot α).continuousAt.tendsto sn).comp ct)
  rw [uv,zero_div] at ratio
  apply (ratio.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [(ct.eventually (wave_traces ap hot α)).filter_mono nhdsWithin_le_nhds,
      (ct.eventually ((specA ap hot α).continuousAt.tendsto.eventually_ne sn)).filter_mono
        nhdsWithin_le_nhds,nearq ζ] with w tr spec qn
  obtain ⟨_,_,e,z⟩ := tr qn
  have m : negArg ap hot α (corner w)=Charge.Iso.mm ap hot (inner α w) :=
    congrArg (Double.other a) (parameter ap hot α w)
  rw [m] at e z
  change negUV ap hot α (corner w)/specHat ap hot α (corner w)=
    mode hot (Charge.Iso.mm ap hot (inner α w))
  have q' : (corner w).1≠0 := qn
  unfold mode; rw [e,z]; field_simp [q',spec]

/-- Joint limit in momentum and detuning for arbitrary metric/electric
sources and readout vertices. Neither mixed row is inferred by setting
a master invariant to a unit source. -/
theorem matrix_resonance {a : ℝ} (ap : 0<a) (hot : a<3) {ν α ζ : ℂ}
    (nn : ν≠0) (ac : α^2+1/2=0) (reg : ζ+(gam a:ℂ)≠0) (u v : E) :
    Tendsto (fun w : E => w.1*response hot ν (Charge.Iso.pp ap hot (inner α w)) u v)
      (near ζ) (𝓝 (acousticVertex ν (c0 a) u v * (-(DC.b a:ℂ)*α/(ζ+(gam a:ℂ))))) := by
  have an : α≠0 := by rintro rfl; norm_num at ac
  have wt := (innerT α ζ).mono_left (nhdsWithin_le_nhds (s:={w:E|w.1≠0}))
  let p := fun w => Charge.Iso.pp ap hot (inner α w)
  have pp : Tendsto p (near ζ) (𝓝 0) := by
    have t := (Charge.Iso.ppA ap hot).continuousAt.tendsto.comp wt
    rwa [Charge.Iso.p0] at t
  have plus : Tendsto (fun w => cplus a (p w)) (near ζ) (𝓝 (c0 a)) := by
    have t := (cPA ap hot).continuousAt.tendsto.comp wt
    rwa [cp0] at t
  have minus : Tendsto (fun w => cminus a (p w)) (near ζ) (𝓝 0) := by
    have T := ((continuous_fst.tendsto (0:E)).comp pp).neg
    simpa only [cminus,Double.othermix,Function.comp_def,Prod.fst_zero,neg_zero] using T
  have AV : ContinuousAt (fun z => acousticVertex ν z u v) (c0 a) := by
    unfold acousticVertex lin; fun_prop
  have SV : ContinuousAt (fun z : E => spectatorVertex ν z.1 z.2 u v) (c0 a,0) := by
    unfold spectatorVertex lin
    fun_prop (disch := simp [nn,cn ap])
  have r := resolved_sound ap hot ac reg nn
  have qT : Tendsto (fun w:E => w.1) (near ζ) (𝓝 0) :=
    (continuous_fst.tendsto ((0:ℂ),ζ)).mono_left nhdsWithin_le_nhds
  have m := spectator_vanishes ap hot an ζ
  have L := ((AV.tendsto.comp plus).mul r).add
    ((qT.mul (SV.tendsto.comp (plus.prodMk_nhds minus))).mul m)
  rw [zero_mul,zero_mul,add_zero] at L
  apply L.congr'
  filter_upwards [wt.eventually (pars ap hot)] with w pars
  have g := pars.2.2.2.2.1
  change acousticVertex ν (cplus a (p w)) u v*(w.1*Density.ret hot ν (p w))+
    w.1*spectatorVertex ν (cplus a (p w)) (cminus a (p w)) u v *
      mode hot (Double.other a (p w))=w.1*response hot ν (p w) u v
  rw [electric_split ap hot nn _ _ _ g]; ring

end AdS4CFT3.Planar.Hydro.Spectral.Mixed
