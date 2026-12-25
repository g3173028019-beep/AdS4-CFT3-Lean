import AdS4CFT3.HydroElectricRNFiniteKPolarLongitudinal
import AdS4CFT3.HydroElectricRNFiniteKMasterBasis
/-!
# Exact physical source direction isolating the diffusive negative master

Choose invariant metric source h and electric source
z=−c₊h/(8ν). Then the physical positive-root EJL
Robin source vanishes, and the negative-root source
equals Kδh/8. The unique regular hot positive master
is therefore zero throughout the physical exterior.
The actual charge and energy traces simplify to
E=K P₋ h/6 and J−local contact=−c₊ P₋h/(8ν).
This is a true one-master source projection of the
physical two-density response, not a claim that
every electric source excites only the diffusive mode.
-/
noncomputable section
set_option maxHeartbeats 220000
open Real Complex Set
namespace AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
open Polar
open AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium
open Longitudinal

def incoherentElectricSource (a K ν:ℝ) (h:ℂ):ℂ:=
  -(rootP a K:ℂ)*h/(8*(ν:ℂ))

lemma exact_incoherent_sources {a K ν:ℝ} (ν0:ν≠0) (h:ℂ):
    sourcePlus a K ν h (incoherentElectricSource a K ν h)=0∧
    sourceMinus a K ν h (incoherentElectricSource a K ν h)=(K:ℂ)*(delta a K:ℂ)*h/8:=by
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  unfold sourcePlus sourceMinus incoherentElectricSource delta
  push_cast
  constructor <;>field_simp [vn] <;>ring

theorem incoherent_projection_readout {a K ν:ℝ} (ha:0≤a) (K0:0<K) (ν0:ν≠0)
    (P M h:ℂ):
    let R:=Longitudinal.response (a:ℂ) (K:ℂ) (ν:ℂ) (rootP a K:ℂ) (rootM a K:ℂ) P M
    R.energy h (incoherentElectricSource a K ν h)=(K:ℂ)*M*h/6∧
    R.charge h (incoherentElectricSource a K ν h)-(a:ℂ)/(2*(ν:ℂ)*(K:ℂ))*h=
      -(rootP a K:ℂ)*M*h/(8*(ν:ℂ)):=by
  have k0:(K:ℂ)≠0:=ofReal_ne_zero.mpr K0.ne'
  have vn:(ν:ℂ)≠0:=ofReal_ne_zero.mpr ν0
  have d0:(rootP a K:ℂ)-(rootM a K:ℂ)≠0:=sub_ne_zero.mpr
    (by exact_mod_cast (roots_order ha K0.le).2.2.ne')
  dsimp [Readout.energy,Readout.charge,Longitudinal.response,incoherentElectricSource]
  constructor <;>field_simp [k0,vn,d0] <;>ring

theorem actual_hot_incoherent_source_bulk {a K ν:ℝ} (ha:0<a) (hot:a<3) (K0:0<K)
    (ν0:ν≠0) {s:ℂ} (S:0≤s.re) (h:ℂ):
    let z:=incoherentElectricSource a K ν h
    let R:=densityResponse ha.le hot K0 S ν
    ∃Y D Z Q:ℝ→ℂ,
      Regular a K (rootP a K) s Y D∧Regular a K (rootM a K) s Z Q∧
      robin K (rootP a K) s Y D=0∧
      robin K (rootM a K) s Z Q=(K:ℂ)*(delta a K:ℂ)*h/8∧
      (∀u∈Ioo (0:ℝ) 1,Y u=0)∧
      R.energy h z=(K:ℂ)*polarMinus (s:=s) ha.le hot K0 S*h/6∧
      R.charge h z-(a:ℂ)/(2*(ν:ℂ)*(K:ℂ))*h= -(rootP a K:ℂ)*polarMinus (s:=s) ha.le hot K0 S*h/(8*(ν:ℂ)):=by
  let z:=incoherentElectricSource a K ν h
  obtain ⟨Y,D,Z,Q,A,B,yr,zr,_,_⟩:=actual_two_master_sources ha hot K0 ν0 S h z
  obtain ⟨E,F⟩:=exact_incoherent_sources (a:=a) (K:=K) ν0 h
  have y0:robin K (rootP a K) s Y D=0:=yr.trans E
  have z0:robin K (rootM a K) s Z Q=(K:ℂ)*(delta a K:ℂ)*h/8:=zr.trans F
  have V:=closed_causal_no_robin_mode ha.le hot K0 (roots ha.le K0.le).1 S A y0
  have R:=incoherent_projection_readout ha.le K0 ν0 (polarPlus (s:=s) ha.le hot K0 S) (polarMinus (s:=s) ha.le hot K0 S) h
  exact ⟨Y,D,Z,Q,A,B,y0,z0,V,R.1,R.2⟩

end AdS4CFT3.Planar.Hydro.FiniteKStability.HotPhotonHydro
