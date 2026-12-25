import AdS4CFT3.HydroElectricRNDyonicInfallToRobin
import AdS4CFT3.HydroElectricRNDyonicPhysicalSourceUnits
/-!
# Both boundary Einstein and Maxwell responses of the true ingoing waves

This identifies the four entries of the longitudinal response from the
two sourced polar rows and the independent transverse Maxwell drive
from the odd rows, in the same local analytic chart. The ordinary
boundary problems are evaluated off their respective source divisors;
the continuation at the common polar zero is deliberately not evaluated
by Lean's total field division.
-/
noncomputable section
open Complex Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open Longitudinal Longitudinal.Collision Longitudinal.Orientation
def pureTrace (p:Param):Traces:=⟨p.1,A p,B p,sig p,oddSig p⟩
def EJLreadout (p:Param) (t ν:ℂ):Readout:=
  response (3/5) (K p) ν (C+t) (C-t)
    (polarValue p t/polarRobin p t) (polarValue p (-t)/polarRobin p (-t))

lemma split_sources {p:Param} {t:ℂ} (tt:t^2=p.1) (n:src (pureTrace p)≠0):
    sig p+t*oddSig p≠0 ∧ sig p-t*oddSig p≠0:=by
  have identity:(sig p+t*oddSig p)*(sig p-t*oddSig p)=src (pureTrace p):=by
    unfold src pureTrace;dsimp;rw [←tt];ring
  exact ⟨left_ne_zero_of_mul (identity ▸ n),right_ne_zero_of_mul (identity ▸ n)⟩

/-- The dictionary fixes the two physical incoming amplitudes and
determines all four mixed polar coefficients. No single-component
stress or current Green function is simply declared as an input. -/
theorem sourced_polar:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1→t≠0→src (pureTrace p)≠0 →
    ∀ν:ℂ,ν≠0→∀h z:ℂ,∃rPlus rMinus:ℂ,
      traceRow (3/5) (K p) ν (C+t) h z ((EJLreadout p t ν).energy h z)
        ((EJLreadout p t ν).charge h z) (polarValue p t) (polarRobin p t) rPlus ∧
      traceRow (3/5) (K p) ν (C-t) h z ((EJLreadout p t ν).energy h z)
        ((EJLreadout p t ν).charge h z) (polarValue p (-t)) (polarRobin p (-t)) rMinus:=by
  have k0:K 0≠0:=by change -C+5/12*0≠0;simpa using neg_ne_zero.mpr C0
  filter_upwards [two_ingoing_rows,ka.continuousAt.eventually_ne k0] with p rows k
  intro t tt tn sd ν vn h z
  obtain ⟨_,_,d,f⟩:=rows t tt;obtain ⟨dp,dm⟩:=split_sources tt sd
  have a:polarRobin p t≠0:=d ▸ dp
  have b:polarRobin p (-t)≠0:=f ▸ dm
  have neq:C+t≠C-t:=by intro e;apply tn;linear_combination (norm:=ring) (1/2:ℂ)*e
  exact ⟨_,_,amplitudes (a:=(3/5:ℂ)) (A:=polarValue p t) (B:=polarValue p (-t))
    k vn neq a b h z⟩

theorem actual_entries:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1→t≠0→src (pureTrace p)≠0→
    ∀ν:ℂ,ν≠0 →
    let R:=EJLreadout p t ν
    let N:=num (pureTrace p) (3/5) (K p) ν C
    let d:=src (pureTrace p)
    R.energyMetric=N.energyMetric/d ∧ R.energyElectric=N.energyElectric/d ∧
    R.densityMetric=N.densityMetric/d ∧ R.densityElectric=N.densityElectric/d:=by
  have k0:K 0≠0:=by change -C+5/12*0≠0;simpa using neg_ne_zero.mpr C0
  filter_upwards [two_ingoing_rows,ka.continuousAt.eventually_ne k0] with p rows k
  intro t tt tn d ν vn
  obtain ⟨a,b,c,e⟩:=rows t tt
  dsimp only;unfold EJLreadout;rw [a,b,c,e]
  exact represents (x:=pureTrace p) tt d tn k vn (3/5) C

lemma transverse_nonzero:∀ᶠp in 𝓝 (0:Param),src (axial p)≠0 ∧ S p≠0:=by
  obtain ⟨v,w,_,_,_,_⟩:=jets
  have sa':AnalyticAt ℂ (fun p=>src (axial p)) 0:=(v.pow 2).fun_sub (analyticAt_fst.fun_mul (w.pow 2))
  have at0:src (axial 0)≠0:=by
    change (ve 0)^2-(0:ℂ)*(vo 0)^2≠0;rw [central_ve];simp [Complex.ofReal_ne_zero.mpr seed0]
  exact (sa'.continuousAt.eventually_ne at0).and (sa.continuousAt.eventually_ne s0)

/-- For electric drive Eᵧ=−s aᵧ the source uses the opposite master
root. The density choice changes the potential and transform indices
in opposite ways; forgetting the reversal changes the sign of the
magnetic Jacobian. -/
theorem sourced_photon:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1→t≠0→∀a:ℂ,∃rPlus rMinus:ℂ,
    rPlus*y p (-t) 0= -(C+t)*a ∧ rMinus*y p t 0= -(C-t)*a ∧
    (rMinus*(yp p t 0-S p*y p t 0)-rPlus*(yp p (-t) 0-S p*y p (-t) 0))/(C+t-(C-t))=
      U p*(-S p*a):=by
  filter_upwards [transverse_nonzero] with p h;intro t tt tn a
  have d:=Odd.electric_drive (x:=axial p) tt tn h.1 h.2 C a
  obtain ⟨vp,pp,_,_⟩:=endpoint_data p t
  obtain ⟨vm,pm,_,_⟩:=endpoint_data p (-t)
  rw [vp,pp,vm,pm];simp only [neg_mul,←sub_eq_add_neg]
  refine ⟨-(C+t)*a/(ve p-t*vo p),-(C-t)*a/(ve p+t*vo p),?_⟩
  simpa only [axial,U,neg_mul,←sub_eq_add_neg] using d

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
