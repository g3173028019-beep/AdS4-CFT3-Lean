import AdS4CFT3.HydroElectricRNDyonicJointPhysicalTraces
import AdS4CFT3.HydroElectricRNDyonicPolarIntertwiner
/-!
# Identification of the descended RN traces with the sourced UV waves

The retarded prescription is regularity at the EF future horizon, not
regularity of a static-time radial derivative at that horizon. The
actual axial waves below obey the differential equation on the open
exterior, extend to both ends, and have unit horizon normalization.
Their polar Darboux transforms are evaluated at the conformal boundary;
the derivative appearing in the Robin equation is the static one.
-/
noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology Interval
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
open AdS4CFT3.Planar SeedMoment

def rootC (t:ℂ):ℂ:=C+t
def darbouxB (p:Param) (t:ℂ):ℂ:=K p^2/(2*rootC t)
def polarValue (p:Param) (t:ℂ):ℂ:=
  DarbouxPhysical.raw (K p) (rootC t) (darbouxB p t) (S p) 0 (y p t 0) (yp p t 0)
def polarRobin (p:Param) (t:ℂ):ℂ:=
  DarbouxPhysical.slope (K p) (rootC t) (darbouxB p t) (S p) 0
    (y p t 0) (yp p t 0)-S p*polarValue p t

lemma charge_root {p:Param} {t:ℂ} (tt:t^2=p.1):
    (rootC t)^2=(24/5:ℂ)*rootC t+(12/5:ℂ)*K p:=by
  unfold rootC K C χ;push_cast;rw [←tt];ring

lemma parameter_gap:∀ᶠp in 𝓝 (0:Param), C^2-p.1≠0:=by
  have a:ContinuousAt (fun p:Param=>C^2-p.1) 0:=continuousAt_const.sub continuousAt_fst
  exact a.eventually_ne (by change C^2-0≠0;simp [C0])

lemma roots_nonzero {p:Param} {t:ℂ} (tt:t^2=p.1) (gap:C^2-p.1≠0):
    C+t≠0 ∧ C-t≠0:=by
  have prod:(C+t)*(C-t)≠0:=by
    rw [show (C+t)*(C-t)=C^2-p.1 by rw [←tt];ring];exact gap
  exact ⟨left_ne_zero_of_mul prod,right_ne_zero_of_mul prod⟩

lemma darbouxfactor {p:Param} {t:ℂ} (tt:t^2=p.1) (gap:C^2-p.1≠0):
    2*(rootC t)*(darbouxB p t)=K p^2 ∧ S p-darbouxB p t=xe p+t*xo p:=by
  obtain ⟨q,_⟩:=roots_nonzero tt gap
  unfold darbouxB rootC xe xo
  constructor
  · field_simp [q]
  · field_simp [q,gap];rw [←tt];ring

lemma field_eval (p:Param) (t:ℂ) {u:ℝ} (h:u∈Icc (0:ℝ) 1):
    y p t u=field p t (Hrange u h) ∧ yp p t u=momentum p t (Hrange u h):=by
  have a:y p t u=field p t (Hrange u h):=by
    change _=(seed u:ℂ)*relative p t (Hrange u h);rw [relative_eval];rfl
  refine ⟨a,?_⟩;unfold yp;rw [a];unfold Pval;rw [liftEq _ h];rfl

lemma endpoint_data (p:Param) (t:ℂ):
    y p t 0=ve p+t*vo p ∧ yp p t 0=pe p+t*po p ∧
    y p t 1=1 ∧ (∫v in (0:ℝ)..1,y p t v)=ie p+t*io p:=by
  obtain ⟨a,b⟩:=field_eval p t (u:=0) (by norm_num)
  rw [field_split] at a;rw [momentum_split] at b
  have hz:=field_eval p t (u:=1) (by norm_num)
  have integ:(∫v in (0:ℝ)..1,y p t v)=primitive (field p t) u0:=by
    rw [integral_substitution];apply intervalIntegral.integral_congr
    intro v hv
    have h:v∈Icc (0:ℝ) 1:=by simpa only [u0,uIcc_of_le zero_le_one] using hv
    rw [liftEq _ h];exact (field_eval p t h).1
  rw [field_split,map_add,map_smul] at integ
  exact ⟨a,b,hz.1.trans (horizon p t),integ⟩

lemma profile_continuous (p:Param) (t:ℂ):ContinuousOn (y p t) (Icc (0:ℝ) 1) ∧
    ContinuousOn (yp p t) (Icc (0:ℝ) 1):=by
  refine ⟨fun u hu=>(y_deriv hu p t).continuousAt.continuousWithinAt,?_⟩
  apply (DC.liftC (momentum p t)).continuousOn.congr
  intro u hu;rw [liftEq _ hu];exact (field_eval p t hu).2

lemma full_equation:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1→∀u∈Ioo (0:ℝ) 1,
    ∃z,HasDerivAt (y p t) (yp p t u) u ∧ HasDerivAt (yp p t) z u ∧
    DarbouxPhysical.Fc u*z+(DarbouxPhysical.Fp u-2*S p)*yp p t u-
    DarbouxPhysical.V (K p) (rootC t) u*y p t u=0:=by
  filter_upwards [strong_odd_master] with p H;intro t tt u hu
  obtain ⟨z,dy,dp,h⟩:=H t tt u hu
  refine ⟨z,dy,dp,?_⟩
  unfold DarbouxPhysical.Fc DarbouxPhysical.Fp DarbouxPhysical.V K rootC S C
  unfold SeedMoment.f SeedMoment.fp gp g SeedMoment.potential deltaV χ alpha at h;unfold χ
  push_cast at h ⊢;linear_combination (norm:=ring) h

lemma linear_moments {p:Param} {t:ℂ} (tt:t^2=p.1):
    K p*y p t 0+2*rootC t*(∫v in (0:ℝ)..1,y p t v)=le p+t*lo p ∧
    K p*yp p t 0-rootC t*y p t 0=me p+t*mo p:=by
  obtain ⟨a,b,_,d⟩:=endpoint_data p t;rw [a,b,d]
  unfold le lo me mo rootC;rw [←tt];constructor <;> ring

/-- Both signs of the square root give the two EJL boundary traces of
the *actual* regular compact radial wave. Applies at η=0 too and never
divides by the spectral splitting. -/
theorem incoming_sheet:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1 →
    polarValue p t=A p+t*B p ∧ polarRobin p t=sig p+t*oddSig p:=by
  filter_upwards [parameter_gap,full_equation] with p gp e;intro t tt
  obtain ⟨kb,fb⟩:=darbouxfactor tt gp
  obtain ⟨yc,pc⟩:=profile_continuous p t
  obtain ⟨val,sl⟩:=DarbouxPhysical.integrated (charge_root tt) kb yc pc
    (endpoint_data p t).2.2.1 (e t tt)
  obtain ⟨il,im⟩:=linear_moments tt
  have hK:K p+rootC t=5/12*p.1+t:=by unfold K rootC;ring
  have a:polarValue p t=A p+t*B p:=by
    unfold polarValue;rw [val,fb,il,hK];unfold A B;rw [←tt];ring
  refine ⟨a,?_⟩;unfold polarRobin;rw [sl,fb,im,a]
  unfold sig oddSig;rw [←tt];ring

theorem two_ingoing_rows:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1 →
    polarValue p t=A p+t*B p ∧ polarValue p (-t)=A p-t*B p ∧
    polarRobin p t=sig p+t*oddSig p ∧ polarRobin p (-t)=sig p-t*oddSig p:=by
  filter_upwards [incoming_sheet] with p row;intro t tt
  have h:=row t tt
  have hn:=row (-t) (by simpa only [neg_sq] using tt)
  exact ⟨h.1,by rw [hn.1];ring,h.2,by rw [hn.2];ring⟩

end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab

/-! ## Everywhere-exterior verification of the transformed polar ODE -/
noncomputable section
open Set Filter Complex
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
theorem actual_polar_wave:∀ᶠp in 𝓝 (0:Param),∀t:ℂ,t^2=p.1→∀u∈Ioo (0:ℝ) 1,
    let Z:=fun v:ℝ=>DarbouxPhysical.raw (K p) (rootC t) (darbouxB p t) (S p) v (y p t v) (yp p t v)
    let W:=fun v:ℝ=>DarbouxPhysical.slope (K p) (rootC t) (darbouxB p t) (S p) v (y p t v) (yp p t v)
    ∃A:ℂ,HasDerivAt Z (W u) u ∧ HasDerivAt W A u ∧
      DarbouxPhysical.partner (K p) (rootC t) (darbouxB p t) (S p) u (Z u) (W u) A=0:=by
  filter_upwards [parameter_gap,full_equation] with p gap eq;intro t tt u hu
  obtain ⟨z,dy,dp,ode⟩:=eq t tt u hu
  exact DarbouxPhysical.strong_partner (charge_root tt) (darbouxfactor tt gap).1 dy dp ode
end AdS4CFT3.Planar.Hydro.FluidGravity.DyonicEquilibrium.UniformOdd.RN.Lab
