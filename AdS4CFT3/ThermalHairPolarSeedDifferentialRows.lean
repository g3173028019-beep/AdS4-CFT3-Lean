import AdS4CFT3.ThermalHairPolarSeedGenuineIngoing

/-!
# Differential Einstein/KG rows of the analytic incoming horizon seed

Expose the ordinary radial derivatives hidden by the two regular
singular normal equations, and combine them with the size and scalar
primitive equations. The two equations use different singular
principals: r²S for KG, S for the metric shift. Their drift terms
contain S′ and D′/D and cannot be interchanged. The actual scalar
background equation converts the lapse mixing coefficient to its
four-dimensional potential-slope form.
-/
noncomputable section
namespace AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
open Set Filter Complex Frequency FiniteTransfer
open scoped Topology

structure AdvancedJets (r D S Z p b M mix S' dLog γ lam z : ℂ) (a : ℝ→Advanced) (t : ℝ) : Prop where
  size : HasDerivAt (fun v=>(a v).size) (a t).volumeJet t
  scalar : HasDerivAt (fun v=>(a v).matter) (a t).normal t
  shift : ∃j : ℂ,HasDerivAt (fun v=>(a v).shift) j t ∧
    S*j+(2*S'+S*dLog+2*z)*(a t).shift= -2*(a t).volumeJet-4*γ*p*(a t).matter
  normal : ∃j : ℂ,HasDerivAt (fun v=>(a v).normal) j t ∧
    r^2*S*j+(2*r*S+r^2*S'+2*z*r^2)*(a t).normal=
      (D*(lam+r^2*M)+4*γ*r^2*S*p^2-2*z*r)*(a t).matter-mix*(a t).lapse

theorem seed_exterior_jets {R t k : ℝ} {H : SlabChart R t} {d s : ℝ→ℝ} {γ lam z C V : ℂ}
    {P : Seed R t} {rt : R<t} (S : SeedODE rt H d s k γ lam z C V P) {r : ℝ} (er : r∈Ioo R t)
    {Z p b M mix : ℂ} (E : PhysicalCoeffs H ⟨r,Ioo_subset_Icc_self er⟩ (d r) (s r) Z p b)
    (mass : H.mass ⟨r,Ioo_subset_Icc_self er⟩=M) (coupling : H.metricMix ⟨r,Ioo_subset_Icc_self er⟩=mix)
    (radius : H.radius ⟨r,Ioo_subset_Icc_self er⟩=(r:ℂ)) :
    AdvancedJets r (d r) (s r) Z p b M mix ((deriv s r:ℝ):ℂ) (((deriv d r:ℝ):ℂ)/(d r:ℂ)) γ lam z (smoothAdvanced rt.le P) r :=by
  let x:Domain R t:=⟨r,Ioo_subset_Icc_self er⟩
  have eq:smoothAdvanced rt.le P r=advancedAt P x:=advanced_value _ _ x.property
  have cj:=S.areaPrimitive.2 r er;have vj:=S.scalarPrimitive.2 r er
  obtain ⟨v,dv,J⟩:=S.kleinGordon.exterior r er
  obtain ⟨y,dy,Y⟩:=S.longitudinalShift.exterior r er
  change (r:ℂ)^2*(s r:ℂ)*v+(2*(r:ℂ)*(s r:ℂ)+(r:ℂ)^2*((deriv s r:ℝ):ℂ)+z*(2*((r:ℂ)^2)))*P.scalarNormal x=
    (H.lapse x*(lam+H.radius x^2*H.mass x)+4*γ*H.radius x^2*H.speed x*H.profile x^2-2*z*H.radius x)*P.scalar x-H.metricMix x*P.metric x at J
  change (s r:ℂ)*y+(2*((deriv s r:ℝ):ℂ)+(s r:ℂ)*((deriv d r:ℝ):ℂ)/(d r:ℂ)+z*2)*P.shift x=
    -2*P.areaNormal x-4*γ*H.profile x*P.scalar x at Y
  rw [E.lapse,E.speed,E.slope,mass,radius,coupling] at J;rw [E.slope] at Y
  refine ⟨cj,vj,⟨y,dy,?_⟩,⟨v,dv,?_⟩⟩
  · rw [eq];dsimp only [advancedAt];linear_combination (norm:=ring) Y
  · rw [eq];dsimp only [advancedAt];linear_combination (norm:=ring) J

theorem scalar_mix_from_background {r d s p p' s' dLog b : ℂ} (rn : r≠0) (sn : s≠0)
    (kg : (2*r*s+r^2*s')*p+r^2*s*p'=r^2*d*b) :
    r^2*p*dLog-r^2*p'-2*r*p=r^2*(p*(s'+s*dLog)-d*b)/s :=by
  apply (eq_div_iff sn).mpr;linear_combination (norm:=ring) -kg

theorem physical_phase_jet {τ : ℝ→ℝ} {r s : ℝ} (h : HasDerivAt τ (1/s) r) (z : ℂ) :
    HasDerivAt (fun t=>exp (z*(τ t:ℂ))) (z/(s:ℂ)*exp (z*(τ r:ℂ))) r :=by
  apply (((h.ofReal_comp).const_mul z).cexp).congr_deriv
  push_cast;ring

#print axioms seed_exterior_jets
#print axioms scalar_mix_from_background
end AdS4CFT3.Scalar.Thermal.Polar.Flux.Window
