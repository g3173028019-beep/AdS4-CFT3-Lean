import AdS4CFT3.D4FluxM2TorusCanonicalDensities

/-! # Finite charges and the closed BPS equality of every supercritical giant

All three variational charges are absolutely integrable on both sheets.
Their integrated equality is therefore an equality of individual finite
charges, not just a formally canceled continuum expression. The
worldvolume action here is divided by the common positive azimuthal
period, membrane tension and AdS scale. Restoring all three multiplies
every charge by the same constant and changes none of the identities. -/
noncomputable section
namespace AdS4CFT3.D4FluxM2TorusFiniteCharges
open Real Set MeasureTheory
open D4FluxM2TorusFirstIntegral hiding slope
open D4FluxM2TorusSmoothSheets
open D4FluxM2TorusTopology (Window)
open D4FluxM2TorusNoether (J S E)
open D4FluxM2TorusImproperBPS (dz zheight)
open D4FluxM2TorusCanonicalDensities
variable {w C:ℝ}
abbrev FiniteOn (W:Window w C) (f:ℝ→ℝ):Prop:=IntervalIntegrable f volume W.lo W.hi
def charge (W:Window w C) (O:Observable):ℝ:=∫x:ℝ in W.lo..W.hi,paired O w C x
theorem inside (W:Window w C) {x:ℝ} (hx:x∈uIoo W.lo W.hi):shape w x<C := by
  rw [uIoo_of_le W.gap.le] at hx;exact (W.inside _).mpr hx
theorem J_integrable (h:0<w) (W:Window w C) :
    FiniteOn W (north J w C) ∧ FiniteOn W (south J w C) := by
  have H:=D4FluxM2TorusFoldIntegrability.both h W (continuous_jNum h C)
  exact ⟨H.congr_uIoo (fun x hx=>((both_J h (inside W hx)).1).symm),
         H.congr_uIoo (fun x hx=>((both_J h (inside W hx)).2).symm)⟩
theorem dz_integrable (h:0<w) (W:Window w C):FiniteOn W (dz w C) :=
  (D4FluxM2TorusFoldIntegrability.both h W (continuous_zNum h C)).congr_uIoo
    fun _ hx=>(dz_value (inside W hx)).symm
theorem exact_boundary (h:0<w) (W:Window w C) : (∫x:ℝ in W.lo..W.hi,dz w C x)=0 := by
  have q:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le W.gap.le
    (D4FluxM2TorusImproperBPS.primitive_continuous w C).continuousOn
    (fun x hx=>D4FluxM2TorusImproperBPS.z_jet h ((W.inside _).mpr hx)) (dz_integrable h W)
  simpa only [(D4FluxM2TorusImproperBPS.ends W).1,(D4FluxM2TorusImproperBPS.ends W).2,sub_self] using q
theorem integrable_paired (h:0<w) (W:Window w C) :
    FiniteOn W (paired J w C) ∧ FiniteOn W (paired S w C) ∧ FiniteOn W (paired E w C) := by
  have JI:FiniteOn W (paired J w C):=(J_integrable h W).1.add (J_integrable h W).2
  refine ⟨JI,(JI.const_mul w).congr_uIoo (fun x hx=>(paired_S h (inside W hx)).symm),?_⟩
  apply ((JI.const_mul (w+1/2)).add ((dz_integrable h W).const_mul (4*w))).congr_uIoo
  intro x hx;exact (paired_E h (inside W hx)).symm
theorem sheet_symmetry {x:ℝ} (h:0<w) (i:shape w x<C) :
    north S w C x=south S w C x ∧ north E w C x=south E w C x := by
  have M:=(both_J h i).1.trans (both_J h i).2.symm
  unfold north south at M ⊢
  constructor
  · rw [D4FluxM2TorusNoether.spin_lock (both_regular h i).1,
      D4FluxM2TorusNoether.spin_lock (both_regular h i).2,M]
  · unfold E
    rw [M,D4FluxM2TorusNoether.helical,D4FluxM2TorusNoether.helical]
    simp only [mul_zero,add_zero,D4FluxM2TorusNoether.reduced]
    rw [(actual_densities h i).1,(actual_densities h i).2,reflected i]
    unfold D4FluxM2TorusCalibration.potential;rw [(latitude i).1,(latitude i).2.2.1]
theorem each_sheet (W:Window w C) (O:Observable) (ip:FiniteOn W (paired O w C))
    (equal:∀x,shape w x<C→north O w C x=south O w C x) :
    FiniteOn W (north O w C) ∧ FiniteOn W (south O w C) := by
  have a:FiniteOn W (north O w C):=by
    apply (ip.const_mul (1/2:ℝ)).congr_uIoo
    intro x hx;change (1/2:ℝ)*(north O w C x+south O w C x)=north O w C x
    rw [←equal x (inside W hx)];ring
  exact ⟨a,a.congr_uIoo fun x hx=>equal x (inside W hx)⟩
theorem E_and_S_finite (h:0<w) (W:Window w C) :
    (FiniteOn W (north E w C) ∧ FiniteOn W (south E w C)) ∧
    (FiniteOn W (north S w C) ∧ FiniteOn W (south S w C)) :=
  ⟨each_sheet W E (integrable_paired h W).2.2 (fun _ i=>(sheet_symmetry h i).2),
   each_sheet W S (integrable_paired h W).2.1 (fun _ i=>(sheet_symmetry h i).1)⟩
theorem giant (h:0<w) (W:Window w C) :
    0<charge W J ∧ charge W S=w*charge W J ∧ charge W E=charge W S+charge W J/2 := by
  have ji:=(integrable_paired h W).1
  have pos:0<charge W J:=intervalIntegral.intervalIntegral_pos_of_pos_on ji
      (fun x hx=>positive_J h ((W.inside x).mpr hx)) W.gap
  have spin:charge W S=w*charge W J:=by
    unfold charge;rw [←intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_Ioo_of_le W.gap.le (fun x hx=>paired_S h ((W.inside _).mpr hx))
  refine ⟨pos,spin,?_⟩
  calc
    charge W E=∫x:ℝ in W.lo..W.hi,((w+1/2)*paired J w C x+4*w*dz w C x):=
      intervalIntegral.integral_congr_Ioo_of_le W.gap.le (fun x hx=>paired_E h ((W.inside _).mpr hx))
    _=(w+1/2)*charge W J+4*w*(∫x:ℝ in W.lo..W.hi,dz w C x):=by
      rw [intervalIntegral.integral_add (ji.const_mul _) ((dz_integrable h W).const_mul _),
        intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul];rfl
    _=_:=by rw [exact_boundary h W,spin];ring
theorem scaled (h:0<w) (W:Window w C) {T:ℝ} (Tpos:0<T) :
    0<T*charge W J ∧ T*charge W S=w*(T*charge W J) ∧
      T*charge W E=T*charge W S+(T*charge W J)/2 := by
  obtain ⟨p,s,e⟩:=giant h W
  exact ⟨mul_pos Tpos p,by rw [s];ring,by rw [e];ring⟩
end AdS4CFT3.D4FluxM2TorusFiniteCharges
#print axioms AdS4CFT3.D4FluxM2TorusFiniteCharges.E_and_S_finite
#print axioms AdS4CFT3.D4FluxM2TorusFiniteCharges.giant
