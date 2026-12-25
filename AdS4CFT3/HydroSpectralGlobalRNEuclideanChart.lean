import AdS4CFT3.HydroSpectralGlobalRNCausalTraces

/-!
# Matching the genuine Euclidean boundary response to its hydrodynamic chart

The old source-response chart uses raw Robin ratios which totalize a
removable 0/0 to zero at an isolated frequency. One cannot identify it
everywhere with the regular physical correlator by definition. We give
an explicit real polynomial guarding precisely against a raw-zero
ambiguity and prove the contact-subtracted, source-normalized equality
near the joint momentum/frequency origin away from that guard.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 610000
open Real Complex Set Filter
open scoped Topology
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Mixed Sound

def exceptionalGuard (a k x : ℝ) := k^3+2*traceRoot a*k*x-16*a*x^2

theorem guard_nonzero {a k x m : ℝ} (kn : k≠0) (mn : m≠0) (sh : Sheet a k m)
    (guard : exceptionalGuard a k x≠0) : (x:ℂ)+(Optical.B k m:ℂ)≠0 := by
  intro zero
  have h : x+Optical.B k m=0 := by exact_mod_cast zero
  unfold Optical.B at h
  have E:2*m*x+k^2=0 := by field_simp [mn] at h; linear_combination (norm:=ring) h
  have z:k*exceptionalGuard a k x=0 := by
    unfold exceptionalGuard Sheet at *
    linear_combination (norm:=ring) (k^2-2*m*x+2*(traceRoot a)*x)*E+4*x^2*sh
  exact (mul_ne_zero kn guard) z

def patch {a : ℝ} (ap : 0<a) (ha : a<3) (q x : ℝ) : E :=
  Charge.Iso.pp ap ha ((q:ℂ)^2,(x:ℂ))

theorem near_patch {a : ℝ} (ap : 0<a) (ha : a<3) :
    ∀ᶠ y:Source in 𝓝 0,
    let p:=patch ap ha y.1 y.2
    IsUnit (S ha p) ∧ IsUnit (S ha (Double.other a p)) ∧ K a p.1=((y.1^2:ℝ):ℂ) := by
  let f:=fun y:Source=>((y.1:ℂ)^2,(y.2:ℂ))
  have C:Continuous f := by unfold f; fun_prop
  have z:f 0=0 := by apply Prod.ext <;> simp [f]
  have t:Tendsto f (𝓝 0) (𝓝 0) := z ▸ C.tendsto 0
  have P:Tendsto (Charge.Iso.pp ap ha) (𝓝 0) (𝓝 0) := by
    simpa only [Charge.Iso.p0] using (Charge.Iso.ppA ap ha).continuousAt.tendsto
  filter_upwards [(P.comp t).eventually (Double.both ap ha),t.eventually (Charge.Iso.realparams ap ha)] with y us w
  refine ⟨us.1,us.2,?_⟩
  let p:=patch ap ha y.1 y.2
  rw [←Double.sameK a p]; exact w.1.trans (Complex.ofReal_pow y.1 2).symm

theorem mixed_retarded_row {a k m n ν : ℝ} (ap : 0<a) (ha : a<3) {p:E} (hs : 0≤p.2.re)
    (K0 : K a p.1=(k:ℂ)) (M0 : mix a p.1=(m:ℂ)) (N0 : mix a (Double.other a p).1=(n:ℂ))
    (U : IsUnit (S ha p)) (O : IsUnit (S ha (Double.other a p))) (dif : m-n≠0) (vn : ν≠0) (u v : Source) :
    row ha k m n ν hs u v=response ha (ν:ℂ) p (embed u) (embed v) := by
  have M:=(@polar_agreement a k m ha p hs U K0 M0).2.2
  have N:=(@polar_agreement a k n ha (Double.other a p) hs O ((Double.sameK a p).trans K0) N0).2.2
  have g:gap a p=((m-n:ℝ):ℂ) := by
    change mix a p.1-mix a (Double.other a p).1=_; rw [M0,N0]; push_cast; rfl
  have cp:cplus a p=(m:ℂ) := M0
  have cm:cminus a p=(n:ℂ) := N0
  rw [row,M,N,Mixed.exact_pair ap ha (Complex.ofReal_ne_zero.mpr vn) _ _ _
    (g ▸ Complex.ofReal_ne_zero.mpr dif)]
  unfold Mixed.spectralPair
  rw [cp,cm,g,Optical.cast_vertex,Optical.cast_vertex,Optical.cast_vertex,Optical.cast_vertex]
  push_cast; ring

/-- Unlike a matching of dispersion poles, this is the full two-source
observable. Its Euclidean frequency is real and may be arbitrarily
small compared with the momentum. -/
theorem patch_transfer {a ν : ℝ} (ap : 0<a) (ha : a<3) (vn : ν≠0) (u v : Source) :
    ∀ᶠ y:Source in 𝓝 0, y.1≠0 → 0≤y.2 → exceptionalGuard a (y.1^2) y.2≠0 →
      physical ha ν u v y.1 (y.2:ℂ)=response ha (ν:ℂ) (patch ap ha y.1 y.2) (embed u) (embed v) := by
  filter_upwards [near_patch ap ha] with y dat
  intro qn xpos guard
  let p:=patch ap ha y.1 y.2; let k:=y.1^2; let m:=(mix a p.1).re; let n:=traceRoot a-m
  have kp:0<k := sq_pos_of_ne_zero qn
  have hs:0≤p.2.re := xpos
  have M:mix a p.1=(m:ℂ) := Optical.real_mixing ap dat.2.2 kp.le
  have N:mix a (Double.other a p).1=(n:ℂ) := by
    rw [Double.othermix]; unfold n traceRoot; push_cast; rw [←M]; unfold mix c0; ring
  have prod:=Mixed.mixing_product ap p
  change mix a p.1*mix a (Double.other a p).1= -(4*(a:ℂ)*K a p.1) at prod
  rw [M,N,dat.2.2] at prod
  have pr : m*n= -(4*a*k) := by exact_mod_cast prod
  have ord:=orientation ap kp.le (m:=m) (n:=n) (by unfold n; ring) pr
  have d:m-n≠0 := by
    have z:0<rightRoot a k-leftRoot a k := (root_pair ap kp.le).2.2
    rcases ord with ⟨r,s⟩|⟨r,s⟩
    · rw [r,s]; exact z.ne'
    · rw [r,s]; exact (sub_neg.mpr (sub_pos.mp z)).ne
  have eq:=mixed_retarded_row ap ha hs dat.2.2 M N dat.1 dat.2.1 d vn u v
  have opp:=roots_opposite ap kp
  obtain ⟨sr,sl⟩:=physical_sheets ap kp.le
  have strip (b:ℝ) (sh:Sheet a k b) (bn:b≠0) : dressed ha k b (y.2:ℂ)=master ha k b hs := by
    unfold dressed; rw [dite_eq_left (show 0≤(y.2:ℂ).re from xpos)]
    exact (reduced_agreement ha sh kp.ne' bn hs (guard_nonzero kp.ne' bn sh guard)).symm
  have e:physical ha ν u v y.1 (y.2:ℂ)=row ha k (rightRoot a k) (leftRoot a k) ν hs u v := by
    unfold physical causal row
    rw [strip _ sr (left_ne_zero_of_mul opp.ne),strip _ sl (right_ne_zero_of_mul opp.ne)]
  rw [e]
  rcases ord with ⟨r,s⟩|⟨r,s⟩
  · rwa [←r,←s]
  · rw [←r,←s,row_swap]; exact eq

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
