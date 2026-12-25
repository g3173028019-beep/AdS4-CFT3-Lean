import AdS4CFT3.HydroSpectralGlobalRNPolarEnergy

/-!
# No genuine poles in the closed retarded RN half-plane at nonzero momentum

A putative homogeneous source forces zero boundary power. Nonnegative
bulk energy would then force nonnegative power all the way up to the
horizon. The unit ingoing wave has strictly *negative* horizon power at
every nonzero Laplace frequency, even on the imaginary axis. At exactly
zero frequency the static energy starts and ends at zero while its
positive potential energy is nonzero close to the horizon. The only
unreduced Robin zero in the right half-plane on the complementary
sheet is thus an artificial, common Darboux zero.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 530000
open Real Complex Set Filter
open scoped Topology ComplexConjugate
namespace AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
open Hor.RN

theorem wall_zero_power {a : ℝ} (ha : a<3) (k m : ℝ) {s : ℂ} (hs : 0≤s.re)
    (z : reducedSource ha k m hs=0) : energy ha k m hs 0=0 := by
  have j:=(port_source ha k m hs).1
  unfold energy power powerPair; rw [j,z,mul_zero,mul_zero,Complex.zero_re,mul_zero]

theorem nonzero_frequency_regular {a k m : ℝ} (ha : a<3) (sh : Sheet a k m)
    (d : ∀u∈Icc (0:ℝ) 1, 0<affine k m u) {s : ℂ} (hs : 0≤s.re) (sn : s≠0) :
    reducedSource ha k m hs≠0 := by
  intro z
  have start:=wall_zero_power ha k m hs z
  have monot:=energy_monotone ha sh hs d
  have tip := power_at_horizon ha k m hs
  have neg : -(Complex.normSq s)*(affine k m 1)^2<0 :=
    mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Complex.normSq_pos.mpr sn)) (sq_pos_of_pos (d 1 (by norm_num)))
  obtain ⟨u,hu,n⟩ := (Hor.SoundK.left_dom.and (tip.eventually_lt_const neg)).exists
  have h : u∈Ico (0:ℝ) 1 := ⟨hu.1.le,hu.2⟩
  have e:=monot (show (0:ℝ)∈Ico 0 1 by norm_num) h hu.1.le
  rw [start] at e
  exact (not_lt_of_ge e) (mul_neg_of_pos_of_neg (attenuation_positive s (d u ⟨h.1,h.2.le⟩).ne') n)

private theorem static_tip {a k m : ℝ} (ha : a<3) (dh : affine k m 1≠0) :
    Tendsto (energy ha k m (s:=0) (by simp)) (𝓝[<](1:ℝ)) (𝓝 0) := by
  have c : ContinuousAt (fun u:ℝ=>1/(affine k m u)^2) 1 :=
    continuousAt_const.div (((affineD k m 1).continuousAt).pow 2) (pow_ne_zero 2 dh)
  have v:=power_at_horizon ha k m (s:=0) (by simp)
  simp only [Complex.normSq_zero,neg_zero,zero_mul] at v
  have w:=(c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (1:ℝ)))).mul v
  unfold energy; simp only [attenuation,Complex.zero_re,mul_zero,zero_mul,Real.exp_zero]
  simpa only [Complex.zero_re,mul_zero,zero_mul,Real.exp_zero] using w

theorem static_regular {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kn : k≠0)
    (d : ∀u∈Icc (0:ℝ) 1, 0<affine k m u) : reducedSource ha k m (s:=0) (by simp)≠0 := by
  intro z
  have h0 : 0≤(0:ℂ).re := by simp
  let G:=energy ha k m (s:=0) h0
  have start:=wall_zero_power ha k m h0 z
  have tip:=static_tip ha (d 1 (by norm_num)).ne'
  have M:=energy_monotone ha sh h0 d
  have zeros (x:ℝ) (h:x∈Ico (0:ℝ) 1) : G x=0 := by
    have l:=M (show (0:ℝ)∈Ico 0 1 by norm_num) h h.1
    rw [start] at l
    apply le_antisymm _ l
    apply le_of_tendsto_of_tendsto tendsto_const_nhds tip
    filter_upwards [Hor.SoundK.left_dom,(eventually_gt_nhds h.2).filter_mono nhdsWithin_le_nhds] with y p q
    exact M h ⟨p.1.le,p.2⟩ q.le
  have hz:=((port_limit ha k m h0).1).eventually_ne (Complex.ofReal_ne_zero.mpr (d 1 (by norm_num)).ne')
  obtain ⟨x,hx,H⟩:=(Hor.SoundK.left_dom.and hz).exists
  have h : x∈Ico (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  have dp:=d x ⟨h.1,h.2.le⟩
  have C : G =ᶠ[𝓝 x] fun _:ℝ=>0 := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y h
    exact zeros y ⟨h.1.le,h.2⟩
  have D:=energyD ha sh h0 h dp.ne'
  have zero : bulkDensity ha k m h0 x=0 := D.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq C)
  have strict : 0<bulkDensity ha k m h0 x := mul_pos (attenuation_positive 0 dp.ne')
    (static_dissipation (inv_nonneg.mpr (Planar.positive ha h.1 h.2).le)
      (div_pos (sq_pos_of_ne_zero kn) dp) H _)
  exact strict.ne' zero

theorem closed_halfplane_regular {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kn : k≠0)
    (d : ∀u∈Icc (0:ℝ) 1, 0<affine k m u) {s : ℂ} (hs : 0≤s.re) :
    reducedSource ha k m hs≠0 := by
  by_cases z:s=0
  · subst s; exact static_regular ha sh kn d
  · exact nonzero_frequency_regular ha sh d hs z

theorem both_sheets_regular {a k : ℝ} (ap : 0<a) (ha : a<3) (kp : 0<k)
    {s : ℂ} (hs : 0≤s.re) :
    reducedSource ha k (rightRoot a k) hs≠0 ∧ reducedSource ha k (leftRoot a k) hs≠0 := by
  obtain ⟨x,y⟩:=physical_sheets ap kp.le
  obtain ⟨X,Y⟩:=physical_weights ap ha kp
  exact ⟨closed_halfplane_regular ha x kp.ne' X hs,closed_halfplane_regular ha y kp.ne' Y hs⟩

theorem raw_zero_iff {a k m : ℝ} (ha : a<3) (sh : Sheet a k m) (kn : k≠0) (mn : m≠0)
    (d : ∀u∈Icc (0:ℝ) 1, 0<affine k m u) {s : ℂ} (hs : 0≤s.re) :
    robin ha k m hs=0 ↔ s= -(Optical.B k m:ℂ) := by
  rw [(cancel_special ha sh kn mn hs).1,mul_eq_zero]
  simp only [closed_halfplane_regular ha sh kn d hs,or_false,add_eq_zero_iff_eq_neg]

end AdS4CFT3.Planar.Hydro.Spectral.GlobalRN
