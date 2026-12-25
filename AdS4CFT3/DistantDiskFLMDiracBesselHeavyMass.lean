import AdS4CFT3.DistantDiskFLMDiracBesselBoundary

/-!
# Source-induced ultraviolet chirality at higher Dirac mass

Above the alternate-quantization window, the leading coefficient of
the opposite chiral component is not the normalizable response. Its
power is z^(1−m), induced locally by the fixed UV source. The regular
bulk solution and the Gamma recursion give coefficient −p/(2m−1)
times the source; this preceding analytic term must be subtracted
before reading the nonlocal CFT two-point function. The physical mass
reflection exchanges the two chiral components with opposite signs.
-/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology
namespace AdS4CFT3.DistantDiskFLM.DiracBessel
open DiracRadial (Pair)

theorem bessel_even (ν x : ℝ) : bessel (-ν) x=bessel ν x := by
  unfold bessel; apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
  intro t _; unfold integrand; rw [show -ν*t= -(ν*t) by ring,cosh_neg]

theorem mass_reflection (p m z : ℝ) :
    (spinor p (-m)).f z= -(spinor p m).g z ∧
    (spinor p (-m)).g z= -(spinor p m).f z := by
  constructor <;> unfold spinor <;> dsimp only
  · rw [show -m-1/2= -(m+1/2) by ring,bessel_even,neg_neg]
  · rw [show -m+1/2= -(m-1/2) by ring,bessel_even]

theorem upper_mass_leading {p m : ℝ} (P : 0<p) (M : 1/2<m) :
    Tendsto (fun z:ℝ=>z^(m-1)*(spinor p m).f z)
      (𝓝[>] (0:ℝ)) (𝓝 (amplitude (m-1/2) p)) := by
  apply (scaled_UV (show 0<m-1/2 by linarith only [M]) P).congr'
  filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  unfold spinor; dsimp only; rw [←mul_assoc,←rpow_add Z]; congr 2; ring

theorem amplitude_step {ν p : ℝ} (N : 0<ν) (P : 0<p) :
    amplitude (ν+1) p=(2*ν/p)*amplitude ν p := by
  unfold amplitude
  rw [Gamma_add_one N.ne',rpow_add P,rpow_one]
  have E : (2:ℝ)^(ν+1-1)=2*2^(ν-1) := by
    rw [show ν+1-1=(ν-1)+1 by ring,rpow_add zero_lt_two,rpow_one]; ring
  rw [E]; field_simp [P.ne',(rpow_pos_of_pos P ν).ne'] <;> ring

theorem local_source_coefficient {p m : ℝ} (P : 0<p) (M : 1/2<m) :
    amplitude (m-1/2) p= -(p/(2*m-1))*source p m := by
  have H:=amplitude_step (show 0<m-1/2 by linarith only [M]) P
  rw [show m-1/2+1=m+1/2 by ring] at H
  unfold source; rw [H]; have M0 : 2*m-1≠0 := by linarith only [M]
  rw [show 2*(m-1/2)=2*m-1 by ring]
  rw [neg_mul_neg,←mul_assoc,div_mul_div_cancel₀ M0,div_self P.ne',one_mul]

theorem fixed_source_upper_mass {p m s : ℝ} (P : 0<p) (M : 1/2<m)
    {Y : Pair} (H : DiracRadial.Solution p m Y)
    (F : Tendsto Y.f atTop (𝓝 0)) (G : Tendsto Y.g atTop (𝓝 0))
    (S : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 s)) :
    Tendsto (fun z:ℝ=>z^(m-1)*Y.f z) (𝓝[>] (0:ℝ)) (𝓝 (-(p/(2*m-1))*s)) := by
  obtain ⟨a,A⟩:=unique_regular P H F G
  have T:=(physical_source P (show -1/2<m by linarith only [M])).const_mul a
  have J : Tendsto (fun z:ℝ=>z^m*Y.g z) (𝓝[>] (0:ℝ)) (𝓝 (a*source p m)) := by
    apply T.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
    rw [(A z Z).2]; ring
  have E : a*source p m=s:=tendsto_nhds_unique J S
  have D:=(upper_mass_leading P M).const_mul a
  rw [local_source_coefficient P M,show a*(-(p/(2*m-1))*source p m)=-(p/(2*m-1))*(a*source p m) by ring,E] at D
  apply D.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  rw [(A z Z).1]; ring

theorem physical_heavy_ratio {p m : ℝ} (P : 0<p) (M : 1/2<m) :
    Tendsto (fun z:ℝ=>(spinor p m).f z/(z*(spinor p m).g z))
      (𝓝[>] (0:ℝ)) (𝓝 (-(p/(2*m-1)))) := by
  have H:=upper_mass_leading P M
  have G:=physical_source P (show -1/2<m by linarith only [M])
  rw [local_source_coefficient P M] at H
  have S0 : source p m≠0:=neg_ne_zero.mpr (amplitude_positive P (show 0<m+1/2 by linarith only [M])).ne'
  have R:=H.div G S0
  rw [mul_div_cancel_right₀ (-(p/(2*m-1))) S0] at R
  apply R.congr'; filter_upwards [self_mem_nhdsWithin] with z (Z:0<z)
  have E : z^m=z^(m-1)*z := by
    calc z^m=z^((m-1)+1):=by congr 1; ring
       _=z^(m-1)*z:=by rw [rpow_add Z,rpow_one]
  have V : z^(m-1)≠0 := (rpow_pos_of_pos Z _).ne'
  have W := (spinor_sign P Z m).2.ne
  change (z^(m-1)*(spinor p m).f z)/(z^m*(spinor p m).g z)=_
  rw [E,mul_assoc,mul_div_mul_left _ _ V]

#print axioms fixed_source_upper_mass
#print axioms physical_heavy_ratio
end AdS4CFT3.DistantDiskFLM.DiracBessel
