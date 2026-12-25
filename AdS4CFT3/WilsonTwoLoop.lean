import AdS4CFT3.WilsonIndividual
/-! # Two-loop M2 probe: nonzero KK propagators, massless branch and subtraction
Based on Beccaria–Kurlyand–Tseytlin–van Muiden, arXiv:2609.14497v3,
§§3–4. We take the scalar/spinor AdS₂ coincident propagator functions and
three tensor-contracted Wick vertices as standard physical inputs, *not*
their mode cancellation or the two-loop result. The scheme parameter U is
arbitrary. This file does not derive the quartic action by kappa gauge fixing. -/
noncomputable section
namespace AdS4CFT3.Wilson.TwoLoop
open AdS4CFT3.Wilson.Spectral Filter Set
open scoped Topology
/-- Propagators scaled by 2π. U is log Λ, while q is the unscaled zero
mode G_f(0), not set equal to either one-sided limit by fiat. -/
def bG (U d:ℝ):ℝ:=U-psi d
def fG (U q m:ℝ):ℝ:=if m=0 then 2*Real.pi*q else m*(U-psi |m|-1/(2*|m|))
def mode (U q p:ℝ):ℝ:=
  (2*p*(p-1)*bG U (1/2+|p-3/2|)+6*p*(p+1)*bG U (1/2+|p+1/2|)-
    2*(p+1)*fG U q p-6*p*fG U q (p-1))/(2*Real.pi)
theorem massless_jump_pos (U q:ℝ):
    Tendsto (fun m=>fG U q m/(2*Real.pi)) (𝓝[>] 0) (𝓝 (1/(4*Real.pi))):=by
  have h1:Tendsto (fun m:ℝ=>m+1) (𝓝 0) (𝓝 1):=by
    simpa only [id_eq,zero_add] using (tendsto_id (x:=𝓝 (0:ℝ))).add_const 1
  have hψ:Tendsto (fun m:ℝ=>psi (m+1)) (𝓝 0) (𝓝 (psi 1)):=by
    simpa only [Function.comp_def] using (psi_cont zero_lt_one).tendsto.comp h1
  have h:=(tendsto_id (x:=𝓝 (0:ℝ))).mul (hψ.const_sub U)
  have h':=((h.add_const (1/2:ℝ)).div_const (2*Real.pi)).mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  simp only [id_eq,zero_mul,zero_add] at h'
  convert h'.congr' ?_ using 1
  · field_simp [Real.pi_ne_zero] <;> ring
  filter_upwards [self_mem_nhdsWithin] with m hm
  change 0<m at hm;rw [fG,if_neg hm.ne',abs_of_pos hm,psi_step hm]
  field_simp [hm.ne',Real.pi_ne_zero] <;> ring
private theorem fG_neg (U q:ℝ){m:ℝ}(hm:m≠0): fG U q (-m)= -fG U q m:=by simp [fG,hm,abs_neg]
theorem massless_jump_neg (U q:ℝ):
    Tendsto (fun m=>fG U q m/(2*Real.pi)) (𝓝[<] 0) (𝓝 (-(1/(4*Real.pi)))):=by
  have hn:Tendsto (fun m:ℝ=> -m) (𝓝[<] 0) (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · simpa only [neg_zero] using ((continuous_neg.continuousAt (x:=0)).tendsto.mono_left (nhdsWithin_le_nhds (s:=Iio (0:ℝ))))
    · filter_upwards [self_mem_nhdsWithin] with m hm;change m<0 at hm;change 0< -m;linarith
  have h:=(massless_jump_pos U q).comp hn
  apply h.neg.congr';filter_upwards [self_mem_nhdsWithin] with m hm
  change m<0 at hm;change -(fG U q (-m)/(2*Real.pi))=_
  rw [fG_neg U q hm.ne];ring
theorem paired_mode (U q:ℝ){p:ℝ}(hp:3/2≤p): mode U q p + mode U q (-p) = -1/Real.pi := by
  have h1:0<p-1:=by linarith
  have h0:0<p:=by linarith
  have h2:0<p+1:=by linarith
  have H1:=psi_step h1;rw [show p-1+1=p by ring] at H1
  have H2:=psi_step h0;have H3:=psi_step h2;rw [show p+1+1=p+2 by ring] at H3
  unfold mode bG
  rw [abs_of_nonneg (by linarith:0≤p-3/2),abs_of_nonneg (by linarith:0≤p+1/2),
    abs_of_nonpos (by linarith:-p-3/2≤0),abs_of_nonpos (by linarith:-p+1/2≤0)]
  rw [show 1/2+(p-3/2)=p-1 by ring,show 1/2+(p+1/2)=p+1 by ring,
    show 1/2+-(-p-3/2)=p+2 by ring, show 1/2+-(-p+1/2)=p by ring,
    show -p-1= -(p+1) by ring,fG_neg U q h0.ne',fG_neg U q h2.ne']
  simp only [fG,if_neg h0.ne',if_neg h1.ne',if_neg h2.ne',abs_of_pos h0,abs_of_pos h1,abs_of_pos h2]
  rw [show psi (p-1)=psi p-1/(p-1) by linarith,H3,H2]
  field_simp [h1.ne',h2.ne',h0.ne',Real.pi_ne_zero] <;> ring
theorem zero_mode (U q:ℝ):mode U q 0= -2*q:=by
  simp [mode,fG];field_simp [Real.pi_ne_zero] <;> ring
/-- Symmetric KK cutoff, subtracting the asymptotic paired term and
restoring its zeta-regularized count. -/
def traceCut (k:ℕ)(U q:ℝ)(M:ℕ):ℝ:= k/(4*Real.pi)*
  (mode U q 0 + (∑ j ∈ Finset.range M,
    (mode U q ((k:ℝ)*(j+1)/2)+mode U q (-((k:ℝ)*(j+1)/2))+1/Real.pi))
      -(riemannZeta 0).re/Real.pi)
theorem trace_cut (k:ℕ)(hk:2<k)(U q:ℝ)(M:ℕ):
    traceCut k U q M= -(k:ℝ)/(2*Real.pi)*(q-1/(4*Real.pi)) := by
  have hh(j:ℕ):3/2≤(k:ℝ)*(j+1)/2:=by
    have h:3≤k*(j+1):=by nlinarith
    have h':(3:ℝ)≤(k:ℝ)*((j:ℝ)+1):=by exact_mod_cast h
    linarith
  unfold traceCut;simp_rw [paired_mode U q (hh _)]
  rw [zero_mode,riemannZeta_zero]
  simp [Complex.div_re,Complex.normSq_ofNat];field_simp [Real.pi_ne_zero] <;> ring
/-- The bosonic, mixed, and fermionic tensor contractions are kept separate. -/
def wick4 (b f:ℝ):ℝ:= -(3/8)*b^2+(3/4)*b*f-(3/8)*f^2
def twoLoop (k:ℝ)(b f:ℝ):ℝ:=8*(-8*Real.pi^2/k)*wick4 b f
theorem wick_square (k b f:ℝ):twoLoop k b f=24*Real.pi^2/k*(b-f)^2:=by unfold twoLoop wick4;ring
theorem two_loop_cut {k:ℕ}(hk:2<k)(U q b f:ℝ)(M:ℕ)(H:b-f=traceCut k U q M):
    twoLoop k b f=6*k*(q-1/(4*Real.pi))^2:=by
  rw [wick_square,H,trace_cut _ hk]
  have hk0:(k:ℝ)≠0:=by exact_mod_cast (Nat.zero_lt_of_lt hk).ne'
  field_simp [hk0,Real.pi_ne_zero] <;>ring
theorem susy_two_loop_zero {k:ℕ}(hk:2<k)(U b f:ℝ)(M:ℕ)
    (H:b-f=traceCut k U (1/(4*Real.pi)) M):twoLoop k b f=0:=by rw [two_loop_cut hk U _ b f M H];ring
/-- Separate bosonic and fermionic amplitudes before the common UV subtraction. -/
def boson (U p:ℝ):ℝ:=(2*p*(p-1)*bG U (1/2+|p-3/2|)+6*p*(p+1)*bG U (1/2+|p+1/2|))/(2*Real.pi)
def fermion (U q p:ℝ):ℝ:=(2*(p+1)*fG U q p+6*p*fG U q (p-1))/(2*Real.pi)
def pKK (k j:ℕ):ℝ:=(k:ℝ)*(j+1)/2
def symSum (h:ℝ→ℝ)(k M:ℕ):ℝ:=h 0+∑j∈Finset.range M,(h (pKK k j)+h (-(pKK k j)))
def bosonCut (k M:ℕ)(U c:ℝ):ℝ:=k/(4*Real.pi)*
  (symSum (boson U) k M+(M:ℝ)/Real.pi-(riemannZeta 0).re/Real.pi)-c
def fermionCut (k M:ℕ)(U q c:ℝ):ℝ:=k/(4*Real.pi)*symSum (fermion U q) k M-c
theorem traces_equal (k M:ℕ)(U q c:ℝ):
    bosonCut k M U c-fermionCut k M U q c = traceCut k U q M := by
  have h(p:ℝ):mode U q p=boson U p-fermion U q p:=by unfold mode boson fermion;ring
  unfold bosonCut fermionCut traceCut symSum
  simp_rw [h]
  have H (j:ℕ):(boson U (pKK k j)-fermion U q (pKK k j)+
      (boson U (-pKK k j)-fermion U q (-pKK k j))+1/Real.pi)=
      (boson U (pKK k j)+boson U (-pKK k j))-
        (fermion U q (pKK k j)+fermion U q (-pKK k j))+1/Real.pi:=by ring
  simp_rw [show ∀j:ℕ,(k:ℝ)*(j+1)/2=pKK k j from fun _=>rfl,H,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul];ring
/-- At *every* symmetric cutoff the quartic contractions of individually
summed propagators give the same result, independently of both the common
counterterm c and the log Λ scale U. -/
theorem individual_two_loop {k:ℕ}(hk:2<k)(M:ℕ)(U q c:ℝ):
    twoLoop k (bosonCut k M U c) (fermionCut k M U q c)=6*k*(q-1/(4*Real.pi))^2:=
  two_loop_cut hk U q _ _ M (traces_equal k M U q c)
#print axioms individual_two_loop
#print axioms massless_jump_pos
#print axioms paired_mode
#print axioms two_loop_cut
#print axioms susy_two_loop_zero
end AdS4CFT3.Wilson.TwoLoop
