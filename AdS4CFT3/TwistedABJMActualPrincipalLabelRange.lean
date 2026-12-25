import AdS4CFT3.TwistedABJMActualPrincipalMatterPhaseWindow
import AdS4CFT3.TwistedABJMActualPrincipalLabelCenterWeyl
/-! # Actual principal-strip integer budget after a physical center choice

Balance ΣΔ=2π gives each original log matter imaginary part in
(−2π,0). Summing rows gives direct finite bounds on each Bethe
integer. A common center shift chooses one lower log angle in
[0,2π/k), preserving the true oriented pair strip and relating
holonomies by a k-th root. Every pair angle lies in (−π,π), so
all lower angles lie in (−2π,2π+2π/k), upper in (−π,π+2π/k).
For topological log imag in [−π,π], all integer labels fit
one finite interval [−(N+k+1), k+2]. This is a concrete
physical principal-strip label restriction, independent of
algebraic degree counts and without asserting roots exhaust
that strip or dominate the full index.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Finset Complex
variable {N k:ℕ}

theorem actual_principal_lower_label_phase_bounds(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(H:actualPrincipalCartanStrip θ w)
    {n:CoeffIndex N→ℤ}(L:actualPrincipalIntegerLabel k η θ w n)(i:Fin N):
    (k:ℝ)*(w (.inl i)).im-2*Real.pi*N<(n (.inl i):ℝ)*(2*Real.pi)∧
      (n (.inl i):ℝ)*(2*Real.pi)<(k:ℝ)*(w (.inl i)).im:=by
  have P(j:Fin N): -2*Real.pi<(actualPrincipalCartanLogEdges θ w i j).im∧
      (actualPrincipalCartanLogEdges θ w i j).im<0:=
    actual_principal_matter_phase_window θ _ Bal (H i j)
  have Slo:(∑_:Fin N,-2*Real.pi)<∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).im:=
    sum_lt_sum_of_nonempty ⟨i,mem_univ i⟩ (fun j _=>(P j).1)
  have Sup:(∑j:Fin N,(actualPrincipalCartanLogEdges θ w i j).im)<∑_:Fin N,(0:ℝ):=
    sum_lt_sum_of_nonempty ⟨i,mem_univ i⟩ (fun j _=>(P j).2)
  have E:=congrArg Complex.im (L (.inl i))
  change ((k:ℂ)*w (.inl i)+∑j:Fin N,actualPrincipalCartanLogEdges θ w i j).im=
    ((n (.inl i):ℂ)*(2*(Real.pi:ℂ)*I)).im at E
  simp only [Complex.add_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at E
  norm_num at E
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero] at Slo Sup
  constructor <;>linarith

theorem actual_principal_upper_label_phase_bounds(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (Bal:(∑a:Fin 4,θ a)=2*Real.pi)(H:actualPrincipalCartanStrip θ w)
    {n:CoeffIndex N→ℤ}(L:actualPrincipalIntegerLabel k η θ w n)(j:Fin N):
    η.im+(k:ℝ)*(w (.inr j)).im-2*Real.pi*N<(n (.inr j):ℝ)*(2*Real.pi)∧
      (n (.inr j):ℝ)*(2*Real.pi)<η.im+(k:ℝ)*(w (.inr j)).im:=by
  have P(i:Fin N): -2*Real.pi<(actualPrincipalCartanLogEdges θ w i j).im∧
      (actualPrincipalCartanLogEdges θ w i j).im<0:=
    actual_principal_matter_phase_window θ _ Bal (H i j)
  have Slo:(∑_:Fin N,-2*Real.pi)<∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).im:=
    sum_lt_sum_of_nonempty ⟨j,mem_univ j⟩ (fun i _=>(P i).1)
  have Sup:(∑i:Fin N,(actualPrincipalCartanLogEdges θ w i j).im)<∑_:Fin N,(0:ℝ):=
    sum_lt_sum_of_nonempty ⟨j,mem_univ j⟩ (fun i _=>(P i).2)
  have E:=congrArg Complex.im (L (.inr j))
  change (η+((k:ℂ)*w (.inr j)+∑i:Fin N,actualPrincipalCartanLogEdges θ w i j)).im=
    ((n (.inr j):ℂ)*(2*(Real.pi:ℂ)*I)).im at E
  simp only [Complex.add_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at E
  norm_num at E
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero] at Slo Sup
  constructor <;>linarith

theorem actual_principal_pair_angle_bounded(θ:Fin 4→ℝ)(w:CoeffPoint N)
    (P:∀a,0<θ a∧θ a<Real.pi)(H:actualPrincipalCartanStrip θ w)(i j:Fin N):
    -Real.pi<(w (.inr j)).im-(w (.inl i)).im∧(w (.inr j)).im-(w (.inl i)).im<Real.pi:=by
  have E:0<θ 0-((w (.inr j)).im-(w (.inl i)).im)∧
      θ 0-((w (.inr j)).im-(w (.inl i)).im)<Real.pi:=by
    simpa only [actualPrincipalPairDifference,Complex.sub_im] using (H i j).1
  exact ⟨by linarith [E.2,(P 0).1],by linarith [E.1,(P 0).2]⟩

theorem actual_principal_label_shift_imaginary(k:ℕ)(r:ℤ):
    (actualPrincipalLabelShift k r).im=(r:ℝ)*(2*Real.pi)/(k:ℝ):=by
  unfold actualPrincipalLabelShift
  simp [Complex.div_im,Complex.mul_im,Complex.mul_re,Complex.normSq_apply]
  rw [show (k:ℝ)*(k:ℝ)=(k:ℝ)^2 by ring]
  by_cases h:k=0
  · simp [h]
  · have K:(k:ℝ)≠0:=by exact_mod_cast h
    field_simp [K] <;>ring

theorem actual_principal_center_gauge_shift(hk:0<k)(w:CoeffPoint N)(i:Fin N):
    ∃r:ℤ,0≤(actualPrincipalCommonShift w (actualPrincipalLabelShift k r) (.inl i)).im∧
      (actualPrincipalCommonShift w (actualPrincipalLabelShift k r) (.inl i)).im<2*Real.pi/(k:ℝ):=by
  let t:ℝ:=(k:ℝ)*(w (.inl i)).im/(2*Real.pi)
  let q:ℤ:=⌊t⌋
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have P0:0<2*Real.pi:=by positivity
  have L:0≤t-(q:ℝ):=sub_nonneg.mpr (Int.floor_le t)
  have U:t-(q:ℝ)<1:=by linarith [Int.lt_floor_add_one t]
  refine ⟨-q,?_⟩
  have E:(actualPrincipalCommonShift w (actualPrincipalLabelShift k (-q)) (.inl i)).im=
      (t-(q:ℝ))*(2*Real.pi/(k:ℝ)):=by
    rw [actualPrincipalCommonShift,Complex.add_im,actual_principal_label_shift_imaginary]
    push_cast
    dsimp [t]
    field_simp [K0.ne',P0.ne'] <;>ring
  rw [E]
  exact ⟨mul_nonneg L (by positivity),(mul_lt_mul_of_pos_right U (by positivity)).trans_eq (by ring)⟩

theorem actual_principal_gauge_fixed_angles(hk:0<k)(θ:Fin 4→ℝ)(w:CoeffPoint N)(i0:Fin N)
    (P:∀a,0<θ a∧θ a<Real.pi)(H:actualPrincipalCartanStrip θ w)
    (G:0≤(w (.inl i0)).im∧(w (.inl i0)).im<2*Real.pi/(k:ℝ)):
    (∀i,-2*Real.pi<(w (.inl i)).im∧(w (.inl i)).im<2*Real.pi+2*Real.pi/(k:ℝ))∧
    (∀j,-Real.pi<(w (.inr j)).im∧(w (.inr j)).im<Real.pi+2*Real.pi/(k:ℝ)):=by
  have E(i j:Fin N): -Real.pi<(w (.inr j)).im-(w (.inl i)).im∧
      (w (.inr j)).im-(w (.inl i)).im<Real.pi:=actual_principal_pair_angle_bounded θ w P H i j
  constructor
  · intro i
    have A:=E i i0
    have B:=E i0 i0
    exact ⟨by linarith [A.1,A.2,B.1,B.2,G.1],by linarith [A.1,A.2,B.1,B.2,G.2]⟩
  · intro j
    have A:=E i0 j
    exact ⟨by linarith [A.1,G.1],by linarith [A.2,G.2]⟩

theorem actual_principal_gauge_fixed_label_range(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(w:CoeffPoint N)(i0:Fin N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (H:actualPrincipalCartanStrip θ w)(T: -Real.pi≤η.im∧η.im≤Real.pi)
    (G:0≤(w (.inl i0)).im∧(w (.inl i0)).im<2*Real.pi/(k:ℝ))
    {n:CoeffIndex N→ℤ}(L:actualPrincipalIntegerLabel k η θ w n)(u:CoeffIndex N):
    -(N:ℤ)-(k:ℤ)-1<n u∧n u<(k:ℤ)+2:=by
  have K0:0<(k:ℝ):=by exact_mod_cast hk
  have p0:0<2*Real.pi:=by positivity
  have E:(k:ℝ)*(2*Real.pi/(k:ℝ))=2*Real.pi:=by field_simp
  obtain ⟨AL,AU⟩:=actual_principal_gauge_fixed_angles hk θ w i0 P H G
  cases u with
  | inl i=>
    have A:=actual_principal_lower_label_phase_bounds k η θ w Bal H L i
    have L' :=mul_lt_mul_of_pos_left (AL i).1 K0
    have U' :=mul_lt_mul_of_pos_left (AL i).2 K0
    have Plo: (-(N:ℝ)-(k:ℝ)-1)*(2*Real.pi)<(n (.inl i):ℝ)*(2*Real.pi):=by
      nlinarith [Real.pi_pos,A.1,L']
    have Phi:(n (.inl i):ℝ)*(2*Real.pi)<((k:ℝ)+2)*(2*Real.pi):=by
      nlinarith [Real.pi_pos,A.2,U',E]
    exact ⟨by exact_mod_cast (lt_of_mul_lt_mul_right Plo p0.le),by exact_mod_cast (lt_of_mul_lt_mul_right Phi p0.le)⟩
  | inr j=>
    have A:=actual_principal_upper_label_phase_bounds k η θ w Bal H L j
    have L' :=mul_lt_mul_of_pos_left (AU j).1 K0
    have U' :=mul_lt_mul_of_pos_left (AU j).2 K0
    have Plo: (-(N:ℝ)-(k:ℝ)-1)*(2*Real.pi)<(n (.inr j):ℝ)*(2*Real.pi):=by
      nlinarith [Real.pi_pos,A.1,L',T.1,mul_pos K0 Real.pi_pos]
    have Phi:(n (.inr j):ℝ)*(2*Real.pi)<((k:ℝ)+2)*(2*Real.pi):=by
      nlinarith [Real.pi_pos,A.2,U',E,T.2,mul_pos K0 Real.pi_pos]
    exact ⟨by exact_mod_cast (lt_of_mul_lt_mul_right Plo p0.le),by exact_mod_cast (lt_of_mul_lt_mul_right Phi p0.le)⟩

#print axioms actual_principal_lower_label_phase_bounds
#print axioms actual_principal_center_gauge_shift
#print axioms actual_principal_gauge_fixed_label_range
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
