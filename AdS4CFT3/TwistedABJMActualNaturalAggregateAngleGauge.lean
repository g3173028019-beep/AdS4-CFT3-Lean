import AdS4CFT3.TwistedABJMActualNaturalAggregateLabelOrbits
import AdS4CFT3.TwistedABJMActualSplitNaturalPhaseRange

/-! # Minimal phase gauge and a sharp actual split Bethe integer budget

For any genuine aggregate-forward log lift, both centered arc
endpoints obey 0<a,b≤π/2. Comparing two angles in the same
gauge node via the other node, or two opposite-node angles
directly using the physical angle center, gives a strict
diameter <π for all 2N angles. The actual common k-th root
center chooses the minimum angle in [0,2π/k). Summing the
true aggregate phase rows at τ=1 bounds all integer labels
between -N+1 and ceil(k/2), regardless of chemical split.
No individual matter-letter sign assumption.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}

theorem actual_split_angle_diameter(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)(i0:Fin N)
    (u v:CoeffIndex N):(w u).im-(w v).im<Real.pi:=by
  have C: -Real.pi/2<actualSplitAngleCenter θ∧actualSplitAngleCenter θ<Real.pi/2:=by
    unfold actualSplitAngleCenter
    constructor <;>linarith [(P 0).1,(P 0).2,(P 1).1,(P 1).2]
  have A:actualSplitLowerAngle θ≤Real.pi/2:=(actual_split_centered_parameters θ P Bal).1.2.1
  have B:actualSplitUpperAngle θ≤Real.pi/2:=(actual_split_centered_parameters θ P Bal).1.2.2.2
  have E(i j:Fin N):-actualSplitUpperAngle θ<(w (.inr j)).im-(w (.inl i)).im-actualSplitAngleCenter θ∧
      (w (.inr j)).im-(w (.inl i)).im-actualSplitAngleCenter θ<actualSplitLowerAngle θ:=by
    simpa only [actualSplitNaturalStrip,actualSplitShiftedPair,Complex.sub_im,
      Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,one_mul,zero_add] using S i j
  cases u with
  | inl i=>
    cases v with
    | inl j=>linarith [(E i i0).1,(E j i0).2,A,B]
    | inr j=>linarith [(E i j).1,B,C.1]
  | inr i=>
    cases v with
    | inl j=>linarith [(E j i).2,A,C.2]
    | inr j=>linarith [(E i0 i).2,(E i0 j).1,A,B]

theorem actual_split_minimal_gauge_shift(hk:0<k)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)(i0:Fin N):
    ∃r:ℤ,∀u,0≤(actualPrincipalCommonShift w (actualPrincipalLabelShift k r) u).im∧
      (actualPrincipalCommonShift w (actualPrincipalLabelShift k r) u).im<Real.pi+2*Real.pi/(k:ℝ):=by
  obtain ⟨m,_,M⟩:=Finset.exists_min_image (Finset.univ:Finset (CoeffIndex N)) (fun u=>(w u).im)
    ⟨.inl i0,Finset.mem_univ _⟩
  let t:ℝ:=(k:ℝ)*(w m).im/(2*Real.pi)
  let q:ℤ:=⌊t⌋
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have PP:0<2*Real.pi:=by positivity
  have L:0≤t-(q:ℝ):=sub_nonneg.mpr (Int.floor_le t)
  have U:t-(q:ℝ)<1:=by linarith [Int.lt_floor_add_one t]
  let d:=actualPrincipalLabelShift k (-q)
  have D:(w m+d).im=(t-(q:ℝ))*(2*Real.pi/(k:ℝ)):=by
    rw [Complex.add_im,show d.im=(-q:ℤ)*(2*Real.pi)/(k:ℝ) from actual_principal_label_shift_imaginary k (-q)]
    push_cast
    dsimp [t]
    field_simp [K.ne',PP.ne'] <;>ring
  have Q:0≤(w m+d).im∧(w m+d).im<2*Real.pi/(k:ℝ):=by
    rw [D]
    exact ⟨mul_nonneg L (by positivity),(mul_lt_mul_of_pos_right U (by positivity)).trans_eq (by ring)⟩
  refine ⟨-q,fun u=>?_⟩
  have A:=M u (Finset.mem_univ u)
  have B:=actual_split_angle_diameter θ P Bal w S i0 u m
  change 0≤(w u+d).im∧(w u+d).im<Real.pi+2*Real.pi/(k:ℝ)
  simp only [Complex.add_im] at Q ⊢
  exact ⟨by linarith,by linarith⟩

theorem actual_split_minimal_label_range(hk:0<k)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)
    (G:∀u,0≤(w u).im∧(w u).im<Real.pi+2*Real.pi/(k:ℝ))
    {n:CoeffIndex N→ℤ}(L:actualSplitIntegerLabel k 0 θ w n)(u:CoeffIndex N):
    -(N:ℤ)<n u∧2*n u<(k:ℤ)+2:=by
  have K:0<(k:ℝ):=by exact_mod_cast hk
  have p0:0<Real.pi:=Real.pi_pos
  have p2:0<2*Real.pi:=by positivity
  have E:(k:ℝ)*(2*Real.pi/(k:ℝ))=2*Real.pi:=by field_simp
  have Ephase(i j:Fin N):-2*Real.pi<(actualSplitCartanEdges θ w i j).im∧(actualSplitCartanEdges θ w i j).im<0:=
    actual_split_natural_phase_range _ _ (actual_split_centered_parameters θ P Bal).1 _ (S i j)
  have H(f:Fin N→ℝ)(i0:Fin N)(F:∀i,-2*Real.pi<f i∧f i<0):
      -2*Real.pi*N<∑i,f i∧(∑i,f i)<0:=by
    have A:(∑_:Fin N,-2*Real.pi)<∑i,f i:=
      sum_lt_sum_of_nonempty ⟨i0,mem_univ i0⟩ (fun j _=>(F j).1)
    have B:(∑i,f i)<∑_:Fin N,(0:ℝ):=
      sum_lt_sum_of_nonempty ⟨i0,mem_univ i0⟩ (fun j _=>(F j).2)
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_zero,zero_mul,mul_comm (N:ℝ)] using And.intro A B
  have work: (k:ℝ)*(w u).im-2*Real.pi*N<(n u:ℝ)*(2*Real.pi)∧
      (n u:ℝ)*(2*Real.pi)<(k:ℝ)*(w u).im:=by
    cases u with
    | inl i=>
      have T:=H (fun j=> (actualSplitCartanEdges θ w i j).im) i (Ephase i)
      have A:=congrArg Complex.im (L (.inl i))
      change ((k:ℂ)*w (.inl i)+∑j:Fin N,actualSplitCartanEdges θ w i j).im=
        ((n (.inl i):ℂ)*(2*(Real.pi:ℂ)*I)).im at A
      simp only [Complex.add_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
        Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at A
      norm_num at A
      exact ⟨by linarith [T.1],by linarith [T.2]⟩
    | inr j=>
      have T:=H (fun i=> (actualSplitCartanEdges θ w i j).im) j (fun i=>Ephase i j)
      have A:=congrArg Complex.im (L (.inr j))
      change (0+((k:ℂ)*w (.inr j)+∑i:Fin N,actualSplitCartanEdges θ w i j)).im=
        ((n (.inr j):ℂ)*(2*(Real.pi:ℂ)*I)).im at A
      simp only [zero_add,Complex.add_im,Complex.im_sum,Complex.mul_im,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
        Complex.intCast_re,Complex.intCast_im,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,zero_mul,mul_zero,zero_add,add_zero,mul_one] at A
      norm_num at A
      exact ⟨by linarith [T.1],by linarith [T.2]⟩
  have A:=mul_nonneg K.le (G u).1
  have B:=mul_lt_mul_of_pos_left (G u).2 K
  rw [mul_add,E] at B
  have lo:(-(N:ℝ))*(2*Real.pi)<(n u:ℝ)*(2*Real.pi):=by nlinarith [work.1]
  have hi:(2*(n u:ℝ))*Real.pi<((k:ℝ)+2)*Real.pi:=by nlinarith [work.2]
  exact ⟨by exact_mod_cast (lt_of_mul_lt_mul_right lo p2.le),
    by exact_mod_cast (lt_of_mul_lt_mul_right hi p0.le)⟩

theorem actual_split_centered_label_budget(hk:0<k)(θ:Fin 4→ℝ)(P:∀a,0<θ a∧θ a<Real.pi)
    (Bal:∑a:Fin 4,θ a=2*Real.pi)(w:CoeffPoint N)(S:actualSplitCartanStrip θ w)(i0:Fin N)
    {n:CoeffIndex N→ℤ}(L:actualSplitIntegerLabel k 0 θ w n):
    ∃r:ℤ,∀u,-(N:ℤ)+1≤n u+r∧n u+r≤(k+1)/2:=by
  obtain ⟨r,G⟩:=actual_split_minimal_gauge_shift hk θ P Bal w S i0
  let v:=actualPrincipalCommonShift w (actualPrincipalLabelShift k r)
  have S':actualSplitCartanStrip θ v:=actual_split_shift_strip θ _ _ S
  have L':actualSplitIntegerLabel k 0 θ v (fun u=>n u+r):=actual_split_center_label hk 0 θ w n r L
  refine ⟨r,fun u=>?_⟩
  obtain ⟨A,B⟩:=actual_split_minimal_label_range hk θ P Bal v S' G L' u
  push_cast
  omega

#print axioms actual_split_centered_label_budget
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
