import AdS4CFT3.TwistedABJMActualPrincipalLabelRange
/-! # Finite strict-strip spectrum from actual canonical Bethe labels

Fix one lower log angle in [0,2π/k) using the true common center
shift. In the balanced physical principal chamber, every such
labelled log solution has all its Bethe integers in the finite
interval just proved. The exact global log injection gives an
injective code of these solutions into finite integer vectors,
with count at most (N+2k+4)^(2N). Every strict-strip vacuum
has a center-related canonical representative. This is an
independent physical strict-strip count, not a classification of
other angular chambers or of signed large-rank contributions.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Set
variable {N k:ℕ}

def actualPrincipalCanonicalVacua(k:ℕ)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N):Set (CoeffPoint N):=
  {w|actualPrincipalCartanStrip θ w∧
    solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))∧
    0≤(w (.inl i0)).im∧(w (.inl i0)).im<2*Real.pi/(k:ℝ)}

theorem actual_principal_canonical_center_rep(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)(w:CoeffPoint N)
    (H:actualPrincipalCartanStrip θ w)
    (V:solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint w)) (upperTuple (actualExpCartanLogPoint w))):
    ∃v∈actualPrincipalCanonicalVacua k η θ i0,∃e:ℂ,e^k=1∧
      ∀u,actualExpCartanLogPoint v u=e*actualExpCartanLogPoint w u:=by
  obtain ⟨n,L⟩:=(actual_principal_vacuum_iff_labels k η θ w H).mp V
  obtain ⟨r,G⟩:=actual_principal_center_gauge_shift hk w i0
  let v:=actualPrincipalCommonShift w (actualPrincipalLabelShift k r)
  have S:actualPrincipalCartanStrip θ v:=actual_principal_shift_preserves_strip θ w _ H
  have Lab:actualPrincipalIntegerLabel k η θ v (fun u=>n u+r):=
    actual_principal_integer_shift_transport hk η θ w n r L
  have V':solutions k (Complex.exp η) (actualPhysicalAngleFugacity θ)
      (lowerTuple (actualExpCartanLogPoint v)) (upperTuple (actualExpCartanLogPoint v)):=
    (actual_principal_vacuum_iff_labels k η θ v S).mpr ⟨_,Lab⟩
  refine ⟨v,⟨S,V',G⟩,Complex.exp (actualPrincipalLabelShift k r),actual_principal_label_shift_center hk r,?_⟩
  intro u
  change Complex.exp (w u+actualPrincipalLabelShift k r)=Complex.exp (actualPrincipalLabelShift k r)*Complex.exp (w u)
  rw [Complex.exp_add,mul_comm]

theorem actual_principal_canonical_label_code(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (T: -Real.pi≤η.im∧η.im≤Real.pi):
    ∃f:actualPrincipalCanonicalVacua k η θ i0→(CoeffIndex N→Fin (N+2*k+4)),Function.Injective f:=by
  let S:=actualPrincipalCanonicalVacua k η θ i0
  have V(w:S):∃n:CoeffIndex N→ℤ,actualPrincipalIntegerLabel k η θ w.val n:=
    (actual_principal_vacuum_iff_labels k η θ w.val w.property.1).mp w.property.2.1
  choose n L using V
  have G(w:S)(u:CoeffIndex N):-(N:ℤ)-(k:ℤ)-1<n w u∧n w u<(k:ℤ)+2:=
    actual_principal_gauge_fixed_label_range hk η θ w.val i0 P Bal w.property.1 T w.property.2.2 (L w) u
  have pos(w:S)(u:CoeffIndex N):0≤n w u+(N:ℤ)+(k:ℤ)+1:=by have :=(G w u).1;omega
  have bound(w:S)(u:CoeffIndex N):(n w u+(N:ℤ)+(k:ℤ)+1).toNat<N+2*k+4:=by
    have h:=Int.toNat_of_nonneg (pos w u)
    have uB: n w u<(k:ℤ)+2:=(G w u).2
    omega
  let f(w:S)(u:CoeffIndex N):Fin (N+2*k+4):=
    ⟨(n w u+(N:ℤ)+(k:ℤ)+1).toNat,bound w u⟩
  have inj:Function.Injective f:=by
    intro a b Eq
    have E:n a=n b:=by
      funext u
      have V:=congrArg Fin.val (congrFun Eq u)
      change (n a u+(N:ℤ)+(k:ℤ)+1).toNat=(n b u+(N:ℤ)+(k:ℤ)+1).toNat at V
      have A:=Int.toNat_of_nonneg (pos a u)
      have B:=Int.toNat_of_nonneg (pos b u)
      omega
    have B':actualPrincipalIntegerLabel k η θ b.val (n a):=by rw [E];exact L b
    exact Subtype.ext (actual_principal_fixed_integer_unique hk η θ a.property.1 b.property.1 (L a) B')
  exact ⟨f,inj⟩

theorem actual_principal_canonical_finite_count(hk:0<k)(η:ℂ)(θ:Fin 4→ℝ)(i0:Fin N)
    (P:∀a,0<θ a∧θ a<Real.pi)(Bal:(∑a:Fin 4,θ a)=2*Real.pi)
    (T: -Real.pi≤η.im∧η.im≤Real.pi):
    (actualPrincipalCanonicalVacua k η θ i0).Finite∧
      Nat.card (actualPrincipalCanonicalVacua k η θ i0)≤(N+2*k+4)^(2*N):=by
  obtain ⟨f,F⟩:=actual_principal_canonical_label_code hk η θ i0 P Bal T
  haveI : Finite (actualPrincipalCanonicalVacua k η θ i0):=Finite.of_injective f F
  letI := Fintype.ofFinite (actualPrincipalCanonicalVacua k η θ i0)
  have B:=Fintype.card_le_of_injective f F
  have C:Fintype.card (CoeffIndex N)=2*N:=by simp [CoeffIndex];omega
  rw [Fintype.card_fun,Fintype.card_fin,C] at B
  exact ⟨Set.toFinite _,by simpa only [Nat.card_eq_fintype_card] using B⟩

#print axioms actual_principal_canonical_finite_count
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
