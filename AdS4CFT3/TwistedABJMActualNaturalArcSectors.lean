import AdS4CFT3.TwistedABJMActualReverseOrientationFullSignedIndex

/-! # Complete physical two-arc decomposition of actual Bethe roots

For an angular center δ and positive half-widths a,b≤π/2,
the genuine relative holonomy pair belongs to the forward
arc when arg(exp(-iδ)r)∈(-b,a), and the reverse arc when
arg(-exp(-iδ)r)∈(-a,b). These are disjoint physical
conditions on nonzero ratios, not arbitrary independent
logarithm branches. They include the asymmetric aggregate
four-flavor natural strip once its physical parameters
are supplied. A whole Weyl orbit lies in a coherent arc
only when every pair does; mixed pairs and angular walls
remain in the exact complement.

The CP69 true reverse reflection exchanges the two
classes at center -δ. The compensated antiunitary root
reflection preserves their individual phase intervals
and therefore the mixed complement as well.
-/
noncomputable section
open scoped Classical ComplexConjugate
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N k:ℕ}{τ ell:ℂ}{Y H:Flavors}

def actualRotatedRatio (δ:ℝ)(r:ℂ):ℂ:=Complex.exp (-I*(δ:ℂ))*r

def actualForwardRatioArc (δ a b:ℝ)(r:ℂ):Prop:=
  -b<Complex.arg (actualRotatedRatio δ r)∧Complex.arg (actualRotatedRatio δ r)<a

def actualReverseRatioArc (δ a b:ℝ)(r:ℂ):Prop:=
  -a<Complex.arg (-actualRotatedRatio δ r)∧Complex.arg (-actualRotatedRatio δ r)<b

def actualForwardPointArc (δ a b:ℝ)(z:CoeffPoint N):Prop:=
  ∀i j,actualForwardRatioArc δ a b (upperTuple z j/lowerTuple z i)

def actualReversePointArc (δ a b:ℝ)(z:CoeffPoint N):Prop:=
  ∀i j,actualReverseRatioArc δ a b (upperTuple z j/lowerTuple z i)

theorem actual_rotated_ratio_nonzero (δ:ℝ){r:ℂ}(R:r≠0):actualRotatedRatio δ r≠0:=
  mul_ne_zero (Complex.exp_ne_zero _) R

theorem actual_forward_ratio_positive_real {δ a b:ℝ}{r:ℂ}(R:r≠0)
    (A:a≤Real.pi/2)(B:b≤Real.pi/2)(F:actualForwardRatioArc δ a b r):
    0<(actualRotatedRatio δ r).re:=by
  have h:|Complex.arg (actualRotatedRatio δ r)|<Real.pi/2:=abs_lt.mpr ⟨by linarith [F.1],F.2.trans_le A⟩
  exact (Complex.abs_arg_lt_pi_div_two_iff.mp h).resolve_right (actual_rotated_ratio_nonzero δ R)

theorem actual_reverse_ratio_negative_real {δ a b:ℝ}{r:ℂ}(R:r≠0)
    (A:a≤Real.pi/2)(B:b≤Real.pi/2)(F:actualReverseRatioArc δ a b r):
    (actualRotatedRatio δ r).re<0:=by
  have h:|Complex.arg (-actualRotatedRatio δ r)|<Real.pi/2:=abs_lt.mpr ⟨by linarith [F.1],F.2.trans_le B⟩
  have E:0<(-actualRotatedRatio δ r).re:=(Complex.abs_arg_lt_pi_div_two_iff.mp h).resolve_right
    (neg_ne_zero.mpr (actual_rotated_ratio_nonzero δ R))
  simpa only [Complex.neg_re,neg_pos] using E

theorem actual_arc_points_disjoint {δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    (i0:Fin N){z:CoeffPoint N}(R:∀i,z i≠0)
    (F:actualForwardPointArc δ a b z)(G:actualReversePointArc δ a b z):False:=by
  have n:upperTuple z i0/lowerTuple z i0≠0:=div_ne_zero (R (.inr i0)) (R (.inl i0))
  exact (not_lt_of_ge (actual_forward_ratio_positive_real n A B (F i0 i0)).le)
    (actual_reverse_ratio_negative_real n A B (G i0 i0))

theorem actual_pair_predicate_weyl {z w:CoeffPoint N}(W:WeylEquivalent z w)(P:ℂ→Prop):
    (∀i j,P (upperTuple z j/lowerTuple z i))↔∀i j,P (upperTuple w j/lowerTuple w i):=by
  obtain ⟨σ,π,L,U⟩:=W
  constructor
  · intro H i j
    have E:=H (σ.symm i) (π.symm j)
    simpa only [L,U,Function.comp_apply,Equiv.apply_symm_apply] using E
  · intro H i j
    simpa only [L,U,Function.comp_apply] using H (σ i) (π j)

set_option maxHeartbeats 700000 in
def actualForwardOrbitArc (δ a b:ℝ)(o:Quotient (activeWeylSetoid N k τ Y)):Prop:=by
  refine Quotient.lift (s:=activeWeylSetoid N k τ Y)
    (fun z:ActiveOriginalPoint N k τ Y=>actualForwardPointArc δ a b z.val) ?_ o
  intro z w E
  have W:WeylEquivalent z.val w.val:=(activeWeylSetoid_is_original_permutation z w).mp E
  exact propext (actual_pair_predicate_weyl W (actualForwardRatioArc δ a b))

set_option maxHeartbeats 700000 in
def actualReverseOrbitArc (δ a b:ℝ)(o:Quotient (activeWeylSetoid N k τ Y)):Prop:=by
  refine Quotient.lift (s:=activeWeylSetoid N k τ Y)
    (fun z:ActiveOriginalPoint N k τ Y=>actualReversePointArc δ a b z.val) ?_ o
  intro z w E
  have W:WeylEquivalent z.val w.val:=(activeWeylSetoid_is_original_permutation z w).mp E
  exact propext (actual_pair_predicate_weyl W (actualReverseRatioArc δ a b))

def actualNaturalArcSector (δ a b:ℝ)(o:Quotient (activeWeylSetoid N k τ Y)):Fin 3:=
  if actualForwardOrbitArc δ a b o then 0 else if actualReverseOrbitArc δ a b o then 1 else 2

theorem actual_arc_orbits_disjoint {δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    (i0:Fin N)(o:Quotient (activeWeylSetoid N k τ Y)):
    ¬(actualForwardOrbitArc δ a b o∧actualReverseOrbitArc δ a b o):=by
  refine Quotient.inductionOn o ?_
  intro z H
  have R:∀i,z.val i≠0:=by
    rintro (i|j)
    · exact z.property.1.2.2.1.1 i
    · exact z.property.1.2.2.1.2.1 j
  exact actual_arc_points_disjoint A B i0 R H.1 H.2

theorem actual_rotated_ratio_reverse (δ:ℝ)(r:ℂ):
    actualRotatedRatio (-δ) (-conj r)= -conj (actualRotatedRatio δ r):=by
  unfold actualRotatedRatio
  simp only [map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_conj,Complex.ofReal_neg]
  ring_nf

theorem actual_forward_arg_conj {z:ℂ}{a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2):
    (-b<Complex.arg z∧Complex.arg z<a)↔(-a<Complex.arg (conj z)∧Complex.arg (conj z)<b):=by
  constructor
  · intro H
    rw [Complex.arg_conj,if_neg (by linarith [Real.pi_pos,H.2,A])]
    constructor <;>linarith [H.1,H.2]
  · intro H
    have E:=show -a<Complex.arg (conj z)∧Complex.arg (conj z)<b from H
    have J:Complex.arg z= -Complex.arg (conj z):=by
      conv_lhs=>rw [←Complex.conj_conj z,Complex.arg_conj,if_neg (by linarith [Real.pi_pos,H.2,B])]
    rw [J]
    constructor <;>linarith [E.1,E.2]

theorem actual_reverse_reflect_arcs {δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)(r:ℂ):
    (actualForwardRatioArc δ a b r↔actualReverseRatioArc (-δ) a b (-conj r))∧
      (actualReverseRatioArc δ a b r↔actualForwardRatioArc (-δ) a b (-conj r)):=by
  constructor
  · unfold actualForwardRatioArc actualReverseRatioArc
    rw [actual_rotated_ratio_reverse,neg_neg]
    exact actual_forward_arg_conj A B
  · unfold actualForwardRatioArc actualReverseRatioArc
    rw [actual_rotated_ratio_reverse]
    simp only [←map_neg]
    exact actual_forward_arg_conj B A

theorem actual_reverse_coherent_orbit_arcs(ny:∀a,Y a≠0){δ a b:ℝ}(A:a≤Real.pi/2)(B:b≤Real.pi/2)
    (o:Quotient (activeWeylSetoid N k τ Y)):
    (actualForwardOrbitArc δ a b o↔actualReverseOrbitArc (-δ) a b (reverseCoherentOrbitEquiv ny o))∧
    (actualReverseOrbitArc δ a b o↔actualForwardOrbitArc (-δ) a b (reverseCoherentOrbitEquiv ny o)):=by
  refine Quotient.inductionOn o ?_
  intro z
  change (actualForwardPointArc δ a b z.val↔actualReversePointArc (-δ) a b (reverseCoherentPoint z.val))∧
    (actualReversePointArc δ a b z.val↔actualForwardPointArc (-δ) a b (reverseCoherentPoint z.val))
  unfold actualForwardPointArc actualReversePointArc
  simp_rw [reverse_coherent_pair_ratio]
  exact ⟨⟨fun F i j=>(actual_reverse_reflect_arcs A B _).1.mp (F i j),
    fun F i j=>(actual_reverse_reflect_arcs A B _).1.mpr (F i j)⟩,
    ⟨fun F i j=>(actual_reverse_reflect_arcs A B _).2.mp (F i j),
      fun F i j=>(actual_reverse_reflect_arcs A B _).2.mpr (F i j)⟩⟩

theorem actual_radial_reflect_arg (r:ℂ):Complex.arg (radialReflect r)=Complex.arg r:=by
  unfold radialReflect
  rw [Complex.arg_inv,←Complex.arg_conj,Complex.conj_conj]

theorem actual_radial_reflect_rotated (δ:ℝ)(r:ℂ):
    actualRotatedRatio δ (radialReflect r)=radialReflect (actualRotatedRatio δ r):=by
  let c:=Complex.exp (-I*(δ:ℂ))
  have C:‖c‖=1:=by unfold c;rw [Complex.norm_exp];simp [Complex.mul_re]
  change c*(conj r)⁻¹=(conj (c*r))⁻¹
  rw [map_mul,mul_inv_rev,←Complex.inv_eq_conj C,inv_inv,mul_comm]

theorem actual_radial_reflect_neg (r:ℂ):radialReflect (-r)= -radialReflect r:=by
  simp [radialReflect,map_neg,inv_neg]

theorem actual_radial_reflect_arcs (δ a b:ℝ)(r:ℂ):
    (actualForwardRatioArc δ a b (radialReflect r)↔actualForwardRatioArc δ a b r)∧
    (actualReverseRatioArc δ a b (radialReflect r)↔actualReverseRatioArc δ a b r):=by
  unfold actualForwardRatioArc actualReverseRatioArc
  rw [actual_radial_reflect_rotated,←actual_radial_reflect_neg,actual_radial_reflect_arg,actual_radial_reflect_arg]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem actual_anti_point_preserves_arcs (nell:ell≠0){z:CoeffPoint N}
    (R:configurationRegular Y (lowerTuple z) (upperTuple z))(δ a b:ℝ):
    (actualForwardPointArc δ a b (compensatedAntiPoint ell z)↔actualForwardPointArc δ a b z)∧
      (actualReversePointArc δ a b (compensatedAntiPoint ell z)↔actualReversePointArc δ a b z):=by
  unfold actualForwardPointArc actualReversePointArc
  constructor
  · constructor
    · intro F i j
      have E:=F j i
      rw [compensated_anti_ratio nell z j i (R.1 i) (R.2.1 j)] at E
      exact (actual_radial_reflect_arcs δ a b _).1.mp E
    · intro F i j
      rw [compensated_anti_ratio nell z i j (R.1 j) (R.2.1 i)]
      exact (actual_radial_reflect_arcs δ a b _).1.mpr (F j i)
  · constructor
    · intro F i j
      have E:=F j i
      rw [compensated_anti_ratio nell z j i (R.1 i) (R.2.1 j)] at E
      exact (actual_radial_reflect_arcs δ a b _).2.mp E
    · intro F i j
      rw [compensated_anti_ratio nell z i j (R.1 j) (R.2.1 i)]
      exact (actual_radial_reflect_arcs δ a b _).2.mpr (F j i)

theorem actual_anti_orbit_preserves_sector(T:‖τ‖=1)(nell:ell≠0)(L:ell^k=conj τ)
    (U:∀a,‖Y a‖=1)(B:balanced Y)(δ a b:ℝ)(o:Quotient (activeWeylSetoid N k τ Y)):
    actualNaturalArcSector δ a b (compensatedAntiOrbit T nell L U B o)=actualNaturalArcSector δ a b o:=by
  refine Quotient.inductionOn o ?_
  intro z
  obtain ⟨F,G⟩:=actual_anti_point_preserves_arcs nell z.property.1.2.2.1 δ a b
  unfold actualNaturalArcSector
  change (if actualForwardPointArc δ a b (compensatedAntiPoint ell z.val) then (0:Fin 3)
      else if actualReversePointArc δ a b (compensatedAntiPoint ell z.val) then 1 else 2)=
    (if actualForwardPointArc δ a b z.val then 0 else if actualReversePointArc δ a b z.val then 1 else 2)
  rw [show actualForwardPointArc δ a b (compensatedAntiPoint ell z.val)=actualForwardPointArc δ a b z.val from propext F,
    show actualReversePointArc δ a b (compensatedAntiPoint ell z.val)=actualReversePointArc δ a b z.val from propext G]

#print axioms actual_reverse_coherent_orbit_arcs
#print axioms actual_anti_orbit_preserves_sector
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
