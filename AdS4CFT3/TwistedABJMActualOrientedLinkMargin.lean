import AdS4CFT3.TwistedABJMActualStaircaseInverse
import AdS4CFT3.TwistedABJMCyclicActualTransverseEdges
/-! # Four physical chiral orientations imply the local inverse margin

For a normalized letter a, Im(a/(1-a))= Im(a)/|1-a|².
The two denominator chirals must lie below and the two numerator
chirals above the real axis for the individual dissipative
contributions to have the same sign. This is an actual fugacity
and holonomy condition, not a property of an arbitrary torus
point. Local links only need one strict oriented imaginary
margin s, and a radius upper bound R: their dissipative strength
is at least s/(1+R)^2. On distant links merely the sign is used.
The sign chamber and compact local links are explicitly separated.
-/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
variable {N m:ℕ}

theorem chiral_slope_imaginary_ratio (a:ℂ):
    (chiralSlope a).im=a.im/Complex.normSq (1-a):=by
  rw [chiralSlope,Complex.div_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,←sub_div]
  congr 1
  ring

def actualOrientedChiralSigns(Y:Flavors)(r:ℂ):Prop:=
  (normalizedLetter Y r 0).im≤0∧(normalizedLetter Y r 1).im≤0∧
  0≤(normalizedLetter Y r 2).im∧0≤(normalizedLetter Y r 3).im

theorem actual_oriented_slope_dissipation(Y:Flavors)(r:ℂ)
    (R:regular Y r)(ny:∀a,Y a≠0):
    -(tangentEdge Y r).im=
      -(normalizedLetter Y r 0).im/Complex.normSq (1-normalizedLetter Y r 0)+
      -(normalizedLetter Y r 1).im/Complex.normSq (1-normalizedLetter Y r 1)+
      (normalizedLetter Y r 2).im/Complex.normSq (1-normalizedLetter Y r 2)+
      (normalizedLetter Y r 3).im/Complex.normSq (1-normalizedLetter Y r 3):=by
  rw [actual_slope_orientations Y r R ny]
  simp only [fourSlope,orientationDifference,Complex.add_im,Complex.sub_im,chiral_slope_imaginary_ratio,neg_div]
  ring

theorem actual_oriented_slope_nonneg(Y:Flavors)(r:ℂ)
    (R:regular Y r)(ny:∀a,Y a≠0)(H:actualOrientedChiralSigns Y r):
    0≤ -(tangentEdge Y r).im:=by
  rw [actual_oriented_slope_dissipation Y r R ny]
  exact add_nonneg (add_nonneg (add_nonneg
    (div_nonneg (neg_nonneg.mpr H.1) (Complex.normSq_nonneg _))
    (div_nonneg (neg_nonneg.mpr H.2.1) (Complex.normSq_nonneg _)))
    (div_nonneg H.2.2.1 (Complex.normSq_nonneg _)))
    (div_nonneg H.2.2.2 (Complex.normSq_nonneg _))

theorem physical_chiral_letter_clear(Y:Flavors)(r:ℂ)(R:regular Y r)(ny:∀a,Y a≠0)(a:Fin 4):
    normalizedLetter Y r a≠1:=by
  have h:regular (powered 1 Y) (r^1):=by
    rw [show powered 1 Y=Y from funext fun a=>pow_one (Y a),pow_one]
    exact R
  simpa only [pow_one] using protected_letters_safe (d:=1) Y r h ny a

theorem oriented_letter_normSq_cap(a:ℂ){R:ℝ}(h:‖a‖≤R):
    Complex.normSq (1-a)≤(1+R)^2:=by
  rw [Complex.normSq_eq_norm_sq]
  apply pow_le_pow_left₀ (norm_nonneg _) _ 2
  exact (norm_sub_le _ _).trans (by simpa using add_le_add_left h (1:ℝ))

theorem physical_normalized_letter_norm(Y:Flavors)(r:ℂ)(U:∀a,‖Y a‖=1)(a:Fin 4):
    ‖normalizedLetter Y r a‖=‖r‖:=by
  fin_cases a <;>simp [normalizedLetter,norm_div,norm_mul,U]

theorem actual_oriented_first_link_margin(Y:Flavors)(r:ℂ)
    (Reg:regular Y r)(ny:∀a,Y a≠0)(H:actualOrientedChiralSigns Y r)
    {s R:ℝ}(s0:0<s)(R0:0≤R)
    (I:s≤ -(normalizedLetter Y r 0).im)(B:‖normalizedLetter Y r 0‖≤R):
    s/(1+R)^2≤ -(tangentEdge Y r).im:=by
  have P:0<Complex.normSq (1-normalizedLetter Y r 0):=
    Complex.normSq_pos.mpr (sub_ne_zero.mpr (physical_chiral_letter_clear Y r Reg ny 0).symm)
  have C:=oriented_letter_normSq_cap _ B
  have b0:0<(1+R)^2:=by positivity
  have L:s/(1+R)^2≤ -(normalizedLetter Y r 0).im/Complex.normSq (1-normalizedLetter Y r 0):=by
    calc
      _≤s/Complex.normSq (1-normalizedLetter Y r 0):=div_le_div_of_nonneg_left s0.le P C
      _≤_:=div_le_div_of_nonneg_right I P.le
  rw [actual_oriented_slope_dissipation Y r Reg ny]
  have Q1:=div_nonneg (neg_nonneg.mpr H.2.1) (Complex.normSq_nonneg (1-normalizedLetter Y r 1))
  have Q2:=div_nonneg H.2.2.1 (Complex.normSq_nonneg (1-normalizedLetter Y r 2))
  have Q3:=div_nonneg H.2.2.2 (Complex.normSq_nonneg (1-normalizedLetter Y r 3))
  linarith

theorem actual_oriented_compact_link_margin(Y:Flavors)(r:ℂ)
    (U:∀a,‖Y a‖=1)(Reg:regular Y r)(H:actualOrientedChiralSigns Y r)
    {σ ρ R:ℝ}(σ0:0<σ)(ρ0:0<ρ)(R0:0≤R)
    (I:‖r‖*σ≤ -(normalizedLetter Y r 0).im)
    (L:ρ≤‖r‖)(B:‖r‖≤R):
    ρ*σ/(1+R)^2≤ -(tangentEdge Y r).im:=by
  have ny(a:Fin 4):Y a≠0:=by
    intro h;have e:=U a;rw [h,norm_zero] at e;norm_num at e
  exact actual_oriented_first_link_margin Y r Reg ny H (mul_pos ρ0 σ0) R0
    ((mul_le_mul_of_nonneg_right L σ0.le).trans I) ((physical_normalized_letter_norm Y r U 0).trans_le B)

/-- The actual all-pair dissipative chamber and strictly local link
clearance are directly checkable in the original microscopic coordinates. -/
def actualCompactOrientedLinks(Y:Flavors)(z:CoeffPoint (m+1))(σ ρ R:ℝ):Prop:=
  (∀i j,regular Y (z (.inr j)/z (.inl i))∧actualOrientedChiralSigns Y (z (.inr j)/z (.inl i)))∧
  (∀i:Fin (m+1),let r:=z (.inr i)/z (.inl i);
    ρ≤‖r‖∧‖r‖≤R∧‖r‖*σ≤ -(normalizedLetter Y r 0).im)∧
  (∀i:Fin m,let r:=z (.inr i.castSucc)/z (.inl i.succ);
    ρ≤‖r‖∧‖r‖≤R∧‖r‖*σ≤ -(normalizedLetter Y r 0).im)

theorem actual_compact_links_staircase(Y:Flavors)(z:CoeffPoint (m+1))
    (U:∀a,‖Y a‖=1){σ ρ R:ℝ}(σ0:0<σ)(ρ0:0<ρ)(R0:0≤R)
    (H:actualCompactOrientedLinks Y z σ ρ R):
    actualStaircaseMargin Y z (ρ*σ/(1+R)^2):=by
  have ny(a:Fin 4):Y a≠0:=by
    intro h;have e:=U a;rw [h,norm_zero] at e;norm_num at e
  refine ⟨fun i j=>actual_oriented_slope_nonneg Y _ (H.1 i j).1 ny (H.1 i j).2,?_,?_⟩
  · intro i
    exact actual_oriented_compact_link_margin Y _ U (H.1 i i).1 (H.1 i i).2 σ0 ρ0 R0
      (H.2.1 i).2.2 (H.2.1 i).1 (H.2.1 i).2.1
  · intro i
    exact actual_oriented_compact_link_margin Y _ U (H.1 i.succ i.castSucc).1 (H.1 i.succ i.castSucc).2 σ0 ρ0 R0
      (H.2.2 i).2.2 (H.2.2 i).1 (H.2.2 i).2.1

theorem actual_compact_oriented_transverse_inverse(k:ℕ)(Y:Flavors)(z:CoeffPoint (m+1))
    (U:∀a,‖Y a‖=1){σ ρ R:ℝ}(σ0:0<σ)(ρ0:0<ρ)(R0:0≤R)
    (H:actualCompactOrientedLinks Y z σ ρ R)(w:CoeffPoint (m+1))(M:actualZeroNodeMeans w):
    ‖w‖≤(32*((m+1:ℕ):ℝ)^3/(ρ*σ/(1+R)^2))*
      ‖actualCenteredLogVector (actualLogJacobianAction k Y z w)‖:=
  actual_staircase_transverse_inverse k Y z (by positivity)
    (actual_compact_links_staircase Y z U σ0 ρ0 R0 H) w M

#print axioms actual_oriented_slope_dissipation
#print axioms actual_compact_oriented_transverse_inverse
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
