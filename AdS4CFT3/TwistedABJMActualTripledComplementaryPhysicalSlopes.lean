import AdS4CFT3.TwistedABJMActualTripledComplementaryStripPhase
import AdS4CFT3.TwistedABJMActualTripledComplementarySlopeSign
import AdS4CFT3.TwistedABJMActualTripledComplementaryMatrixSimilarity

/-! # Physical regularity and strictly dissipative two-pair slopes on actual lift coordinates
The original physical base natural strip already proves real microscopic
matter regularity; the exact cubed lift coordinate and paired chiral
fugacities transport it to each actual transverse edge. The strict
individual signed slopes follow without any extra hypothesis. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset
open AdS4CFT3.Twisted.CyclicSector.TripledAntipodal.Complementary
variable {N:ℕ}

theorem actual_complementary_quotient_u_ne_zero(w:CoeffPoint N)(u:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint w))(i:Fin N):u i≠0:=by
  intro E
  have P:u i^3=Complex.exp (w (.inl i)):=congrFun X i
  rw [E,zero_pow (by decide)] at P
  exact Complex.exp_ne_zero _ P.symm

theorem actual_complementary_quotient_v_ne_zero(w:CoeffPoint N)(v:Fin N→ℂ)
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint w))(j:Fin N):v j≠0:=by
  intro E
  have P:v j^3=Complex.exp (w (.inr j)):=congrFun Y j
  rw [E,zero_pow (by decide)] at P
  exact Complex.exp_ne_zero _ P.symm

theorem actual_complementary_physical_regular(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)
    (w:CoeffPoint N)(S:actualSplitCartanStrip (actualComplementaryAngles a c) w)(u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint w))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint w)):
    ∀i j,regular (powered 3 (splitFugacity (actualComplementaryB a c))) ((v j/u i)^3):=by
  have P:=actual_complementary_base_physical a c A A' C C'
  have R:=actual_split_strip_original_regular _ P.1 P.2 w S
  intro i j
  rw [div_pow,actual_complementary_tripled_powered_fugacity,show v j^3=upperTuple (actualExpCartanLogPoint w) j from congrFun Y j,
    show u i^3=lowerTuple (actualExpCartanLogPoint w) i from congrFun X i]
  exact R.2.2 i j

theorem actual_complementary_physical_slopes(a c:ℝ)(A:0<a)(A':a<Real.pi)(C:0<c)(C':c<Real.pi)
    (w:CoeffPoint N)(S:actualSplitCartanStrip (actualComplementaryAngles a c) w)(u v:Fin N→ℂ)
    (X:quotientPoint 3 u=lowerTuple (actualExpCartanLogPoint w))
    (Y:quotientPoint 3 v=upperTuple (actualExpCartanLogPoint w)):
    ∀i j t,0< -(actualPairSlopes (actualComplementaryB a c) u v t i j).im:=by
  intro i j t
  exact actual_complementary_pair_slope_strict (actualComplementaryB a c) (actual_complementary_B_ne_zero a c)
    (v j/u i) (actual_complementary_physical_regular a c A A' C C' w S u v X Y i j) t
    (actual_complementary_quotient_upper_half_plane a c w S u v X Y i j t)

end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
#print axioms AdS4CFT3.Twisted.CyclicSector.GeneralEscape.actual_complementary_physical_slopes
