import AdS4CFT3.TwistedABJMCyclicGaugeRelabelling
import AdS4CFT3.TwistedABJMCyclicEqualRankReduction
/-! # Actual finite sum of center-fixed two-node genus-three contributions
Each regular pair of unordered rank-m quotient spectra lifts to a
rank-md pair. The high-rank handle is computed on *independently* sorted
high-rank eigenvalues, not initially as a low-rank weight. Reindexing
both gauge nodes onto their full sheet fibers and applying the Fourier
factorization gives the signed fixed-sector sum. Singular transverse
blocks contribute exactly zero; these are not struck from the index
by a claim that lower- and upper-rank nondegeneracy coincide. -/
noncomputable section
open scoped Classical Matrix
namespace AdS4CFT3.Twisted.CyclicSector
open Finset Complex Matrix
variable {d:ℕ}[NeZero d]{ω:ℂ}

def physicalUnorderedHandle (k:ℕ)(τ:ℂ)(Y:Flavors){N:ℕ}(U V:Finset ℂ)(n:U.card=N)(s:V.card=N):ℂ:=
  handleElement k τ Y (sortedSpectrum U n) (sortedSpectrum V s)

def sheetFiberLabels (h:IsPrimitiveRoot ω d)(hd:0<d){m:ℕ}(U:Finset ℂ)(n:U.card=m)(nz:noZero U):
    (Fin m×Fin d)≃allLifts ω d hd U:=
  (((U.equivFinOfCardEq n).symm).prodCongr (Equiv.refl (Fin d))).trans
    (Equiv.ofBijective _ (labels_bijective h hd nz))

theorem sheetFiber_original_coordinate (h:IsPrimitiveRoot ω d)(hd:0<d){m:ℕ}(U:Finset ℂ)(n:U.card=m)(nz:noZero U)(p:Fin m×Fin d):
    ((sheetFiberLabels h hd U n nz p):ℂ)=spread ω (rootSection d hd U n) p:=rfl

def sortedSheetLabels (h:IsPrimitiveRoot ω d)(hd:0<d){m:ℕ}(U:Finset ℂ)(n:U.card=m)(nz:noZero U)
    (nhi:(allLifts ω d hd U).card=m*d):Fin (m*d)≃Fin m×Fin d:=
  ((allLifts ω d hd U).equivFinOfCardEq nhi).symm.trans (sheetFiberLabels h hd U n nz).symm

theorem sorted_high_is_sheeted (h:IsPrimitiveRoot ω d)(hd:0<d){m:ℕ}(U:Finset ℂ)(n:U.card=m)(nz:noZero U)
    (nhi:(allLifts ω d hd U).card=m*d):
    sortedSpectrum (allLifts ω d hd U) nhi=
      (spread ω (rootSection d hd U n))∘(sortedSheetLabels h hd U n nz nhi):=by
  funext i
  exact (congrArg Subtype.val ((sheetFiberLabels h hd U n nz).apply_symm_apply
    (((allLifts ω d hd U).equivFinOfCardEq nhi).symm i))).symm

private def weightByDecider (ω:ℂ)(d m κ:ℕ)[NeZero d](τ:ℂ)(Y:Flavors)(u v:Fin m→ℂ)
    (dq:DecidableEq (Fin m)):ℂ:=
  letI : DecidableEq (Fin m):=dq
  (-1:ℂ)^((m*d)^2)*
  ((d:ℂ)^(2*m)*(originalJacobian κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v)).det*
     transverseProduct (d:=d) ω κ Y u v)^2*
  (chiralNumerator (powered d Y) (quotientPoint d u) (quotientPoint d v))^d/
  ((d:ℂ)^(2*(m*d))*(fullDenominator (quotientPoint d u) (quotientPoint d v))^d)^2

def lowerFourierWeight (ω:ℂ)(d m κ:ℕ)[NeZero d](τ:ℂ)(Y:Flavors)(u v:Fin m→ℂ):ℂ:=
  (-1:ℂ)^((m*d)^2)*
  ((d:ℂ)^(2*m)*(originalJacobian κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v)).det*
     transverseProduct (d:=d) ω κ Y u v)^2*
  (chiralNumerator (powered d Y) (quotientPoint d u) (quotientPoint d v))^d/
  ((d:ℂ)^(2*(m*d))*(fullDenominator (quotientPoint d u) (quotientPoint d v))^d)^2

private def opaqueChoice (X:Type):DecidableEq X:=fun a b=>Classical.propDecidable (a=b)

private theorem relabel_with_any_decider {J K:Type}[Fintype J][Fintype K]
    [dj:DecidableEq J][dk:DecidableEq K]{k:ℕ}{τ:ℂ}{Y:Flavors}{u v:K→ℂ}
    (S:solutions k τ Y u v)(e f:J≃K):
    handleElement k τ Y (u∘e) (v∘f)=handleElement k τ Y u v:=by
  let F (a:DecidableEq J)(b:DecidableEq K):Prop:=
    @handleElement J _ a k τ Y (u∘e) (v∘f)=@handleElement K _ b k τ Y u v
  have source:F (opaqueChoice J) (opaqueChoice K):=both_gauge_orderings_same_handle S e f
  exact (congrArg₂ F (Subsingleton.elim (opaqueChoice J) dj) (Subsingleton.elim (opaqueChoice K) dk)).mp source

theorem indexed_handle_as_lower (h:IsPrimitiveRoot ω d)(hd:0<d){m κ:ℕ}{τ:ℂ}{Y:Flavors}
    (u v:Fin m→ℂ)(yn:∀a,Y a≠0)(nu:∀i,u i≠0)(nv:∀i,v i≠0)
    (reg:∀i j,regular (powered d Y) ((v j/u i)^d))
    (sol:solutions κ τ (powered d Y) (quotientPoint d u) (quotientPoint d v)):
    handleElement (d*κ) τ Y (spread ω u:Fin m×Fin d→ℂ) (spread ω v)=lowerFourierWeight ω d m κ τ Y u v:=by
  let F(D:DecidableEq (Fin m)):Prop:=
    @handleElement (Fin m×Fin d) _ (@instDecidableEqProd (Fin m) (Fin d) D (instDecidableEqFin d))
      (d*κ) τ Y (spread ω u) (spread ω v)=weightByDecider ω d m κ τ Y u v D
  have old:F (opaqueChoice (Fin m)):=by
    have E:=complete_raw_handle h hd κ τ Y u v yn nu nv reg sol
    simp only [Fintype.card_fin] at E
    exact E
  exact (congrArg F (Subsingleton.elim (opaqueChoice (Fin m)) (instDecidableEqFin m))).mp old

theorem sorted_handle_has_value (h:IsPrimitiveRoot ω d)(hd:0<d){m κ:ℕ}{τ:ℂ}{Y:Flavors}
    (U V:Finset ℂ)(u:U.card=m)(v:V.card=m)(nu:noZero U)(nv:noZero V)
    (L:(allLifts ω d hd U).card=m*d)(R:(allLifts ω d hd V).card=m*d)
    (high:solutions (d*κ) τ Y (spread ω (rootSection d hd U u):Fin m×Fin d→ℂ) (spread ω (rootSection d hd V v))):
    physicalUnorderedHandle (d*κ) τ Y (allLifts ω d hd U) (allLifts ω d hd V) L R=
      handleElement (d*κ) τ Y (spread ω (rootSection d hd U u):Fin m×Fin d→ℂ) (spread ω (rootSection d hd V v)):=by
  let E:=sortedSheetLabels h hd U u nu L
  let F:=sortedSheetLabels h hd V v nv R
  let x:Fin m×Fin d→ℂ:=spread ω (rootSection d hd U u)
  let y:Fin m×Fin d→ℂ:=spread ω (rootSection d hd V v)
  have ueq:sortedSpectrum (allLifts ω d hd U) L=x∘E:=sorted_high_is_sheeted h hd U u nu L
  have veq:sortedSpectrum (allLifts ω d hd V) R=y∘F:=sorted_high_is_sheeted h hd V v nv R
  have changeLabels:=congrArg₂ (handleElement (d*κ) τ Y) ueq veq
  exact changeLabels.trans (relabel_with_any_decider high E F)

theorem labelled_regular_weight (h:IsPrimitiveRoot ω d)(hd:0<d){m κ:ℕ}{τ:ℂ}{Y:Flavors}
    (yn:∀a,Y a≠0)(U V:Finset ℂ)(u:U.card=m)(v:V.card=m)(nu:noZero U)(nv:noZero V)
    (L:(allLifts ω d hd U).card=m*d)(R:(allLifts ω d hd V).card=m*d)
    (rows:setRows κ τ (powered d Y) U V)(reg:setRegular (powered d Y) U V):
    physicalUnorderedHandle (d*κ) τ Y (allLifts ω d hd U) (allLifts ω d hd V) L R=
    lowerFourierWeight ω d m κ τ Y (rootSection d hd U u) (rootSection d hd V v):=by
  let x:=rootSection d hd U u
  let y:=rootSection d hd V v
  have low:solutions κ τ (powered d Y) (quotientPoint d x) (quotientPoint d y):=by
    dsimp only [x,y];rw [sorted_powers,sorted_powers];exact sorted_solution u v rows
  exact (sorted_handle_has_value h hd U V u v nu nv L R ((quotient_bethe_iff h hd κ τ Y x y).mpr low)).trans
    (indexed_handle_as_lower h hd x y yn (root_section_nonzero d hd U u nu) (root_section_nonzero d hd V v nv)
      (simple_regular_sections d hd Y U V u v reg) low)

theorem sorted_lift_weight (h:IsPrimitiveRoot ω d)(hd:0<d){m κ:ℕ}{τ:ℂ}{Y:Flavors}
    (yn:∀a,Y a≠0)(P:EqualReduced m κ τ (powered d Y))
    (L:(allLifts ω d hd P.val.val.1).card=m*d)(R:(allLifts ω d hd P.val.val.2).card=m*d):
    physicalUnorderedHandle (d*κ) τ Y (allLifts ω d hd P.val.val.1) (allLifts ω d hd P.val.val.2) L R=
    lowerFourierWeight ω d m κ τ Y (rootSection d hd P.val.val.1 P.property.1)
      (rootSection d hd P.val.val.2 P.property.2):=by
  exact labelled_regular_weight h hd yn _ _ P.property.1 P.property.2
    P.val.property.1.1 P.val.property.1.2 L R P.val.property.2.1 P.val.property.2.2

def genuineFixedWeight {N k:ℕ}{τ:ℂ}{Y:Flavors}(P:EqualFixed N ω k τ Y):ℂ:=
  physicalUnorderedHandle k τ Y P.val.val.1 P.val.val.2 P.property.1 P.property.2

theorem corrected_weight_on_inverse (h:IsPrimitiveRoot ω d)(hd:0<d){m κ:ℕ}{τ:ℂ}{Y:Flavors}
    (yn:∀a,Y a≠0)(P:EqualReduced m κ τ (powered d Y)):
    genuineFixedWeight ((equal_rank_vacuum_equivalence h hd m κ τ Y).symm P)=
    lowerFourierWeight ω d m κ τ Y (rootSection d hd P.val.val.1 P.property.1)
      (rootSection d hd P.val.val.2 P.property.2):=by
  rcases P with ⟨⟨⟨U,V⟩,hv⟩,hs⟩
  let P:EqualReduced m κ τ (powered d Y):=⟨⟨(U,V),hv⟩,hs⟩
  let Q:EqualFixed (m*d) ω (d*κ) τ Y:=(equal_rank_vacuum_equivalence h hd m κ τ Y).symm P
  exact sorted_lift_weight h hd yn P Q.property.1 Q.property.2

/-- No genericity assertion that the entire regular algebraic zero set
is finite is needed: apply to the physically active finite set, or any
finite exhaustion. Each summand retains its complex phase. -/
theorem exact_corrected_finite_sector (h:IsPrimitiveRoot ω d)(hd:0<d){m κ:ℕ}{τ:ℂ}{Y:Flavors}
    (yn:∀a,Y a≠0)(A:Finset (EqualFixed (m*d) ω (d*κ) τ Y)):
    (∑P∈A,genuineFixedWeight P)=
    ∑P∈A.map (equal_rank_vacuum_equivalence h hd m κ τ Y).toEmbedding,
      lowerFourierWeight ω d m κ τ Y (rootSection d hd P.val.val.1 P.property.1)
        (rootSection d hd P.val.val.2 P.property.2):=by
  rw [sum_map];apply sum_congr rfl;intro P _
  have e:=corrected_weight_on_inverse h hd yn ((equal_rank_vacuum_equivalence h hd m κ τ Y) P)
  simpa only [Equiv.symm_apply_apply,Equiv.toEmbedding_apply] using e

#print axioms sorted_lift_weight
#print axioms exact_corrected_finite_sector
end AdS4CFT3.Twisted.CyclicSector

