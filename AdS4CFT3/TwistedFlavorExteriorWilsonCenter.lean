import AdS4CFT3.TwistedFlavorExteriorWilsonSpectrum
import AdS4CFT3.TwistedFlavorFullWilsonSelection
/-! # Center Ward identity for arbitrary products of genuine exterior Wilson lines
An antisymmetric p-box Wilson at either gauge node carries center
charge p, not merely odd/even. Thus all finite products of the actual
generating characters obey the exact full-Weyl-support selection rule,
including nonfree center orbits. No assumption about phase alignment
of the ordinary handles enters. -/
noncomputable section
open scoped Classical
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
open Complex Finset Set Abelian Physical

def boxes {N:ℕ}:Cartan (N+1)→ℕ:=Sum.elim Fin.val Fin.val

theorem exterior_dilation {N:ℕ}(c:ℂ)(x:Fin N→ℂ)(p:ℕ):
    exterior (fun i=>c*x i) p=c^p*exterior x p:=by
  unfold exterior;rw [Finset.mul_sum]
  apply sum_congr rfl;intro s hs
  have card:= (Finset.mem_powersetCard.mp hs).2
  rw [Finset.prod_mul_distrib,Finset.prod_const,card]

theorem full_exterior_charge {N:ℕ}(i:Cartan (N+1))(c:ℂ)(z:Point N):
    exteriorAt (dilate c z) i=c^(boxes i)*exteriorAt z i:=by
  cases i with
  | inl p=>exact exterior_dilation _ _ _
  | inr p=>exact exterior_dilation _ _ _

theorem centered_coordinates {N k:ℕ}{τ:ℂ}{Y:Four}(c:rootsOfUnity k ℂ)(q:Orbit N k τ Y)(i:Cartan (N+1)):
    coordinates (centerAt c q) i=(c.val:ℂ)^boxes i*coordinates q i:=by
  obtain ⟨g,e⟩:=center_rep c q
  unfold coordinates;rw [←e,actual_weyl_character,full_exterior_charge]

def wilsonWord {N:ℕ}(m:Cartan (N+1)→ℕ)(z:Point N):ℂ:=∏i:Cartan (N+1),exteriorAt z i^(m i)
def winding {N:ℕ}(m:Cartan (N+1)→ℕ):ℕ:=∑i:Cartan (N+1),boxes i*m i

theorem word_weyl {N:ℕ}(m:Cartan (N+1)→ℕ)(z:Point N)(g:Weyl N):wilsonWord m (act g z)=wilsonWord m z:=by
  simp only [wilsonWord,actual_weyl_character]
theorem word_charge {N:ℕ}(m:Cartan (N+1)→ℕ)(c:ℂ)(z:Point N):
    wilsonWord m (dilate c z)=c^(winding m)*wilsonWord m z:=by
  simp only [wilsonWord,winding,full_exterior_charge,mul_pow,←pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

theorem all_exterior_selection {N k:ℕ}{τ:ℂ}{Y:Four}(hk:0<k)(yn:∀j,Y j≠0)(m:Cartan (N+1)→ℕ)(h:ℤ)
    (ch:¬ k∣winding m):
    withInsertion (N:=N) (τ:=τ) hk yn (wilsonWord m) h=0:=by
  apply nontrivial_character_vanishes hk yn (wilsonWord m) (winding m:ℤ) h (word_weyl m)
  · intro z a;rw [word_charge,zpow_natCast]
  · exact_mod_cast ch

theorem stabilized_word_zero {N k:ℕ}{τ:ℂ}{Y:Four}(c:rootsOfUnity k ℂ)(q:Orbit N k τ Y)
    (fixed:centerAt c q=q)(m:Cartan (N+1)→ℕ)(nontrivial:(c.val:ℂ)^winding m≠1):
    wilsonWord m (rep q)=0:=by
  obtain ⟨g,e⟩:=center_rep c q
  have orig:wilsonWord m (rep (centerAt c q))=wilsonWord m (rep q):=by rw [fixed]
  rw [←e,word_weyl,word_charge] at orig
  have z:((c.val:ℂ)^winding m-1)*wilsonWord m (rep q)=0:=by linear_combination orig
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr nontrivial)

#print axioms centered_coordinates
#print axioms all_exterior_selection
#print axioms stabilized_word_zero
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.ExteriorWilson
