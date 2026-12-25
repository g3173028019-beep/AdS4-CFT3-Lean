import AdS4CFT3.TwistedFlavorFullCenterAction
/-! # Exact all-vacuum center selection rule for physical Wilson traces
The central rotation is a permutation of the complete nonzero regular
Weyl support. A Wilson observable of nontrivial center character hence
has vanishing *signed Bethe sum*, exactly at finite rank; the argument
does not assume free center action, positivity, or unique dominance.
In particular Tr U^d is an actual trace of the lower or upper gauge
holonomy raised to a signed integer power, not a formal sector label. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
open Complex Finset Abelian Physical

def withInsertion {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)(F:Point N→ℂ)(h:ℤ):ℂ:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  exact ∑q:Orbit N k τ Y,F (rep q)*(weight q)^h

/-- h=1 is the original genus-three handle. Other h here are explicitly
powers of that same physical handle, without silently changing fluxes. -/
theorem full_center_character {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)
    (F:Point N→ℂ)(d h:ℤ)(weyl:∀z g,F (act g z)=F z)
    (charge:∀(z:Point N)(a:rootsOfUnity k ℂ),F (dilate (a.val:ℂ) z)=(a.val:ℂ)^d*F z)
    (a:rootsOfUnity k ℂ):
    withInsertion (τ:=τ) hk yn F h=(a.val:ℂ)^d*withInsertion (τ:=τ) hk yn F h:=by
  letI:Fintype (Orbit N k τ Y):=@Fintype.ofFinite _ (finite_support hk yn)
  let summand:=fun q:Orbit N k τ Y=>F (rep q)*(weight q)^h
  change (∑q,summand q)=(a.val:ℂ)^d*(∑q,summand q)
  calc
    _=∑q:Orbit N k τ Y,summand (centerAt a q):=(Equiv.sum_comp (centerPerm a) summand).symm
    _=_:=by
      rw [mul_sum]
      apply sum_congr rfl;intro q _
      change F (rep (centerAt a q))*weight (centerAt a q)^h=(a.val:ℂ)^d*(F (rep q)*weight q^h)
      obtain ⟨g,e⟩:=center_rep a q
      rw [center_weight,←e,weyl,charge];ring

def primitiveCenter (k:ℕ)(hk:0<k):rootsOfUnity k ℂ:=
  let t:=Complex.exp (2*(Real.pi:ℂ)*I/k)
  let tn:t≠0:=Complex.exp_ne_zero _
  ⟨Units.mk0 t tn,by apply Units.ext;exact (Complex.isPrimitiveRoot_exp k hk.ne').pow_eq_one⟩

theorem nontrivial_character_vanishes {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)
    (F:Point N→ℂ)(d h:ℤ)(weyl:∀z g,F (act g z)=F z)
    (charge:∀(z:Point N)(a:rootsOfUnity k ℂ),F (dilate (a.val:ℂ) z)=(a.val:ℂ)^d*F z)
    (nontrivial:¬(k:ℤ)∣d):
    withInsertion (τ:=τ) hk yn F h=0:=by
  let a:=primitiveCenter k hk
  have notone:(a.val:ℂ)^d≠1:=by
    exact fun eq=>nontrivial (((Complex.isPrimitiveRoot_exp k hk.ne').zpow_eq_one_iff_dvd d).mp eq)
  have law:=full_center_character (τ:=τ) hk yn F d h weyl charge a
  have z:((a.val:ℂ)^d-1)*withInsertion (τ:=τ) hk yn F h=0:=by linear_combination -law
  exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr notone)

def lowerWilson {N:ℕ}(d:ℤ)(z:Point N):ℂ:=∑i:Fin N,z (low i)^d
def upperWilson {N:ℕ}(d:ℤ)(z:Point N):ℂ:=∑j:Fin N,z (high j)^d
theorem lower_weyl {N:ℕ}(d:ℤ)(z:Point N)(g:Weyl N):lowerWilson d (act g z)=lowerWilson d z:=
  Equiv.sum_comp g.1 (fun i=>z (low i)^d)
theorem upper_weyl {N:ℕ}(d:ℤ)(z:Point N)(g:Weyl N):upperWilson d (act g z)=upperWilson d z:=
  Equiv.sum_comp g.2 (fun i=>z (high i)^d)
theorem lower_center {N:ℕ}(d:ℤ)(z:Point N)(a:ℂ):lowerWilson d (dilate a z)=a^d*lowerWilson d z:=by
  simp only [lowerWilson,dilate,mul_zpow,Finset.mul_sum]
theorem upper_center {N:ℕ}(d:ℤ)(z:Point N)(a:ℂ):upperWilson d (dilate a z)=a^d*upperWilson d z:=by
  simp only [upperWilson,dilate,mul_zpow,Finset.mul_sum]

/-- Both nodes, signed winding number, all original isolated nonzero
Bethe summands, and any nonzero four fugacities. The topological
fugacity is arbitrary (a vanishing one may give empty support). -/
theorem genuine_wilson_selection {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)(d:ℤ)(h:ℤ)(nd:¬(k:ℤ)∣d):
    withInsertion (N:=N) (τ:=τ) hk yn (lowerWilson d) h=0 ∧
    withInsertion (N:=N) (τ:=τ) hk yn (upperWilson d) h=0:=
  ⟨nontrivial_character_vanishes hk yn _ d h (lower_weyl d) (fun z a=>lower_center d z a.val) nd,
   nontrivial_character_vanishes hk yn _ d h (upper_weyl d) (fun z a=>upper_center d z a.val) nd⟩

theorem mixed_two_node_selection {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)
    (p q h:ℤ)(nd:¬(k:ℤ)∣(p+q)):
    withInsertion (N:=N) (τ:=τ) hk yn (fun z=>lowerWilson p z*upperWilson q z) h=0:=by
  apply nontrivial_character_vanishes hk yn _ (p+q) h _ _ nd
  · intro z g;rw [lower_weyl,upper_weyl]
  · intro z a;rw [lower_center,upper_center,zpow_add₀ (Units.ne_zero a.val)];ring

/-- The determinant Wilson has center degree N. The possible gcd
obstruction from nonfree stabilizers never invalidates the full signed
selection rule. -/
theorem genuine_determinant_selection {N k:ℕ}(hk:0<k){τ:ℂ}{Y:Four}(yn:∀j,Y j≠0)
    (d h:ℤ)(nd:¬(k:ℤ)∣((N:ℤ)*d)):
    withInsertion (N:=N) (τ:=τ) hk yn (fun z=>lowerDet z^d) h=0:=by
  apply nontrivial_character_vanishes hk yn _ ((N:ℤ)*d) h _ _ nd
  · intro z g;rw [det_weyl]
  · intro z a;rw [det_dilate,mul_zpow,zpow_mul,zpow_natCast]

#print axioms genuine_wilson_selection
#print axioms mixed_two_node_selection
#print axioms genuine_determinant_selection
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua
