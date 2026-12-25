import AdS4CFT3.TwistedABJMActualUniversalOddGenusMoments
import AdS4CFT3.TwistedABJMActualAntiFixedSectorPressureCriterion

/-! # Physically necessary negative-real competing eigenvalues.

A genuinely positive selected or mixed handle cannot be hidden
by a large number of small complex weights. If the full signed
index on the same physical spectrum has strictly smaller pressure,
the actual spectrum must have a negative-real weight at the
same extensive scale. This uses the verified active Weyl support
entropy, not a positivity, nonzero-index, or coherence ansatz.
-/
noncomputable section
open scoped Classical Topology
namespace AdS4CFT3.Twisted.CyclicSector.GeneralEscape
open Complex Finset Filter
variable {N k:ℕ} {τ:ℂ} {Y H:Flavors}

def actualUniversalG3Index (N k:ℕ)(τ:ℂ)(ny:∀a,Y a≠0)(B:balanced Y)(H:Flavors):ℂ:=
  originalActiveAllGenusIndex 3 universalThreePhysicalFlux universal_three_physical_flux_balanced N k τ ny B H

theorem actual_negative_orbit_of_signed_loss
    (ny:∀a,Y a≠0)(B:balanced Y)
    (o:Quotient (activeWeylSetoid N k τ Y)) (r:ℝ)(r0:0≤r)
    (S:‖actualUniversalG3Index N k τ ny B H‖+
      (actualActiveOrbitCard N k τ Y:ℝ)*r<(actualUniversalHandleEigenvalue ny B H o).re):
    ∃q:Quotient (activeWeylSetoid N k τ Y),r< -(actualUniversalHandleEigenvalue ny B H q).re:=by
  let Q:=Quotient (activeWeylSetoid N k τ Y)
  letI:Fintype Q:=@Fintype.ofFinite _ (finite_original_active_Weyl_spectrum N k τ ny B)
  let w(q:Q):ℂ:=actualUniversalHandleEigenvalue ny B H q
  by_contra! C
  have E:∀q:Q,(if q=o then (w o).re else 0)-r≤(w q).re:=by
    intro q
    by_cases J:q=o
    · subst q;simp;exact r0
    · rw [if_neg J,zero_sub]
      have T:=C q
      change -(w q).re≤r at T
      linarith
  have L:∑q:Q,((if q=o then (w o).re else 0)-r)≤∑q:Q,(w q).re:=sum_le_sum fun q _=>E q
  rw [sum_sub_distrib,Finset.sum_ite_eq',if_pos (mem_univ o),sum_const,card_univ,nsmul_eq_mul] at L
  have C':(Fintype.card Q:ℝ)=(actualActiveOrbitCard N k τ Y:ℝ):=by
    unfold actualActiveOrbitCard
    rw [Nat.card_eq_fintype_card]
  rw [C'] at L
  have I:(actualUniversalG3Index N k τ ny B H).re=∑q:Q,(w q).re:=by
    unfold actualUniversalG3Index originalActiveAllGenusIndex
    rw [Complex.re_sum]
    rfl
  have Z:(actualUniversalG3Index N k τ ny B H).re≤‖actualUniversalG3Index N k τ ny B H‖:=
    (Complex.abs_re_le_norm _).trans' (le_abs_self _)
  rw [←I] at L
  change ‖actualUniversalG3Index N k τ ny B H‖+
    (actualActiveOrbitCard N k τ Y:ℝ)*r<(w o).re at S
  linarith

/-- On the genuine rank-3m spectrum, a positive-real actual competitor
    beating exponent B0, and a full signed sum bounded by exponent A0,
    force actual negative-real weights exceeding every intermediate
    exponent. The signed sum can vanish: its direct norm is bounded,
    with no misuse of totalized log at zero. -/
theorem actual_negative_orbit_cyclic_pressure
    (k:ℕ)(τ:ℂ)(Y H:Flavors)(ny:∀a,Y a≠0)(B:balanced Y)
    (A0 B0 γ:ℝ)(G1:A0<B0)(G2:γ<B0)
    (Large:∀ᶠm:ℕ in atTop,∃o:Quotient (activeWeylSetoid (m*3) k τ Y),
      Real.exp (B0*physicalExtensiveScale (m*3))<(actualUniversalHandleEigenvalue ny B H o).re)
    (Small:∀ᶠm:ℕ in atTop,‖actualUniversalG3Index (m*3) k τ ny B H‖≤
      Real.exp (A0*physicalExtensiveScale (m*3))):
    ∀ᶠm:ℕ in atTop,∃q:Quotient (activeWeylSetoid (m*3) k τ Y),
      Real.exp (γ*physicalExtensiveScale (m*3))< -(actualUniversalHandleEigenvalue ny B H q).re:=by
  have M:Tendsto (fun m:ℕ=>m*3) atTop atTop:=tendsto_atTop_atTop.mpr (fun n=>⟨n,fun m hm=>by omega⟩)
  have T1:Tendsto (fun n:ℕ=>physicalExtensiveScale n) atTop atTop:=
    tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have T2:Tendsto (fun m:ℕ=>Real.exp (-(B0-A0)*physicalExtensiveScale (m*3))) atTop (𝓝 0):=
    (Real.tendsto_exp_atBot.comp (T1.const_mul_atTop_of_neg (show -(B0-A0)<0 by linarith))).comp M
  have T3:Tendsto (fun m:ℕ=>(actualActiveOrbitCard (m*3) k τ Y:ℝ)*
      Real.exp (-(B0-γ)*physicalExtensiveScale (m*3))) atTop (𝓝 0):=
    (active_orbit_card_exponential_gap_product_tends_zero k (fun _=>τ) (fun _=>Y) (fun _=>ny)
      (fun _=>B) (sub_pos.mpr G2)).comp M
  have E:= (T2.add T3).eventually (gt_mem_nhds (show (0:ℝ)+0<1 by norm_num))
  filter_upwards [Large,Small,E] with m L S C
  obtain ⟨o,L⟩:=L
  let s:=physicalExtensiveScale (m*3)
  let c:ℝ:=actualActiveOrbitCard (m*3) k τ Y
  change Real.exp (-(B0-A0)*s)+c*Real.exp (-(B0-γ)*s)<1 at C
  have K:=mul_lt_mul_of_pos_right C (Real.exp_pos (B0*s))
  rw [add_mul,mul_assoc,←Real.exp_add,←Real.exp_add,one_mul,
    show -(B0-A0)*s+B0*s=A0*s by ring,show -(B0-γ)*s+B0*s=γ*s by ring] at K
  apply actual_negative_orbit_of_signed_loss ny B o (Real.exp (γ*s)) (Real.exp_pos _).le
  change ‖actualUniversalG3Index (m*3) k τ ny B H‖+c*Real.exp (γ*s)<
    (actualUniversalHandleEigenvalue ny B H o).re
  exact (add_le_add S le_rfl).trans_lt (K.trans L)

#print axioms actual_negative_orbit_of_signed_loss
#print axioms actual_negative_orbit_cyclic_pressure
end AdS4CFT3.Twisted.CyclicSector.GeneralEscape
