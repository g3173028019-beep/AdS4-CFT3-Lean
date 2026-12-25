import AdS4CFT3.TwistedFlavorDoubleCoverProjectiveReality
import AdS4CFT3.TwistedFlavorDoubleCoverChemistry
/-! # Positivity of the physical two-sheet handle on the projectively real locus
This is a phase statement, not just an upper bound on its modulus.
The two ordinary Cartan determinants are real under node conjugation,
and the exact recursion squares the real product of the reduced handle
and the odd/even determinant ratio. The result does not require the
reduced handle itself to have positive sign. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Finset Set Abelian Physical

theorem projectively_real_cover_positive {m k:ℕ}(hm:0<m)(hk:0<k){Y:Four}{z:Point m}
    (h:PhysicalPhase Y)(nz:∀u,z u≠0)(R:regularFour (squareY Y) (squarePoint z))
    (sol:∀u,fourRows k 1 (squareY Y) (squarePoint z) u=1)
    (active:fourHandle (2*k) 1 Y (liftPoint z)≠0)(proj:ProjectiveReal (squarePoint z)):
    ∃a:ℝ,0<a ∧ fourHandle (2*k) 1 Y (liftPoint z)=(a:ℂ):=by
  have big:= (original_cover_iff k 1 Y z).mpr sol
  have full:=true_domain (by omega:0<2*k) (phase_nz h) big active
  have base:fourHandle k 1 (squareY Y) (squarePoint z)≠0:=by
    intro e;apply active;rw [original_handle_recursion nz R sol,e,zero_pow (by decide:2≠0),zero_mul]
  have d:(ordinaryFour k 1 (squareY Y) (squarePoint z)).det≠0:=by
    intro e;apply base;simp [fourHandle,e]
  have br:=physical_projective_real (z:=squarePoint z) hm (square_physical_phase h) (fun u=>pow_ne_zero 2 (nz u)) R sol proj
  have cr:=physical_projective_real (by omega:0<m+m) h full.1 full.2.1 big (projective_lift full.2.2.1 proj)
  let E:ℂ:=(2:ℂ)^(2*m)*(ordinaryFour k 1 (squareY Y) (squarePoint z)).det
  let O:ℂ:=(oddJac k Y z).det
  let F:ℂ:=(ordinaryFour (2*k) 1 Y (liftPoint z)).det
  have en:E≠0:=mul_ne_zero (pow_ne_zero _ (by norm_num)) d
  have er:starRingEnd ℂ E=E:=by simp only [E,map_mul,map_pow,map_ofNat,br.2]
  have fr:starRingEnd ℂ F=F:=cr.2
  have dec:F=E*O:=original_ordinary_factor R sol
  have ore:starRingEnd ℂ O=O:=by
    apply mul_left_cancel₀ en
    calc E*starRingEnd ℂ O=starRingEnd ℂ (E*O):=by rw [map_mul,er]
         _=E*O:=by rw [←dec,fr]
  let a:=fourHandle k 1 (squareY Y) (squarePoint z)*(O/E)
  have ar:starRingEnd ℂ a=a:=by simp only [a,map_mul,map_div₀,ore,er,br.1]
  have real_a:(a.re:ℂ)=a:=Complex.conj_eq_iff_re.mp ar
  have sqr:fourHandle (2*k) 1 Y (liftPoint z)=a^2:=by
    rw [original_handle_recursion nz R sol];exact (mul_pow _ _ 2).symm
  have nr:a.re≠0:=by
    intro e;apply active;rw [sqr,←real_a,e];norm_num
  exact ⟨a.re^2,sq_pos_of_ne_zero nr,by rw [sqr,Complex.ofReal_pow,real_a]⟩

#print axioms projectively_real_cover_positive
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
