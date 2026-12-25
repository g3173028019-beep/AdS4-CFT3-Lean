import AdS4CFT3.TwistedFlavorDoubleCoverOddProduct
import AdS4CFT3.TwistedFlavorDoubleCoverHandle
/-! # The genuine odd/even quotient with all diagonal divergences removed
One factor of 2|Gii| per color is exactly the self-residue budget of the
reduced regular paired saddle. A uniform positive lower bound on this
diagonal score and the reduced pole-removed determinant are explicit.
The odd determinant itself need not be nonzero. -/
noncomputable section
namespace AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover
open Complex Matrix Finset Abelian Physical
open scoped Matrix
def selfBudget {m:ℕ}(G:Fin m→Fin m→ℂ):ℝ:=∏i,(2*‖G i i‖)
def detBudget {m:ℕ}(k:ℕ)(G:Fin m→Fin m→ℂ):ℝ:=‖(jMatrix (k:ℂ) G).det‖/selfBudget G
def detRatio {m:ℕ}(k:ℕ)(Y:Four)(z:Point m):ℂ:=
  (oddJac k Y z).det/((2:ℂ)^(2*m)*(jMatrix (k:ℂ) (pairScore (squareY Y) (squarePoint z))).det)

theorem self_product_le {m:ℕ}(G:Fin m→Fin m→ℂ){c:ℝ}(cp:0<c)(floor:∀i,c≤‖G i i‖):
    (∏i,(1+2*‖G i i‖))≤(1+(2*c)⁻¹)^m*selfBudget G:=by
  have x(i:Fin m):1+2*‖G i i‖≤(1+(2*c)⁻¹)*(2*‖G i i‖):=by
    have c0:0<2*c:=by positivity
    have e:1≤(2*c)⁻¹*(2*‖G i i‖):=by
      rw [inv_mul_eq_div,one_le_div c0];linarith only [floor i]
    linarith only [e,add_mul 1 ((2*c)⁻¹) (2*‖G i i‖)]
  have p:=prod_le_prod₀ (s:=univ) (fun (i:Fin m) _=>show 0≤1+2*‖G i i‖ by positivity) (fun i _=>x i)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,selfBudget] using p

/-- The even determinant is 2^(2m) times the reduced determinant,
so dropping its harmless factor ≥1 is on the correct side. -/
theorem microscopic_ratio_envelope {m:ℕ}(k:ℕ){Y:Four}{z:Point m}(h:PhysicalPhase Y)
    {δ c L:ℝ}(dp:0<δ)(clear:PoleClear Y δ)(cp:0<c)(lp:0≤L)
    (R:regularFour (squareY Y) (squarePoint z))
    (floor:∀i,c≤‖pairScore (squareY Y) (squarePoint z) i i‖)
    (off:∀i j,i≠j→‖pairScore (squareY Y) (squarePoint z) i j‖≤L)
    (nd:(jMatrix (k:ℂ) (pairScore (squareY Y) (squarePoint z))).det≠0):
    let G:=pairScore (squareY Y) (squarePoint z)
    let A:=headroom m (2*k) (2*L+4*(1+δ⁻¹))
    ‖detRatio k Y z‖≤((2*(m:ℝ)*A)^(2*m)*(1+(2*c)⁻¹)^m)/detBudget k G:=by
  intro G A
  let D:=‖(jMatrix (k:ℂ) G).det‖
  have dp':0<D:=norm_pos_iff.mpr nd
  have ap:0≤A:=by dsimp [A,headroom];positivity
  have sp:0<selfBudget G:=prod_pos (fun i _=>mul_pos (by norm_num) (cp.trans_le (floor i)))
  have f:((2*m).factorial:ℝ)≤(2*(m:ℝ))^(2*m):=by exact_mod_cast Nat.factorial_le_pow (2*m)
  have a:=physical_odd_envelope k h dp clear lp R off
  change ‖(oddJac k Y z).det‖≤((2*m).factorial:ℝ)*A^(2*m)*∏i,(1+2*‖G i i‖) at a
  have num:‖(oddJac k Y z).det‖≤((2*(m:ℝ)*A)^(2*m)*(1+(2*c)⁻¹)^m)*selfBudget G:=by
    rw [mul_pow,mul_assoc _ ((1+(2*c)⁻¹)^m)]
    exact a.trans (mul_le_mul (mul_le_mul_of_nonneg_right f (pow_nonneg ap _)) (self_product_le G cp floor)
      (prod_nonneg fun _ _=>by positivity) (by positivity))
  have exp:1≤(2:ℝ)^(2*m):=one_le_pow₀ (by norm_num)
  unfold detRatio;rw [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
  change ‖(oddJac k Y z).det‖/((2:ℝ)^(2*m)*D)≤_
  calc _≤‖(oddJac k Y z).det‖/D:=by
         exact div_le_div_of_nonneg_left (norm_nonneg _) dp' (le_mul_of_one_le_left dp'.le exp)
       _≤(((2*(m:ℝ)*A)^(2*m)*(1+(2*c)⁻¹)^m)*selfBudget G)/D:=div_le_div_of_nonneg_right num dp'.le
       _=_:=by unfold detBudget;change _=_/(D/selfBudget G);field_simp [sp.ne',dp'.ne']

#print axioms microscopic_ratio_envelope
end AdS4CFT3.Twisted.AlgebraicBethe.Flavor.AllVacua.DoubleCover

