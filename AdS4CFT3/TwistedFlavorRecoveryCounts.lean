import AdS4CFT3.TwistedFlavorMacroMesh
/-! # Exactly N recovery points with controlled bin occupancies
One bin receives the rounding remainder (at most the number of bins).
Uniform error is O(M/N), including for bins of zero target mass. -/
noncomputable section
namespace AdS4CFT3.Twisted.FlavorCertificate
open Real Finset
def floorCount {M:ℕ}(N:ℕ)(w:Fin M→ℝ)(j:Fin M):ℕ:=⌊(N:ℝ)*w j⌋₊
def count {M:ℕ}(j0:Fin M)(N:ℕ)(w:Fin M→ℝ)(j:Fin M):ℕ:=floorCount N w j+if j=j0 then N-∑i,floorCount N w i else 0
theorem floor_range {M:ℕ}(N:ℕ){w:Fin M→ℝ}(pos:∀j,0≤w j)(unit:∑j,w j=1):
    (∑j,floorCount N w j)≤N ∧ N≤(∑j,floorCount N w j)+M:=by
  have a(j:Fin M):(floorCount N w j:ℝ)≤N*w j:=Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (pos j))
  have b(j:Fin M):(N:ℝ)*w j≤(floorCount N w j:ℝ)+1:=(Nat.lt_floor_add_one _).le
  have l:=sum_le_sum (s:=univ) (fun j _=>a j);have r:=sum_le_sum (s:=univ) (fun j _=>b j)
  rw [←mul_sum,unit,mul_one] at l r
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at r
  exact ⟨by exact_mod_cast l,by exact_mod_cast r⟩
theorem count_total {M:ℕ}(j0:Fin M)(N:ℕ){w:Fin M→ℝ}(pos:∀j,0≤w j)(unit:∑j,w j=1):∑j,count j0 N w j=N:=by
  have h:=floor_range N pos unit
  simp only [count,sum_add_distrib,sum_ite_eq',mem_univ,ite_true];omega
theorem count_fraction {M:ℕ}(j0:Fin M){N:ℕ}(hn:0<N){w:Fin M→ℝ}(pos:∀j,0≤w j)(unit:∑j,w j=1)(j:Fin M):
    |(count j0 N w j:ℝ)/(N:ℝ)-w j|≤((M:ℝ)+1)/(N:ℝ):=by
  have n:0<(N:ℝ):=by exact_mod_cast hn
  have o:=floor_range N pos unit
  have l:floorCount N w j≤count j0 N w j:=by unfold count;omega
  have h:count j0 N w j≤floorCount N w j+M:=by unfold count;split_ifs <;>omega
  have a:(floorCount N w j:ℝ)≤(N:ℝ)*w j:=Nat.floor_le (mul_nonneg n.le (pos j))
  have b:(N:ℝ)*w j≤(floorCount N w j:ℝ)+1:=(Nat.lt_floor_add_one _).le
  have l':(floorCount N w j:ℝ)≤count j0 N w j:=by exact_mod_cast l
  have h':(count j0 N w j:ℝ)≤(floorCount N w j:ℝ)+M:=by exact_mod_cast h
  rw [abs_sub_le_iff];constructor <;>apply (le_div_iff₀ n).mpr <;>field_simp <;>nlinarith [Nat.cast_nonneg (α:=ℝ) M]
#print axioms count_total
#print axioms count_fraction
end AdS4CFT3.Twisted.FlavorCertificate
