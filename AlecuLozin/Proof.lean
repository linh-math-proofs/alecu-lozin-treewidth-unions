module

public import AlecuLozin.Statement
import Mathlib

namespace AlecuLozin

/-! ### Section 1: Treewidth `≤ 2` Forbids `K_4` Minors (`no_k4_branch_sets`) -/

private def liftWalkAvoidLeaf {m : ℕ} {T : SimpleGraph (Fin m)} {S : Set (Fin m)}
    {l p : Fin m} (hl : ∀ x : Fin m, T.Adj l x → x = p) :
    ∀ {a b : S}, (w : (T.induce S).Walk a b) → w.support.Nodup →
      (ha : a.1 ≠ l) → (hb : b.1 ≠ l) →
      (T.induce {x : Fin m | x ∈ S ∧ x ≠ l}).Walk ⟨a.1, a.2, ha⟩ ⟨b.1, b.2, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | a, b, @SimpleGraph.Walk.cons _ _ _ z _ hadj rest, hnodup, ha, hb =>
    have hz : z.1 ≠ l := by
      intro hzl
      cases rest with
      | nil => exact hb hzl
      | @cons _ w' _ hadj2 rest' =>
        have hadj_la : T.Adj l a.1 := hzl ▸ (show T.Adj a.1 z.1 from hadj).symm
        have hadj_lw : T.Adj l w'.1 := hzl ▸ (show T.Adj z.1 w'.1 from hadj2)
        have haw' : a = w' := Subtype.ext ((hl a.1 hadj_la).trans (hl w'.1 hadj_lw).symm)
        cases haw'
        exact (List.nodup_cons.mp hnodup).1 (List.mem_cons_of_mem z rest'.start_mem_support)
    have hadj' : (T.induce {x : Fin m | x ∈ S ∧ x ≠ l}).Adj ⟨a.1, a.2, ha⟩ ⟨z.1, z.2, hz⟩ := hadj
    .cons hadj' (liftWalkAvoidLeaf hl rest (List.nodup_cons.mp hnodup).2 hz hb)

private theorem no_k4_decomp : ∀ m : ℕ, ∀ (T : SimpleGraph (Fin m))
    (bag : Fin m → Finset (Fin 4)),
    T.IsTree →
    (∀ i : Fin m, (bag i).card ≤ 3) →
    (∀ u v : Fin 4, ∃ i : Fin m, u ∈ bag i ∧ v ∈ bag i) →
    (∀ v : Fin 4, (T.induce {i : Fin m | v ∈ bag i}).Connected) → False := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro T bag hT hcard hpair hconn
    rcases m with _ | m'
    · exact Fin.elim0 hT.nonempty.some
    rcases m' with _ | m''
    · have huniv : bag 0 = Finset.univ := by
        ext v
        simp only [Finset.mem_univ, iff_true]
        rcases hpair v v with ⟨i, hi, _⟩
        fin_cases i
        exact hi
      have hc4 : (bag 0).card = 4 := by rw [huniv]; rfl
      have hc3 := hcard 0
      omega
    · classical
      have hex_le1 : ∃ l : Fin (m'' + 2), T.degree l ≤ 1 := by
        by_contra hall
        simp only [not_exists, not_le] at hall
        have hsum_ge : 2 * (m'' + 2) ≤ ∑ x : Fin (m'' + 2), T.degree x := by
          calc
            2 * (m'' + 2) = ∑ _ : Fin (m'' + 2), 2 := by simp [mul_comm]
            _ ≤ ∑ x : Fin (m'' + 2), T.degree x := Finset.sum_le_sum fun x _ ↦ hall x
        have hsum_eq : ∑ x : Fin (m'' + 2), T.degree x = 2 * T.edgeFinset.card :=
          T.sum_degrees_eq_twice_card_edges
        have hedge : T.edgeFinset.card + 1 = m'' + 2 := by
          simpa using hT.card_edgeFinset
        omega
      rcases hex_le1 with ⟨l, hl_le⟩
      have h1lt : 1 < m'' + 1 + 1 := Nat.succ_lt_succ (Nat.zero_lt_succ m'')
      have h0lt : 0 < m'' + 1 + 1 := Nat.zero_lt_succ (m'' + 1)
      obtain ⟨other, hother_ne⟩ : ∃ other : Fin (m'' + 1 + 1), l ≠ other := by
        by_cases hl0 : l.val = 0
        · refine ⟨⟨1, h1lt⟩, fun h ↦ ?_⟩
          have hv : l.val = 1 := congrArg Fin.val h
          exact absurd (hl0.symm.trans hv) (by decide)
        · exact ⟨⟨0, h0lt⟩, fun h ↦ hl0 (congrArg Fin.val h)⟩
      have hl_pos : 1 ≤ T.degree l := by
        rcases hT.1 l other with ⟨w⟩
        cases w with
        | nil => exact absurd rfl hother_ne
        | cons hadj _ =>
          rw [← T.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨_, (T.mem_neighborFinset l _).mpr hadj⟩
      have hl_deg1 : (T.neighborFinset l).card = 1 := by
        rw [T.card_neighborFinset_eq_degree]; omega
      rcases Finset.card_eq_one.mp hl_deg1 with ⟨p, hp_set⟩
      have hp_iff : ∀ x : Fin (m'' + 2), T.Adj l x ↔ x = p := fun x ↦ by
        simpa [SimpleGraph.mem_neighborFinset] using Finset.ext_iff.mp hp_set x
      have hp_adj : T.Adj l p := (hp_iff p).mpr rfl
      have hp_ne : p ≠ l := (T.ne_of_adj hp_adj).symm
      have hex_out : ∀ v : Fin 4, ∃ j : Fin (m'' + 2), j ≠ l ∧ v ∈ bag j := fun v ↦ by
        have hlt4 : (bag l).card < (Finset.univ : Finset (Fin 4)).card := by
          have := hcard l; simp only [Finset.card_univ, Fintype.card_fin]; omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt4 with ⟨w, _, hw_not⟩
        rcases hpair v w with ⟨j, hvj, hwj⟩
        exact ⟨j, fun hjl ↦ hw_not (hjl ▸ hwj), hvj⟩
      have hbag_p : ∀ v : Fin 4, v ∈ bag l → v ∈ bag p := fun v hvl ↦ by
        rcases hex_out v with ⟨j, hjl, hvj⟩
        rcases hconn v ⟨l, hvl⟩ ⟨j, hvj⟩ with ⟨w⟩
        have hne_lj : (⟨l, hvl⟩ : {i : Fin (m'' + 2) | v ∈ bag i}) ≠ ⟨j, hvj⟩ :=
          fun h ↦ hjl (congrArg Subtype.val h).symm
        have hnot_nil : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne hne_lj
        have hadj_snd : T.Adj l w.snd.1 := w.adj_snd hnot_nil
        have hsnd_eq : w.snd.1 = p := (hp_iff w.snd.1).mp hadj_snd
        exact hsnd_eq ▸ w.snd.2
      let W := {x : Fin (m'' + 2) // x ≠ l}
      have hW_card : Fintype.card W = m'' + 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        omega
      let e : Fin (m'' + 1) ≃ W :=
        (Fintype.equivOfCardEq (by rw [Fintype.card_fin, hW_card])).symm
      let f : Fin (m'' + 1) ↪ Fin (m'' + 2) :=
        ⟨fun k ↦ (e k).1, fun a b hab ↦ e.injective (Subtype.ext hab)⟩
      have hf_symm : ∀ w : W, f (e.symm w) = w.1 :=
        fun w ↦ congrArg Subtype.val (e.apply_symm_apply w)
      let T' : SimpleGraph (Fin (m'' + 1)) := T.comap f
      let bag' : Fin (m'' + 1) → Finset (Fin 4) := fun k ↦ bag (f k)
      have hf_ne : ∀ k : Fin (m'' + 1), f k ≠ l := fun k ↦ (e k).2
      have hT'_conn : T'.Connected := by
        refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨0, by omega⟩⟩ }
        rcases hT.1 (f a) (f b) with ⟨w⟩
        let wU : (T.induce Set.univ).Walk ⟨f a, trivial⟩ ⟨f b, trivial⟩ :=
          w.induce Set.univ (fun _ _ ↦ trivial)
        let qU := wU.toPath
        let wAvoid := liftWalkAvoidLeaf (fun x hx ↦ (hp_iff x).mp hx) qU.1 qU.2.support_nodup (hf_ne a) (hf_ne b)
        let hom : (T.induce {x : Fin (m'' + 2) | x ∈ (Set.univ : Set (Fin (m'' + 2))) ∧ x ≠ l}) →g T' :=
          { toFun := fun x ↦ e.symm ⟨x.1, x.2.2⟩
            map_rel' := fun {x y} hxy ↦ by
              change T.Adj (f (e.symm ⟨x.1, x.2.2⟩)) (f (e.symm ⟨y.1, y.2.2⟩))
              rw [hf_symm, hf_symm]
              exact hxy }
        have hga : hom ⟨f a, trivial, hf_ne a⟩ = a := by
          change e.symm (e a) = a; exact e.symm_apply_apply a
        have hgb : hom ⟨f b, trivial, hf_ne b⟩ = b := by
          change e.symm (e b) = b; exact e.symm_apply_apply b
        exact ⟨(wAvoid.map hom).copy hga hgb⟩
      have hT'_acyc : T'.IsAcyclic := by
        intro k c hc
        let emb : T' ↪g T := ⟨f, Iff.rfl⟩
        exact hT.2 (c.map emb.toHom) (hc.map emb.injective)
      have hpair' : ∀ u v : Fin 4, ∃ k : Fin (m'' + 1), u ∈ bag' k ∧ v ∈ bag' k := fun u v ↦ by
        rcases hpair u v with ⟨i, hui, hvi⟩
        by_cases hil : i = l
        · subst hil
          refine ⟨e.symm ⟨p, hp_ne⟩, ?_, ?_⟩
          · dsimp only [bag']; rw [hf_symm]; exact hbag_p u hui
          · dsimp only [bag']; rw [hf_symm]; exact hbag_p v hvi
        · refine ⟨e.symm ⟨i, hil⟩, ?_, ?_⟩
          · dsimp only [bag']; rw [hf_symm]; exact hui
          · dsimp only [bag']; rw [hf_symm]; exact hvi
      have hconn' : ∀ v : Fin 4, (T'.induce {k : Fin (m'' + 1) | v ∈ bag' k}).Connected := fun v ↦ by
        rcases hex_out v with ⟨j, hjl, hvj⟩
        have hvj' : v ∈ bag' (e.symm ⟨j, hjl⟩) := by
          dsimp only [bag']; rw [hf_symm]; exact hvj
        refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨e.symm ⟨j, hjl⟩, hvj'⟩⟩ }
        rcases hconn v ⟨f a.1, a.2⟩ ⟨f b.1, b.2⟩ with ⟨w⟩
        let q := w.toPath
        let wAvoid := liftWalkAvoidLeaf (fun x hx ↦ (hp_iff x).mp hx) q.1 q.2.support_nodup
          (hf_ne a.1) (hf_ne b.1)
        let hom : (T.induce {x : Fin (m'' + 2) | x ∈ {i : Fin (m'' + 2) | v ∈ bag i} ∧ x ≠ l}) →g
            (T'.induce {k : Fin (m'' + 1) | v ∈ bag' k}) :=
          { toFun := fun x ↦ ⟨e.symm ⟨x.1, x.2.2⟩, by
              change v ∈ bag (f (e.symm ⟨x.1, x.2.2⟩))
              rw [hf_symm]
              exact x.2.1⟩
            map_rel' := fun {x y} hxy ↦ by
              change T.Adj (f (e.symm ⟨x.1, x.2.2⟩)) (f (e.symm ⟨y.1, y.2.2⟩))
              rw [hf_symm, hf_symm]
              exact hxy }
        have hga : hom ⟨f a.1, a.2, hf_ne a.1⟩ = a := by
          apply Subtype.ext; change e.symm (e a.1) = a.1; exact e.symm_apply_apply a.1
        have hgb : hom ⟨f b.1, b.2, hf_ne b.1⟩ = b := by
          apply Subtype.ext; change e.symm (e b.1) = b.1; exact e.symm_apply_apply b.1
        exact ⟨(wAvoid.map hom).copy hga hgb⟩
      exact ih (m'' + 1) (by omega) T' bag' ⟨hT'_conn, hT'_acyc⟩ (fun k ↦ hcard (f k)) hpair' hconn'

/-- Any graph `G` with `HasTreewidthLeTwo G` cannot contain `4` pairwise-disjoint nonempty
connected branch sets that are pairwise adjacent in `G` (a `K_4` minor). -/
private theorem no_k4_branch_sets {n : ℕ} {G : SimpleGraph (Fin n)}
    (htw : HasTreewidthLeTwo G)
    (V : Fin 4 → Set (Fin n))
    (hne : ∀ α : Fin 4, (V α).Nonempty)
    (hdisj : ∀ α β : Fin 4, α ≠ β → Disjoint (V α) (V β))
    (hconnV : ∀ α : Fin 4, (G.induce (V α)).Connected)
    (hadjV : ∀ α β : Fin 4, α ≠ β → ∃ u ∈ V α, ∃ v ∈ V β, G.Adj u v) : False := by
  classical
  rcases htw with ⟨m, _, T, bag, hT, hcard, hcov, hedge, hconn⟩
  let bag4 : Fin m → Finset (Fin 4) :=
    fun i ↦ Finset.univ.filter fun α ↦ ∃ v ∈ V α, v ∈ bag i
  have hmem_bag4 : ∀ (i : Fin m) (α : Fin 4), α ∈ bag4 i ↔ ∃ v ∈ V α, v ∈ bag i := by
    intro i α; simp [bag4]
  have hcard4 : ∀ i : Fin m, (bag4 i).card ≤ 3 := fun i ↦ by
    let pick : Fin 4 → Fin n := fun α ↦
      if h : ∃ v ∈ V α, v ∈ bag i then Classical.choose h else Classical.choose (hne 0)
    have hmaps : Set.MapsTo pick (bag4 i : Set (Fin 4)) (bag i : Set (Fin n)) := by
      intro α hα
      have hex : ∃ v ∈ V α, v ∈ bag i := (hmem_bag4 i α).mp hα
      dsimp [pick]
      rw [dif_pos hex]
      exact (Classical.choose_spec hex).2
    have hinj : Set.InjOn pick (bag4 i : Set (Fin 4)) := by
      intro α hα β hβ heq
      by_contra hne_αβ
      have hexα : ∃ v ∈ V α, v ∈ bag i := (hmem_bag4 i α).mp hα
      have hexβ : ∃ v ∈ V β, v ∈ bag i := (hmem_bag4 i β).mp hβ
      have hvα : pick α ∈ V α := by dsimp [pick]; rw [dif_pos hexα]; exact (Classical.choose_spec hexα).1
      have hvβ : pick β ∈ V β := by dsimp [pick]; rw [dif_pos hexβ]; exact (Classical.choose_spec hexβ).1
      exact Set.disjoint_left.mp (hdisj α β hne_αβ) hvα (heq ▸ hvβ)
    exact le_trans (Finset.card_le_card_of_injOn pick hmaps hinj) (hcard i)
  have hpair4 : ∀ α β : Fin 4, ∃ i : Fin m, α ∈ bag4 i ∧ β ∈ bag4 i := fun α β ↦ by
    by_cases hαβ : α = β
    · subst hαβ
      rcases hne α with ⟨u, hu⟩
      rcases hcov u with ⟨i, hui⟩
      exact ⟨i, (hmem_bag4 i α).mpr ⟨u, hu, hui⟩, (hmem_bag4 i α).mpr ⟨u, hu, hui⟩⟩
    · rcases hadjV α β hαβ with ⟨u, hu, v, hv, huv⟩
      rcases hedge u v huv with ⟨i, hui, hvi⟩
      exact ⟨i, (hmem_bag4 i α).mpr ⟨u, hu, hui⟩, (hmem_bag4 i β).mpr ⟨v, hv, hvi⟩⟩
  have hconn4 : ∀ α : Fin 4, (T.induce {i : Fin m | α ∈ bag4 i}).Connected := fun α ↦ by
    rcases hne α with ⟨u₀, hu₀⟩
    rcases hcov u₀ with ⟨i₀, hi₀⟩
    have hi₀_mem : α ∈ bag4 i₀ := (hmem_bag4 i₀ α).mpr ⟨u₀, hu₀, hi₀⟩
    have single_reach : ∀ (u : Fin n) (huV : u ∈ V α) (j₁ j₂ : Fin m)
        (hj₁ : u ∈ bag j₁) (hj₂ : u ∈ bag j₂),
        (T.induce {i : Fin m | α ∈ bag4 i}).Reachable
          ⟨j₁, (hmem_bag4 j₁ α).mpr ⟨u, huV, hj₁⟩⟩
          ⟨j₂, (hmem_bag4 j₂ α).mpr ⟨u, huV, hj₂⟩⟩ := by
      intro u huV j₁ j₂ hj₁ hj₂
      rcases hconn u ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ with ⟨w⟩
      let hom : (T.induce {i : Fin m | u ∈ bag i}) →g (T.induce {i : Fin m | α ∈ bag4 i}) :=
        { toFun := fun x ↦ ⟨x.1, (hmem_bag4 x.1 α).mpr ⟨u, huV, x.2⟩⟩
          map_rel' := fun hxy ↦ hxy }
      exact ⟨w.map hom⟩
    have walk_reach : ∀ {a b : V α} (w : (G.induce (V α)).Walk a b)
        (j₁ j₂ : Fin m) (ha : a.1 ∈ bag j₁) (hb : b.1 ∈ bag j₂),
        (T.induce {i : Fin m | α ∈ bag4 i}).Reachable
          ⟨j₁, (hmem_bag4 j₁ α).mpr ⟨a.1, a.2, ha⟩⟩
          ⟨j₂, (hmem_bag4 j₂ α).mpr ⟨b.1, b.2, hb⟩⟩ := by
      intro a b w
      induction w with
      | @nil u =>
        intro j₁ j₂ ha hb
        exact single_reach u.1 u.2 j₁ j₂ ha hb
      | @cons a c b hadj rest ih =>
        intro j₁ j₂ ha hb
        rcases hedge a.1 c.1 hadj with ⟨j_mid, ha_mid, hc_mid⟩
        exact (single_reach a.1 a.2 j₁ j_mid ha ha_mid).trans (ih j_mid j₂ hc_mid hb)
    refine { preconnected := fun x y ↦ ?_, nonempty := ⟨⟨i₀, hi₀_mem⟩⟩ }
    rcases (hmem_bag4 x.1 α).mp x.2 with ⟨u₁, hu₁, hbag₁⟩
    rcases (hmem_bag4 y.1 α).mp y.2 with ⟨u₂, hu₂, hbag₂⟩
    rcases (hconnV α).1 ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ with ⟨wV⟩
    exact walk_reach wV x.1 y.1 hbag₁ hbag₂
  exact no_k4_decomp m T bag4 hT hcard4 hpair4 hconn4

/-! ### Section 2: Parent-Pointer Trees (`perfectBinTree` and `doubleStar`) -/

/-- General tree on `Fin n` defined by a parent function `p : ℕ → ℕ` satisfying `p k < k` for `1 ≤ k < n`. -/
private def parentGraph (n : ℕ) (p : ℕ → ℕ)
    (hp : ∀ k : ℕ, 1 ≤ k → k < n → p k < k) : SimpleGraph (Fin n) where
  Adj u v := (1 ≤ u.val ∧ p u.val = v.val) ∨ (1 ≤ v.val ∧ p v.val = u.val)
  symm := ⟨fun _ _ h ↦ Or.symm h⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨h1, heq⟩ | ⟨h1, heq⟩ <;> have := hp u.val h1 u.isLt <;> omega⟩

private instance instDecidableRelParentGraph (n : ℕ) (p : ℕ → ℕ)
    (hp : ∀ k : ℕ, 1 ≤ k → k < n → p k < k) : DecidableRel (parentGraph n p hp).Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable ((1 ≤ u.val ∧ p u.val = v.val) ∨ (1 ≤ v.val ∧ p v.val = u.val)))

private theorem isTree_parentGraph {n : ℕ} (hn : 1 ≤ n) (p : ℕ → ℕ)
    (hp : ∀ k : ℕ, 1 ≤ k → k < n → p k < k) : (parentGraph n p hp).IsTree := by
  have h0 : 0 < n := hn
  have hreach0 : ∀ k : ℕ, (hk : k < n) → (parentGraph n p hp).Reachable ⟨0, h0⟩ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · exact .rfl
      · have hpk : p k < k := hp k hk_pos hk
        have hadj : (parentGraph n p hp).Adj ⟨p k, lt_trans hpk hk⟩ ⟨k, hk⟩ :=
          Or.inr ⟨hk_pos, rfl⟩
        exact (ih (p k) hpk (lt_trans hpk hk)).trans ⟨.cons hadj .nil⟩
  have hconn : (parentGraph n p hp).Connected :=
    { preconnected := fun a b ↦ (hreach0 a.val a.isLt).symm.trans (hreach0 b.val b.isLt)
      nonempty := ⟨⟨0, h0⟩⟩ }
  let edgeEmb : Fin (n - 1) ↪ Sym2 (Fin n) :=
    ⟨fun i ↦
      have hi1 : i.val + 1 < n := by omega
      have hp_lt : p (i.val + 1) < n := lt_trans (hp (i.val + 1) (by omega) hi1) hi1
      s(⟨p (i.val + 1), hp_lt⟩, ⟨i.val + 1, hi1⟩),
     fun a b hab ↦ by
      have ha1 : a.val + 1 < n := by omega
      have hb1 : b.val + 1 < n := by omega
      have hpa : p (a.val + 1) < a.val + 1 := hp (a.val + 1) (by omega) ha1
      have hpb : p (b.val + 1) < b.val + 1 := hp (b.val + 1) (by omega) hb1
      rcases Sym2.eq_iff.mp hab with ⟨_, h2⟩ | ⟨h1, h2⟩
      · have hv : a.val + 1 = b.val + 1 := (Fin.mk.injEq _ _ _ _).mp h2
        exact Fin.ext (by omega)
      · have hv1 : p (a.val + 1) = b.val + 1 := (Fin.mk.injEq _ _ _ _).mp h1
        have hv2 : a.val + 1 = p (b.val + 1) := (Fin.mk.injEq _ _ _ _).mp h2
        omega⟩
  have hedge_eq : (parentGraph n p hp).edgeFinset = Finset.univ.map edgeEmb := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_map,
        Finset.mem_univ, true_and]
      constructor
      · rintro (⟨hu1, hpuv⟩ | ⟨hv1, hpvu⟩)
        · refine ⟨⟨u.val - 1, by omega⟩, ?_⟩
          have hu_eq : u.val - 1 + 1 = u.val := by omega
          dsimp [edgeEmb]
          exact Sym2.eq_iff.mpr (Or.inr
            ⟨Fin.ext (by dsimp; rw [hu_eq]; exact hpuv), Fin.ext (by dsimp; exact hu_eq)⟩)
        · refine ⟨⟨v.val - 1, by omega⟩, ?_⟩
          have hv_eq : v.val - 1 + 1 = v.val := by omega
          dsimp [edgeEmb]
          exact Sym2.eq_iff.mpr (Or.inl
            ⟨Fin.ext (by dsimp; rw [hv_eq]; exact hpvu), Fin.ext (by dsimp; exact hv_eq)⟩)
      · rintro ⟨i, hi⟩
        dsimp [edgeEmb] at hi
        rcases Sym2.eq_iff.mp hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨by dsimp; omega, rfl⟩
        · exact Or.inl ⟨by dsimp; omega, rfl⟩
  have hcard : (parentGraph n p hp).edgeFinset.card + 1 = n := by
    rw [hedge_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    omega
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  have hce : (parentGraph n p hp).edgeFinset.card = Fintype.card (parentGraph n p hp).edgeSet :=
    Set.toFinset_card _
  rw [Nat.card_eq_fintype_card, ← hce, Nat.card_eq_fintype_card, Fintype.card_fin]
  exact hcard

/-- Double star `C(a, n - 2 - a)` on `Fin n` (`1 ≤ a`, `a + 3 ≤ n`): spine `{0, 1}`,
`a` leaves `{2, ..., a + 1}` attached to `0`, and `n - 2 - a` leaves `{a + 2, ..., n - 1}` attached to `1`. -/
private def doubleStar (n a : ℕ) (ha : 1 ≤ a) : SimpleGraph (Fin n) :=
  parentGraph n (fun k ↦ if k < 2 + a then 0 else 1) (fun k hk _ ↦ by split_ifs <;> omega)

private theorem isCaterpillar_doubleStar {n a : ℕ} (ha : 1 ≤ a) (han : a + 3 ≤ n) :
    IsCaterpillar (doubleStar n a ha) := by
  have hn : 1 ≤ n := by omega
  refine ⟨isTree_parentGraph hn _ _, ?_⟩
  have hleaf_iff : ∀ v : Fin n, ¬ IsLeaf (doubleStar n a ha) v ↔ v.val = 0 ∨ v.val = 1 := by
    intro v
    constructor
    · intro hnl
      by_contra hge2
      have hv2 : 2 ≤ v.val := by omega
      apply hnl
      by_cases hlt : v.val < 2 + a
      · refine ⟨⟨0, by omega⟩, Or.inl ⟨by omega, by simp [hlt]⟩, fun w hw ↦ ?_⟩
        apply Fin.ext; dsimp
        rcases hw with ⟨_, hpw⟩ | ⟨hw1, hpw⟩
        · simp [hlt] at hpw; omega
        · dsimp at hpw; split_ifs at hpw <;> omega
      · refine ⟨⟨1, by omega⟩, Or.inl ⟨by omega, by simp [hlt]⟩, fun w hw ↦ ?_⟩
        apply Fin.ext; dsimp
        rcases hw with ⟨_, hpw⟩ | ⟨hw1, hpw⟩
        · simp [hlt] at hpw; omega
        · dsimp at hpw; split_ifs at hpw <;> omega
    · rintro (hv0 | hv1) ⟨w, _, huniq⟩
      · let w1 : Fin n := ⟨1, by omega⟩
        let w2 : Fin n := ⟨2, by omega⟩
        have h1 : w1 = w := huniq w1 (Or.inr ⟨by dsimp [w1]; omega, by
          dsimp [w1]; rw [if_pos (by omega)]; exact hv0.symm⟩)
        have h2 : w2 = w := huniq w2 (Or.inr ⟨by dsimp [w2]; omega, by
          dsimp [w2]; rw [if_pos (by omega)]; exact hv0.symm⟩)
        have : (1 : ℕ) = 2 := congrArg Fin.val (h1.trans h2.symm)
        omega
      · let w0 : Fin n := ⟨0, by omega⟩
        let wb : Fin n := ⟨2 + a, by omega⟩
        have h0' : w0 = w := huniq w0 (Or.inl ⟨by omega, by
          dsimp [w0]; rw [hv1]; simp [show 1 < 2 + a by omega]⟩)
        have hb' : wb = w := huniq wb (Or.inr ⟨by dsimp [wb]; omega, by
          dsimp [wb]; rw [if_neg (by omega)]; exact hv1.symm⟩)
        have : 0 = 2 + a := congrArg Fin.val (h0'.trans hb'.symm)
        omega
  refine ⟨2, { toFun := fun i ↦
                 if hi : i.val = 0 then ⟨⟨0, by omega⟩, (hleaf_iff _).mpr (Or.inl rfl)⟩
                 else ⟨⟨1, by omega⟩, (hleaf_iff _).mpr (Or.inr rfl)⟩
               invFun := fun x ↦
                 if x.1.val = 0 then ⟨0, by decide⟩ else ⟨1, by decide⟩
               left_inv := fun i ↦ by fin_cases i <;> rfl
               right_inv := fun x ↦ by
                 rcases (hleaf_iff x.1).mp x.2 with hx0 | hx1
                 · apply Subtype.ext; apply Fin.ext; simp [hx0]
                 · apply Subtype.ext; apply Fin.ext; simp [hx1] }, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ?_⟩
    change (doubleStar n a ha).Adj ⟨0, _⟩ ⟨1, _⟩
    exact Or.inr ⟨by dsimp; omega, by dsimp; rw [if_pos (by omega)]⟩
  · refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ?_⟩
    change (doubleStar n a ha).Adj ⟨1, _⟩ ⟨0, _⟩
    exact Or.inl ⟨by dsimp; omega, by dsimp; rw [if_pos (by omega)]⟩
  · simp

/-- Heap-indexed tree on `Fin n` with parent `(k - 1) / 2` (for `n = 2^h - 1`, the perfect binary tree). -/
private def binTree (n : ℕ) : SimpleGraph (Fin n) :=
  parentGraph n (fun k ↦ (k - 1) / 2) (fun k hk _ ↦ by omega)

private theorem isTree_binTree {n : ℕ} (hn : 1 ≤ n) : (binTree n).IsTree :=
  isTree_parentGraph hn _ _

private theorem binTree_adj_iff {n : ℕ} (u v : Fin n) :
    (binTree n).Adj u v ↔
      (1 ≤ u.val ∧ (u.val - 1) / 2 = v.val) ∨ v.val = 2 * u.val + 1 ∨ v.val = 2 * u.val + 2 := by
  dsimp [binTree, parentGraph]
  refine or_congr Iff.rfl ?_
  omega

/-! ### Section 3: Bichromatic Crossing-Edge Bound (`≤ 36`) in `binTree n ⊔ doubleStar` -/

/-- At most `5` roots `{0, 2x+1, 2x+2, 2y+1, 2y+2} \ {x, y}` reach every vertex of `binTree n - {x, y}`. -/
private theorem exists_five_roots_binTree {n : ℕ} (x y : Fin n) :
    ∃ roots : Finset {v : Fin n | v ≠ x ∧ v ≠ y},
      roots.card ≤ 5 ∧
      ∀ z : {v : Fin n | v ≠ x ∧ v ≠ y},
        ∃ r₀ ∈ roots, ((binTree n).induce {v : Fin n | v ≠ x ∧ v ≠ y}).Reachable z r₀ := by
  classical
  let cand : Finset ℕ := {0, 2 * x.val + 1, 2 * x.val + 2, 2 * y.val + 1, 2 * y.val + 2}
  have hcand_card : cand.card ≤ 5 := by
    refine le_trans (Finset.card_insert_le _ _) ?_
    refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
    refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
    refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
    simp
  let roots : Finset {v : Fin n | v ≠ x ∧ v ≠ y} :=
    Finset.univ.filter fun z ↦ z.1.val ∈ cand
  have hroots_card : roots.card ≤ 5 := by
    have hmaps : Set.MapsTo (fun z : {v : Fin n | v ≠ x ∧ v ≠ y} ↦ z.1.val)
        (roots : Set {v : Fin n | v ≠ x ∧ v ≠ y}) (cand : Set ℕ) :=
      fun z hz ↦ (Finset.mem_filter.mp hz).2
    have hinj : Set.InjOn (fun z : {v : Fin n | v ≠ x ∧ v ≠ y} ↦ z.1.val)
        (roots : Set {v : Fin n | v ≠ x ∧ v ≠ y}) :=
      fun a _ b _ hab ↦ Subtype.ext (Fin.ext hab)
    exact le_trans (Finset.card_le_card_of_injOn _ hmaps hinj) hcand_card
  refine ⟨roots, hroots_card, ?_⟩
  intro z
  suffices ∀ m : ℕ, ∀ z : {v : Fin n | v ≠ x ∧ v ≠ y}, z.1.val = m →
      ∃ r₀ ∈ roots, ((binTree n).induce {v : Fin n | v ≠ x ∧ v ≠ y}).Reachable z r₀ from
    this z.1.val z rfl
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro z hzm
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, .rfl⟩
      simp [cand, hzm]
    · let pv : Fin n := ⟨(m - 1) / 2, by have := z.1.isLt; omega⟩
      have hpv_lt : pv.val < m := by dsimp [pv]; omega
      by_cases hpvx : pv = x
      · refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, .rfl⟩
        have hxv : (m - 1) / 2 = x.val := congrArg Fin.val hpvx
        have hcases : m = 2 * x.val + 1 ∨ m = 2 * x.val + 2 := by omega
        rcases hcases with h1 | h1 <;> simp [cand, hzm, h1]
      · by_cases hpvy : pv = y
        · refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, ?_⟩, .rfl⟩
          have hyv : (m - 1) / 2 = y.val := congrArg Fin.val hpvy
          have hcases : m = 2 * y.val + 1 ∨ m = 2 * y.val + 2 := by omega
          rcases hcases with h1 | h1 <;> simp [cand, hzm, h1]
        · let pz : {v : Fin n | v ≠ x ∧ v ≠ y} := ⟨pv, hpvx, hpvy⟩
          have hadj : ((binTree n).induce {v : Fin n | v ≠ x ∧ v ≠ y}).Adj z pz :=
            Or.inl ⟨by dsimp; omega, by dsimp [pz, pv]; rw [hzm]⟩
          rcases ih pv.val hpv_lt pz rfl with ⟨r₀, hr₀_mem, hr₀_reach⟩
          exact ⟨r₀, hr₀_mem, SimpleGraph.Reachable.trans ⟨.cons hadj .nil⟩ hr₀_reach⟩

/-- Trimming a walk between two disjoint sets `A` and `B`: extracts the last exit from `A`. -/
private theorem exists_trimmed_walk {W : Type*} [DecidableEq W] {G : SimpleGraph W}
    {A : Set W} [DecidablePred (· ∈ A)] {a b : W} (ha : a ∈ A) (hb : b ∉ A)
    (w : G.Walk a b) :
    ∃ (a' c : W) (rest : G.Walk c b),
      a' ∈ A ∧ G.Adj a' c ∧ (∀ z ∈ rest.support, z ∉ A) := by
  suffices ∀ (k : ℕ) {a : W}, a ∈ A → ∀ (w : G.Walk a b), w.length ≤ k →
      ∃ (a' c : W) (rest : G.Walk c b),
        a' ∈ A ∧ G.Adj a' c ∧ (∀ z ∈ rest.support, z ∉ A) from
    this w.length ha w le_rfl
  intro k
  induction k with
  | zero =>
    intro a ha w hw0
    cases w with
    | nil => exact absurd ha hb
    | cons _ _ => simp at hw0
  | succ k ih =>
    intro a ha w hwk
    cases w with
    | nil => exact absurd ha hb
    | @cons _ c _ hadj rest =>
      by_cases hex : ∃ z ∈ rest.support, z ∈ A
      · rcases hex with ⟨z, hz_supp, hzA⟩
        let rest' := rest.dropUntil z hz_supp
        have hlen : rest'.length ≤ k := by
          have h1 : rest'.length ≤ rest.length := by
            have hspec := SimpleGraph.Walk.take_spec rest hz_supp
            have hl := congrArg SimpleGraph.Walk.length hspec
            rw [SimpleGraph.Walk.length_append] at hl
            dsimp [rest']
            omega
          simp only [SimpleGraph.Walk.length_cons] at hwk
          omega
        exact ih hzA rest' hlen
      · simp only [not_exists, not_and] at hex
        exact ⟨a, c, rest, ha, hadj, hex⟩

/-- Bound on crossing parent-edges of `R` in `binTree n` whenever `binTree n` and a double star
with spine `{x, y}` and leaf partition `(R, B)` glue into treewidth `≤ 2`. -/
private theorem card_crossNodes_le_36 {n : ℕ} (hn : 4 ≤ n) {H : SimpleGraph (Fin n)}
    (htw : HasTreewidthLeTwo H) (hT_sub : binTree n ≤ H)
    {x y : Fin n} (hxy_adj : H.Adj x y)
    (R : Finset (Fin n)) (hxR : x ∉ R) (hyR : y ∉ R)
    (hR_adj : ∀ u ∈ R, H.Adj u x)
    (hB_adj : ∀ v : Fin n, v ∉ R → v ≠ x → v ≠ y → H.Adj v y) :
    (Finset.univ.filter fun u : Fin n ↦
      1 ≤ u.val ∧ ((u ∈ R) ↔ (⟨(u.val - 1) / 2, by omega⟩ : Fin n) ∉ R)).card ≤ 36 := by
  classical
  have hxy_ne : x ≠ y := H.ne_of_adj hxy_adj
  let par : Fin n → Fin n := fun u ↦ ⟨(u.val - 1) / 2, by omega⟩
  let crossNodes : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.val ∧ ((u ∈ R) ↔ par u ∉ R)
  let touchXY : Finset (Fin n) :=
    crossNodes.filter fun u ↦ u = x ∨ u = y ∨ par u = x ∨ par u = y
  let rbNodes : Finset (Fin n) :=
    crossNodes.filter fun u ↦ ¬ (u = x ∨ u = y ∨ par u = x ∨ par u = y)
  have hpart : crossNodes.card = touchXY.card + rbNodes.card := by
    have hdisj_tr : Disjoint touchXY rbNodes := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      exact (Finset.mem_filter.mp hu2).2 (Finset.mem_filter.mp hu1).2
    rw [← Finset.card_union_of_disjoint hdisj_tr]
    congr 1
    ext u; simp only [touchXY, rbNodes, Finset.mem_union, Finset.mem_filter]; tauto
  -- 1) `touchXY.card ≤ 6` (`x, y, 2x+1, 2x+2, 2y+1, 2y+2`)
  have htouch_le : touchXY.card ≤ 6 := by
    let xyCand : Finset ℕ := {x.val, y.val, 2 * x.val + 1, 2 * x.val + 2, 2 * y.val + 1, 2 * y.val + 2}
    have hxy_card : xyCand.card ≤ 6 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
      refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
      refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
      refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
      simp
    have hmaps : Set.MapsTo Fin.val (touchXY : Set (Fin n)) (xyCand : Set ℕ) := by
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨hu_cr, hxy_cond⟩
      have hu1 : 1 ≤ u.val := (Finset.mem_filter.mp hu_cr).2.1
      rcases hxy_cond with rfl | rfl | hpx | hpy
      · simp [xyCand]
      · simp [xyCand]
      · have hv : (u.val - 1) / 2 = x.val := congrArg Fin.val hpx
        have hc : u.val = 2 * x.val + 1 ∨ u.val = 2 * x.val + 2 := by omega
        rcases hc with h1 | h1 <;> simp [xyCand, h1]
      · have hv : (u.val - 1) / 2 = y.val := congrArg Fin.val hpy
        have hc : u.val = 2 * y.val + 1 ∨ u.val = 2 * y.val + 2 := by omega
        rcases hc with h1 | h1 <;> simp [xyCand, h1]
    exact le_trans (Finset.card_le_card_of_injOn Fin.val hmaps (fun _ _ _ _ h ↦ Fin.ext h)) hxy_card
  -- 2) Cannot find 6 elements of `rbNodes` with pairwise-disjoint `{u, par u}` pairs
  have no_six_disj : ¬ ∃ f : Fin 6 → Fin n,
      (∀ i : Fin 6, f i ∈ rbNodes) ∧
      (∀ i j : Fin 6, i ≠ j → Disjoint ({f i, par (f i)} : Set (Fin n)) {f j, par (f j)}) := by
    rintro ⟨f, hf_rb, hf_disj⟩
    rcases exists_five_roots_binTree (n := n) x y with ⟨roots, hroots_le5, hreach_root⟩
    have h_mem_sub : ∀ i : Fin 6, f i ≠ x ∧ f i ≠ y := fun i ↦ by
      have hi := (Finset.mem_filter.mp (hf_rb i)).2
      tauto
    have hp_mem_sub : ∀ i : Fin 6, par (f i) ≠ x ∧ par (f i) ≠ y := fun i ↦ by
      have hi := (Finset.mem_filter.mp (hf_rb i)).2
      tauto
    let pickRoot : Fin 6 → roots := fun i ↦
      let h := hreach_root ⟨f i, h_mem_sub i⟩
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
    have hcard_lt : Fintype.card roots < Fintype.card (Fin 6) := by
      rw [Fintype.card_coe, Fintype.card_fin]; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt pickRoot hcard_lt with ⟨i, j, hij, hroot_eq⟩
    have hreach_i : ((binTree n).induce {v : Fin n | v ≠ x ∧ v ≠ y}).Reachable
        ⟨f i, h_mem_sub i⟩ (pickRoot i).1 :=
      (Classical.choose_spec (hreach_root ⟨f i, h_mem_sub i⟩)).2
    have hreach_j : ((binTree n).induce {v : Fin n | v ≠ x ∧ v ≠ y}).Reachable
        ⟨f j, h_mem_sub j⟩ (pickRoot j).1 :=
      (Classical.choose_spec (hreach_root ⟨f j, h_mem_sub j⟩)).2
    have hreach_ij : ((binTree n).induce {v : Fin n | v ≠ x ∧ v ≠ y}).Reachable
        ⟨f i, h_mem_sub i⟩ ⟨f j, h_mem_sub j⟩ :=
      hreach_i.trans (congrArg Subtype.val hroot_eq ▸ hreach_j.symm)
    rcases hreach_ij with ⟨w_ij⟩
    let SubT := {v : Fin n | v ≠ x ∧ v ≠ y}
    let Ai : Set SubT := {z : SubT | z.1 = f i ∨ z.1 = par (f i)}
    have hai : (⟨f i, h_mem_sub i⟩ : SubT) ∈ Ai := Or.inl rfl
    have hbj : (⟨f j, h_mem_sub j⟩ : SubT) ∉ Ai := by
      intro hmem
      have h_in_i : f j ∈ ({f i, par (f i)} : Set (Fin n)) := hmem
      have h_in_j : f j ∈ ({f j, par (f j)} : Set (Fin n)) := Or.inl rfl
      exact Set.disjoint_left.mp (hf_disj i j hij) h_in_i h_in_j
    rcases exists_trimmed_walk hai hbj w_ij with ⟨a', c, rest, ha'A, hadj_ac, hrest_avoid⟩
    -- Build the 4 K_4 branch sets: `{x}`, `{y}`, `{f i, par (f i)}`, `{z.1 | z ∈ rest.support} ∪ {f j, par (f j)}`
    let V : Fin 4 → Set (Fin n)
      | 0 => {x}
      | 1 => {y}
      | 2 => {f i, par (f i)}
      | 3 => {v : Fin n | (∃ z ∈ rest.support, z.1 = v) ∨ v = f j ∨ v = par (f j)}
    have hfi_adj : (binTree n).Adj (f i) (par (f i)) := by
      have hi1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hf_rb i)).1).2.1
      exact Or.inl ⟨hi1, rfl⟩
    have hfj_adj : (binTree n).Adj (f j) (par (f j)) := by
      have hj1 := (Finset.mem_filter.mp (Finset.mem_filter.mp (hf_rb j)).1).2.1
      exact Or.inl ⟨hj1, rfl⟩
    have hV3_not_xy : ∀ v ∈ V 3, v ≠ x ∧ v ≠ y := by
      intro v hv
      rcases hv with ⟨z, _, rfl⟩ | rfl | rfl
      · exact z.2
      · exact h_mem_sub j
      · exact hp_mem_sub j
    have hV2_V3_disj : Disjoint (V 2) (V 3) := by
      rw [Set.disjoint_left]
      intro v hv2 hv3
      rcases hv3 with ⟨z, hz_supp, rfl⟩ | rfl | rfl
      · exact hrest_avoid z hz_supp hv2
      · exact Set.disjoint_left.mp (hf_disj i j hij) hv2 (Or.inl rfl)
      · exact Set.disjoint_left.mp (hf_disj i j hij) hv2 (Or.inr rfl)
    have hdisj_lt : ∀ α β : Fin 4, α.val < β.val → Disjoint (V α) (V β) := by
      intro α β hlt
      fin_cases α <;> fin_cases β <;> try simp at hlt
      · change Disjoint ({x} : Set (Fin n)) {y}
        rw [Set.disjoint_singleton_left, Set.mem_singleton_iff]
        exact hxy_ne
      · change Disjoint ({x} : Set (Fin n)) {f i, par (f i)}
        rw [Set.disjoint_singleton_left]
        rintro (h1 | h2)
        · exact (h_mem_sub i).1 h1.symm
        · exact (hp_mem_sub i).1 h2.symm
      · change Disjoint ({x} : Set (Fin n)) (V 3)
        rw [Set.disjoint_singleton_left]
        intro hx3
        exact (hV3_not_xy x hx3).1 rfl
      · change Disjoint ({y} : Set (Fin n)) {f i, par (f i)}
        rw [Set.disjoint_singleton_left]
        rintro (h1 | h2)
        · exact (h_mem_sub i).2 h1.symm
        · exact (hp_mem_sub i).2 h2.symm
      · change Disjoint ({y} : Set (Fin n)) (V 3)
        rw [Set.disjoint_singleton_left]
        intro hy3
        exact (hV3_not_xy y hy3).2 rfl
      · exact hV2_V3_disj
    have hdisj : ∀ α β : Fin 4, α ≠ β → Disjoint (V α) (V β) := by
      intro α β hne_αβ
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_αβ) with hlt | hgt
      · exact hdisj_lt α β hlt
      · exact (hdisj_lt β α hgt).symm
    have hne : ∀ α : Fin 4, (V α).Nonempty := by
      intro α
      fin_cases α
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
      · exact ⟨f i, Or.inl rfl⟩
      · exact ⟨f j, Or.inr (Or.inl rfl)⟩
    have hconnV : ∀ α : Fin 4, (H.induce (V α)).Connected := by
      intro α
      fin_cases α
      · refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨x, rfl⟩⟩ }
        have ha : a = ⟨x, rfl⟩ := Subtype.ext a.2
        have hb : b = ⟨x, rfl⟩ := Subtype.ext b.2
        exact ha ▸ hb ▸ SimpleGraph.Reachable.rfl
      · refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨y, rfl⟩⟩ }
        have ha : a = ⟨y, rfl⟩ := Subtype.ext a.2
        have hb : b = ⟨y, rfl⟩ := Subtype.ext b.2
        exact ha ▸ hb ▸ SimpleGraph.Reachable.rfl
      · have h2_fi : f i ∈ V 2 := Or.inl rfl
        have h2_pi : par (f i) ∈ V 2 := Or.inr rfl
        have h_reach_fi : ∀ a : V 2, (H.induce (V 2)).Reachable ⟨f i, h2_fi⟩ a := by
          rintro ⟨v, rfl | rfl⟩
          · exact .rfl
          · have hadj2 : (H.induce (V 2)).Adj ⟨f i, h2_fi⟩ ⟨par (f i), h2_pi⟩ := hT_sub hfi_adj
            exact ⟨.cons hadj2 .nil⟩
        exact { preconnected := fun a b ↦ (h_reach_fi a).symm.trans (h_reach_fi b)
                nonempty := ⟨⟨f i, h2_fi⟩⟩ }
      · have h3_fj : f j ∈ V 3 := Or.inr (Or.inl rfl)
        have h3_pj : par (f j) ∈ V 3 := Or.inr (Or.inr rfl)
        -- Every `z ∈ rest.support` reaches `⟨f j, h3_fj⟩` in `H.induce (V 3)` along `rest.dropUntil z`!
        have h_rest_to_fj : ∀ (z : SubT) (hz : z ∈ rest.support),
            (H.induce (V 3)).Reachable ⟨z.1, Or.inl ⟨z, hz, rfl⟩⟩ ⟨f j, h3_fj⟩ := by
          intro z hz
          let tail := rest.dropUntil z hz
          have htail_sub : ∀ u ∈ tail.support, u ∈ rest.support :=
            fun u hu ↦ SimpleGraph.Walk.support_dropUntil_subset_support rest hz hu
          -- Lift `tail : (binTree.induce SubT).Walk z ⟨f j, ...⟩` into `H.induce (V 3)`
          have lift_walk : ∀ {p q : SubT} (w : ((binTree n).induce SubT).Walk p q),
              (∀ u ∈ w.support, u ∈ rest.support) →
              (hp : p.1 ∈ V 3) → (hq : q.1 ∈ V 3) →
              (H.induce (V 3)).Reachable ⟨p.1, hp⟩ ⟨q.1, hq⟩ := by
            intro p q w
            induction w with
            | nil => intro _ _ _; exact .rfl
            | @cons p mid q hadj_pm w_mq ih =>
              intro hsupp hp hq
              have hmid_in : mid.1 ∈ V 3 :=
                Or.inl ⟨mid, hsupp mid (List.mem_cons_of_mem p w_mq.start_mem_support), rfl⟩
              have hadj_H : (H.induce (V 3)).Adj ⟨p.1, hp⟩ ⟨mid.1, hmid_in⟩ := hT_sub hadj_pm
              exact SimpleGraph.Reachable.trans ⟨.cons hadj_H .nil⟩
                (ih (fun u hu ↦ hsupp u (List.mem_cons_of_mem p hu)) hmid_in hq)
          exact lift_walk tail htail_sub (Or.inl ⟨z, hz, rfl⟩) h3_fj
        have h_reach_fj : ∀ a : V 3, (H.induce (V 3)).Reachable a ⟨f j, h3_fj⟩ := by
          rintro ⟨v, ⟨z, hz, rfl⟩ | rfl | rfl⟩
          · exact h_rest_to_fj z hz
          · exact .rfl
          · have hadj3 : (H.induce (V 3)).Adj ⟨par (f j), h3_pj⟩ ⟨f j, h3_fj⟩ := hT_sub hfj_adj.symm
            exact ⟨.cons hadj3 .nil⟩
        exact { preconnected := fun a b ↦ (h_reach_fj a).trans (h_reach_fj b).symm
                nonempty := ⟨⟨f j, h3_fj⟩⟩ }
    -- Helper: for any `k : Fin 6`, `{f k, par (f k)}` contains a vertex in `R` and a vertex outside `R ∪ {x, y}`
    have h_rb_pair : ∀ k : Fin 6,
        (∃ u ∈ ({f k, par (f k)} : Set (Fin n)), H.Adj u x) ∧
        (∃ v ∈ ({f k, par (f k)} : Set (Fin n)), H.Adj v y) := fun k ↦ by
      have hk_iff := (Finset.mem_filter.mp (Finset.mem_filter.mp (hf_rb k)).1).2.2
      by_cases hfk : f k ∈ R
      · have hpk_not : par (f k) ∉ R := hk_iff.mp hfk
        exact ⟨⟨f k, Or.inl rfl, hR_adj (f k) hfk⟩,
          ⟨par (f k), Or.inr rfl, hB_adj (par (f k)) hpk_not (hp_mem_sub k).1 (hp_mem_sub k).2⟩⟩
      · have hpk_in : par (f k) ∈ R := by
          by_contra hc; exact hfk (hk_iff.mpr hc)
        exact ⟨⟨par (f k), Or.inr rfl, hR_adj (par (f k)) hpk_in⟩,
          ⟨f k, Or.inl rfl, hB_adj (f k) hfk (h_mem_sub k).1 (h_mem_sub k).2⟩⟩
    have hadjV_sym : ∀ α β : Fin 4, α.val < β.val → ∃ u ∈ V α, ∃ v ∈ V β, H.Adj u v := by
      intro α β hlt
      fin_cases α <;> fin_cases β <;> try simp at hlt
      · exact ⟨x, rfl, y, rfl, hxy_adj⟩
      · rcases (h_rb_pair i).1 with ⟨u, hu, hux⟩
        exact ⟨x, rfl, u, hu, hux.symm⟩
      · rcases (h_rb_pair j).1 with ⟨u, hu, hux⟩
        have hu3 : u ∈ V 3 := by
          rcases Set.mem_insert_iff.mp hu with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp h2))
        exact ⟨x, rfl, u, hu3, hux.symm⟩
      · rcases (h_rb_pair i).2 with ⟨v, hv, hvy⟩
        exact ⟨y, rfl, v, hv, hvy.symm⟩
      · rcases (h_rb_pair j).2 with ⟨v, hv, hvy⟩
        have hv3 : v ∈ V 3 := by
          rcases Set.mem_insert_iff.mp hv with h1 | h2
          · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (Set.mem_singleton_iff.mp h2))
        exact ⟨y, rfl, v, hv3, hvy.symm⟩
      · exact ⟨a'.1, ha'A, c.1, Or.inl ⟨c, rest.start_mem_support, rfl⟩, hT_sub hadj_ac⟩
    have hadjV : ∀ α β : Fin 4, α ≠ β → ∃ u ∈ V α, ∃ v ∈ V β, H.Adj u v := by
      intro α β hne_αβ
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne_αβ) with hlt | hgt
      · exact hadjV_sym α β hlt
      · rcases hadjV_sym β α hgt with ⟨u, hu, v, hv, huv⟩
        exact ⟨v, hv, u, hu, huv.symm⟩
    exact no_k4_branch_sets htw V hne hdisj hconnV hadjV
  -- 3) Greedy bound: for any `z : Fin n`, at most `3` vertices `w ∈ rbNodes` satisfy `w = z ∨ par w = z`
  have hhit_le3 : ∀ z : Fin n,
      (rbNodes.filter fun w ↦ w = z ∨ par w = z).card ≤ 3 := fun z ↦ by
    let zCand : Finset ℕ := {z.val, 2 * z.val + 1, 2 * z.val + 2}
    have hz_card : zCand.card ≤ 3 := by
      refine le_trans (Finset.card_insert_le _ _) ?_
      refine Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) ?_) 1
      simp
    have hmaps : Set.MapsTo Fin.val
        ((rbNodes.filter fun w ↦ w = z ∨ par w = z) : Set (Fin n)) (zCand : Set ℕ) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_rb, hwz | hpwz⟩
      · subst hwz; simp [zCand]
      · have hw1 : 1 ≤ w.val := (Finset.mem_filter.mp (Finset.mem_filter.mp hw_rb).1).2.1
        have hv : (w.val - 1) / 2 = z.val := congrArg Fin.val hpwz
        have hc : w.val = 2 * z.val + 1 ∨ w.val = 2 * z.val + 2 := by omega
        rcases hc with h1 | h1 <;> simp [zCand, h1]
    exact le_trans (Finset.card_le_card_of_injOn Fin.val hmaps (fun _ _ _ _ h ↦ Fin.ext h)) hz_card
  have hhit_pair_le6 : ∀ u : Fin n,
      (rbNodes.filter fun w ↦ ¬ Disjoint ({u, par u} : Set (Fin n)) {w, par w}).card ≤ 6 := fun u ↦ by
    have hsub : (rbNodes.filter fun w ↦ ¬ Disjoint ({u, par u} : Set (Fin n)) {w, par w}) ⊆
        (rbNodes.filter fun w ↦ w = u ∨ par w = u) ∪
          (rbNodes.filter fun w ↦ w = par u ∨ par w = par u) := by
      intro w hw
      rcases Finset.mem_filter.mp hw with ⟨hw_rb, hnd⟩
      rw [Set.not_disjoint_iff] at hnd
      rcases hnd with ⟨z, hzu, hzw⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hzu hzw
      simp only [Finset.mem_union, Finset.mem_filter]
      rcases hzu with h1 | h1 <;> rcases hzw with h2 | h2
      · exact Or.inl ⟨hw_rb, Or.inl (h2.symm.trans h1)⟩
      · exact Or.inl ⟨hw_rb, Or.inr (h2.symm.trans h1)⟩
      · exact Or.inr ⟨hw_rb, Or.inl (h2.symm.trans h1)⟩
      · exact Or.inr ⟨hw_rb, Or.inr (h2.symm.trans h1)⟩
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add (hhit_le3 u) (hhit_le3 (par u))))
  have hrb_le30 : rbNodes.card ≤ 30 := by
    by_contra hgt30
    have h31 : 31 ≤ rbNodes.card := by omega
    have build_k : ∀ k : ℕ, k ≤ 6 → ∃ g : Fin k → Fin n,
        (∀ i : Fin k, g i ∈ rbNodes) ∧
        (∀ i j : Fin k, i ≠ j → Disjoint ({g i, par (g i)} : Set (Fin n)) {g j, par (g j)}) := by
      intro k
      induction k with
      | zero => intro _; exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
      | succ k ih =>
        intro hk6
        rcases ih (by omega) with ⟨g, hg_mem, hg_disj⟩
        let bad : Finset (Fin n) :=
          Finset.univ.biUnion fun i : Fin k ↦
            rbNodes.filter fun w ↦ ¬ Disjoint ({g i, par (g i)} : Set (Fin n)) {w, par w}
        have hbad_sub : bad ⊆ rbNodes := by
          intro w hw
          rcases Finset.mem_biUnion.mp hw with ⟨i, _, hi⟩
          exact (Finset.mem_filter.mp hi).1
        have hbad_card : bad.card ≤ 6 * k := by
          calc
            bad.card ≤ ∑ i : Fin k,
                (rbNodes.filter fun w ↦ ¬ Disjoint ({g i, par (g i)} : Set (Fin n)) {w, par w}).card :=
              Finset.card_biUnion_le
            _ ≤ ∑ _ : Fin k, 6 := Finset.sum_le_sum fun i _ ↦ hhit_pair_le6 (g i)
            _ = 6 * k := by simp [mul_comm]
        have hlt_rb : bad.card < rbNodes.card := by omega
        rcases Finset.exists_mem_notMem_of_card_lt_card hlt_rb with ⟨w_new, hw_rb, hw_not_bad⟩
        let g' : Fin (k + 1) → Fin n := Fin.snoc g w_new
        refine ⟨g', ?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simpa [g'] using hw_rb
          · simpa [g'] using hg_mem j
        · intro i j
          have hw_disj : ∀ t : Fin k, Disjoint ({g t, par (g t)} : Set (Fin n)) {w_new, par w_new} := by
            intro t
            by_contra hnd
            apply hw_not_bad
            exact Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, Finset.mem_filter.mpr ⟨hw_rb, hnd⟩⟩
          refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> intro hij
          · exact absurd rfl hij
          · simpa [g'] using (hw_disj j').symm
          · simpa [g'] using hw_disj i'
          · have hij' : i' ≠ j' := fun h ↦ hij (congrArg Fin.castSucc h)
            simpa [g'] using hg_disj i' j' hij'
    exact no_six_disj (build_k 6 le_rfl)
  change crossNodes.card ≤ 36
  omega

/-! ### Section 4: Telescoping Subtree-Size Sum & Counting Contradiction at `h = 400` -/

/-- Ancestor relation in `binTree n`: `u` is reached by iterating `k ↦ (k - 1) / 2` from `z`
(equivalently `(z.val + 1) / 2^t = u.val + 1` for some `t : ℕ`). -/
private def IsBinAnc {n : ℕ} (u z : Fin n) : Prop :=
  ∃ t : ℕ, (z.val + 1) / 2 ^ t = u.val + 1

private theorem isBinAnc_zero {n : ℕ} (z : Fin n) (h0 : 0 < n) :
    IsBinAnc ⟨0, h0⟩ z := by
  refine ⟨Nat.log 2 (z.val + 1), ?_⟩
  dsimp
  set c := 2 ^ Nat.log 2 (z.val + 1)
  have hc1 : 1 ≤ c := Nat.one_le_pow _ 2 (by decide)
  have hle : c ≤ z.val + 1 := Nat.pow_log_le_self 2 (by omega)
  have hlt : z.val + 1 < 2 * c := by
    simpa [c, pow_succ, mul_comm] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z.val + 1)
  have hge1 : 1 ≤ (z.val + 1) / c := Nat.div_pos hle (by omega)
  have hlt2 : (z.val + 1) / c < 2 := by
    by_contra hge2
    have hmul : 2 * c ≤ ((z.val + 1) / c) * c :=
      Nat.mul_le_mul_right c (show 2 ≤ (z.val + 1) / c by omega)
    have hdiv := Nat.div_mul_le_self (z.val + 1) c
    omega
  omega

private theorem isBinAnc_iff_step {n : ℕ} (u z : Fin n) (hz1 : 1 ≤ z.val) :
    IsBinAnc u z ↔ u = z ∨ IsBinAnc u ⟨(z.val - 1) / 2, by omega⟩ := by
  have hdiv2 : (z.val + 1) / 2 = (z.val - 1) / 2 + 1 := by omega
  constructor
  · rintro ⟨t, ht⟩
    rcases t with _ | t'
    · simp only [pow_zero, Nat.div_one] at ht
      exact Or.inl (Fin.ext (by omega))
    · refine Or.inr ⟨t', ?_⟩
      dsimp
      rw [← hdiv2, Nat.div_div_eq_div_mul, ← pow_succ']
      exact ht
  · rintro (rfl | ⟨t', ht'⟩)
    · exact ⟨0, by simp⟩
    · refine ⟨t' + 1, ?_⟩
      dsimp at ht'
      rw [pow_succ', ← Nat.div_div_eq_div_mul, hdiv2]
      exact ht'

private theorem isBinAnc_le {n : ℕ} {u z : Fin n} (h : IsBinAnc u z) : u.val ≤ z.val := by
  rcases h with ⟨t, ht⟩
  have hle : (z.val + 1) / 2 ^ t ≤ z.val + 1 := Nat.div_le_self _ _
  omega

/-- Exact count of descendants of `u` in `Fin (2^h - 1)` is `2^(h - Nat.log 2 (u.val + 1)) - 1`. -/
private theorem card_descendants_binTree {h : ℕ} (hh : 1 ≤ h) (u : Fin (2 ^ h - 1)) :
    haveI : DecidablePred (IsBinAnc u) := Classical.decPred _
    (Finset.univ.filter (IsBinAnc u)).card = 2 ^ (h - Nat.log 2 (u.val + 1)) - 1 := by
  classical
  -- Downward strong induction on `(2^h - 1) - u.val`
  suffices ∀ (rem : ℕ) (u : Fin (2 ^ h - 1)), 2 ^ h - 1 - u.val = rem →
      (Finset.univ.filter (IsBinAnc u)).card = 2 ^ (h - Nat.log 2 (u.val + 1)) - 1 from
    this (2 ^ h - 1 - u.val) u rfl
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro u hrem
    let ℓ := Nat.log 2 (u.val + 1)
    have hu_ge : 2 ^ ℓ ≤ u.val + 1 := Nat.pow_log_le_self 2 (by omega)
    have hu_lt_pow : u.val + 1 < 2 ^ (ℓ + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (u.val + 1)
    have hℓ_lt_h : ℓ < h := by
      by_contra hge
      have hpow : 2 ^ h ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (by omega)
      have := u.isLt
      omega
    by_cases hbot : ℓ = h - 1
    · -- Bottom level: `2 * u.val + 1 ≥ 2^h - 1`, so `u` is its only descendant
      have h2u : 2 ^ h ≤ 2 * (u.val + 1) := by
        have h1 : ℓ + 1 = h := by omega
        calc
          2 ^ h = 2 ^ (ℓ + 1) := by rw [h1]
          _ = 2 * 2 ^ ℓ := by rw [pow_succ, mul_comm]
          _ ≤ 2 * (u.val + 1) := Nat.mul_le_mul_left 2 hu_ge
      have hsingleton : Finset.univ.filter (IsBinAnc u) = {u} := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨t, ht⟩
          rcases t with _ | t'
          · simp only [pow_zero, Nat.div_one] at ht
            exact Fin.ext (by omega)
          · have h2t : 2 ≤ 2 ^ (t' + 1) := by
              calc
                2 = 2 ^ 1 := rfl
                _ ≤ 2 ^ (t' + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            have hmul : (u.val + 1) * 2 ^ (t' + 1) ≤ z.val + 1 := by
              rw [← ht]
              exact Nat.div_mul_le_self (z.val + 1) (2 ^ (t' + 1))
            have hmul2 : 2 * (u.val + 1) ≤ z.val + 1 := by
              calc
                2 * (u.val + 1) = (u.val + 1) * 2 := mul_comm _ _
                _ ≤ (u.val + 1) * 2 ^ (t' + 1) := Nat.mul_le_mul_left _ h2t
                _ ≤ z.val + 1 := hmul
            have := z.isLt
            omega
        · rintro rfl; exact ⟨0, by simp⟩
      rw [hsingleton, Finset.card_singleton]
      have hdiff1 : h - ℓ = 1 := by omega
      rw [hdiff1]; norm_num
    · -- Internal vertex: `ℓ + 1 < h`, so both children `2u + 1` and `2u + 2` lie in `Fin (2^h - 1)`
      have hℓ1_lt : ℓ + 1 < h := by omega
      have h2u2_lt : 2 * u.val + 2 < 2 ^ h - 1 := by
        have hpow_le : 2 ^ (ℓ + 2) ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : 2 * (u.val + 1) + 2 ≤ 2 ^ (ℓ + 2) := by
          have : 2 * (u.val + 1) ≤ 2 * (2 ^ (ℓ + 1) - 1) := Nat.mul_le_mul_left 2 (by omega)
          have hp2 : 2 ^ (ℓ + 2) = 2 * 2 ^ (ℓ + 1) := by rw [pow_succ, mul_comm]
          have hp1_pos : 1 ≤ 2 ^ (ℓ + 1) := Nat.one_le_pow _ 2 (by decide)
          omega
        omega
      let c₁ : Fin (2 ^ h - 1) := ⟨2 * u.val + 1, by omega⟩
      let c₂ : Fin (2 ^ h - 1) := ⟨2 * u.val + 2, h2u2_lt⟩
      have hlog_c₁ : Nat.log 2 (c₁.val + 1) = ℓ + 1 := by
        have hc1_eq : c₁.val + 1 = (u.val + 1) * 2 := by dsimp [c₁]; omega
        rw [hc1_eq]
        exact Nat.log_mul_base (by decide) (by omega)
      have hlog_c₂ : Nat.log 2 (c₂.val + 1) = ℓ + 1 := by
        apply le_antisymm
        · apply Nat.le_of_lt_succ
          apply (Nat.log_lt_iff_lt_pow (by decide) (by dsimp [c₂]; omega)).mpr
          have hp2 : 2 ^ (ℓ + 1 + 1) = 2 * 2 ^ (ℓ + 1) := by rw [pow_succ, mul_comm]
          dsimp [c₂]; omega
        · apply (Nat.le_log_iff_pow_le (by decide) (by dsimp [c₂]; omega)).mpr
          have hp1 : 2 ^ (ℓ + 1) = 2 * 2 ^ ℓ := by rw [pow_succ, mul_comm]
          dsimp [c₂]; omega
      -- Partition `Desc(u) = insert u (Desc(c₁) ∪ Desc(c₂))`
      let D := fun x : Fin (2 ^ h - 1) ↦ Finset.univ.filter (IsBinAnc x)
      have hsplit : D u = insert u (D c₁ ∪ D c₂) := by
        ext z
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
        constructor
        · rintro ⟨t, ht⟩
          rcases t with _ | t'
          · simp only [pow_zero, Nat.div_one] at ht
            exact Or.inl (Fin.ext (by omega))
          · right
            -- Look at the top step before `u`: `q := (z.val + 1) / 2^t'`, so `q / 2 = u.val + 1`!
            let q := (z.val + 1) / 2 ^ t'
            have hq_div : q / 2 = u.val + 1 := by
              dsimp [q]
              rw [Nat.div_div_eq_div_mul, ← pow_succ]
              exact ht
            have hq_cases : q = 2 * (u.val + 1) ∨ q = 2 * (u.val + 1) + 1 := by omega
            rcases hq_cases with hq1 | hq2
            · exact Or.inl ⟨t', by dsimp [c₁]; omega⟩
            · exact Or.inr ⟨t', by dsimp [c₂]; omega⟩
        · rintro (rfl | ⟨t', ht'⟩ | ⟨t', ht'⟩)
          · exact ⟨0, by simp⟩
          · refine ⟨t' + 1, ?_⟩
            rw [pow_succ, ← Nat.div_div_eq_div_mul, ht']
            dsimp [c₁]; omega
          · refine ⟨t' + 1, ?_⟩
            rw [pow_succ, ← Nat.div_div_eq_div_mul, ht']
            dsimp [c₂]; omega
      have hu_not : u ∉ D c₁ ∪ D c₂ := by
        simp only [D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
        · have := isBinAnc_le h1; dsimp [c₁] at this; omega
        · have := isBinAnc_le h2; dsimp [c₂] at this; omega
      have hc12_disj : Disjoint (D c₁) (D c₂) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases (Finset.mem_filter.mp hz1).2 with ⟨t₁, ht₁⟩
        rcases (Finset.mem_filter.mp hz2).2 with ⟨t₂, ht₂⟩
        -- Both `(z+1)/2^t₁ = c₁+1` and `(z+1)/2^t₂ = c₂+1`; since `log_2(c₁+1) = log_2(c₂+1) = ℓ+1`, `t₁ = t₂`!
        have hlt_t1 : t₁ ≤ t₂ := by
          by_contra hgt
          have h1 : 1 ≤ t₁ - t₂ := by omega
          have hdiv : (c₂.val + 1) / 2 ^ (t₁ - t₂) = c₁.val + 1 := by
            rw [← ht₂, Nat.div_div_eq_div_mul, ← pow_add, show t₂ + (t₁ - t₂) = t₁ by omega, ht₁]
          have h2 : 2 ≤ 2 ^ (t₁ - t₂) := by
            calc 2 = 2 ^ 1 := rfl
              _ ≤ 2 ^ (t₁ - t₂) := Nat.pow_le_pow_right (by decide) h1
          have hle : (c₁.val + 1) * 2 ≤ c₂.val + 1 := by
            calc (c₁.val + 1) * 2 ≤ (c₁.val + 1) * 2 ^ (t₁ - t₂) := Nat.mul_le_mul_left _ h2
              _ ≤ c₂.val + 1 := by rw [← hdiv]; exact Nat.div_mul_le_self _ _
          dsimp [c₁, c₂] at hle; omega
        have hlt_t2 : t₂ ≤ t₁ := by
          by_contra hgt
          have h1 : 1 ≤ t₂ - t₁ := by omega
          have hdiv : (c₁.val + 1) / 2 ^ (t₂ - t₁) = c₂.val + 1 := by
            rw [← ht₁, Nat.div_div_eq_div_mul, ← pow_add, show t₁ + (t₂ - t₁) = t₂ by omega, ht₂]
          have hle : c₂.val + 1 ≤ c₁.val + 1 := by rw [← hdiv]; exact Nat.div_le_self _ _
          dsimp [c₁, c₂] at hle; omega
        have ht_eq : t₁ = t₂ := by omega
        rw [ht_eq, ht₂] at ht₁
        dsimp [c₁, c₂] at ht₁; omega
      have hcard_c₁ := ih (2 ^ h - 1 - c₁.val) (by dsimp [c₁]; omega) c₁ rfl
      have hcard_c₂ := ih (2 ^ h - 1 - c₂.val) (by dsimp [c₂]; omega) c₂ rfl
      change (D u).card = 2 ^ (h - ℓ) - 1
      rw [hsplit, Finset.card_insert_of_notMem hu_not, Finset.card_union_of_disjoint hc12_disj]
      change ((Finset.univ.filter (IsBinAnc c₁)).card + (Finset.univ.filter (IsBinAnc c₂)).card) + 1 =
        2 ^ (h - ℓ) - 1
      rw [hcard_c₁, hcard_c₂, hlog_c₁, hlog_c₂]
      have hpow_step : 2 ^ (h - ℓ) = 2 * 2 ^ (h - (ℓ + 1)) := by
        have heq_exp : h - ℓ = (h - (ℓ + 1)) + 1 := by omega
        rw [heq_exp, pow_succ, mul_comm]
      have hp_pos : 1 ≤ 2 ^ (h - (ℓ + 1)) := Nat.one_le_pow _ 2 (by decide)
      omega

/-- Telescoping identity (Alecu–Lozin Lemma 1): for any `R : Finset (Fin (2^h - 1))`, `(R.card : ℤ)`
lies in the range of signed sums of at most `|crossNodes|` numbers from `{2^d - 1 | 1 ≤ d ≤ h}`. -/
private def signedSumRep (h : ℕ) (cfg : Bool × (Fin 36 → Fin 3 × Fin h)) : ℤ :=
  (if cfg.1 then ((2 : ℤ) ^ h - 1) else 0) +
    ∑ j : Fin 36,
      (match (cfg.2 j).1 with
        | 0 => (0 : ℤ)
        | 1 => 1
        | _ => -1) * ((2 : ℤ) ^ (h - (cfg.2 j).2.val) - 1)

private theorem card_R_mem_range_signedSumRep {h : ℕ} (hh : 3 ≤ h)
    (R : Finset (Fin (2 ^ h - 1)))
    (hcross_le :
      (Finset.univ.filter fun u : Fin (2 ^ h - 1) ↦
        1 ≤ u.val ∧ ((u ∈ R) ↔ (⟨(u.val - 1) / 2, by
          have := u.isLt; omega⟩ : Fin (2 ^ h - 1)) ∉ R)).card ≤ 36) :
    (R.card : ℤ) ∈ Set.range (signedSumRep h) := by
  classical
  let n := 2 ^ h - 1
  have hn_pos : 0 < n := by
    have : 8 ≤ 2 ^ h := by
      calc 8 = 2 ^ 3 := rfl
        _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh
    omega
  let indR : Fin n → ℤ := fun v ↦ if v ∈ R then 1 else 0
  let par : Fin n → Fin n := fun u ↦ ⟨(u.val - 1) / 2, by have := u.isLt; omega⟩
  let diffR : Fin n → ℤ := fun u ↦ if 1 ≤ u.val then indR u - indR (par u) else indR u
  -- 1) Pointwise telescoping along ancestors: `indR z = ∑ u ∈ Anc(z), diffR u`
  have htelescope : ∀ z : Fin n,
      indR z = ∑ u ∈ Finset.univ.filter (fun u ↦ IsBinAnc u z), diffR u := by
    intro z
    suffices ∀ m : ℕ, ∀ z : Fin n, z.val = m →
        indR z = ∑ u ∈ Finset.univ.filter (fun u ↦ IsBinAnc u z), diffR u from
      this z.val z rfl
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro z hzm
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hanc0 : Finset.univ.filter (fun u : Fin n ↦ IsBinAnc u z) = {z} := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          constructor
          · intro hu; have := isBinAnc_le hu; exact Fin.ext (by omega)
          · rintro rfl; exact ⟨0, by simp⟩
        rw [hanc0, Finset.sum_singleton]
        simp [diffR, hzm]
      · have hz1 : 1 ≤ z.val := by omega
        have hp_lt : (par z).val < m := by dsimp [par]; omega
        have hanc_split : Finset.univ.filter (fun u : Fin n ↦ IsBinAnc u z) =
            insert z (Finset.univ.filter (fun u : Fin n ↦ IsBinAnc u (par z))) := by
          ext u
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          rw [isBinAnc_iff_step u z hz1]
        have hz_not_anc : z ∉ Finset.univ.filter (fun u : Fin n ↦ IsBinAnc u (par z)) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          intro hanc
          have := isBinAnc_le hanc
          omega
        rw [hanc_split, Finset.sum_insert hz_not_anc, ← ih (par z).val hp_lt (par z) rfl]
        simp [diffR, hz1]
  -- 2) Sum over `z : Fin n` and swap finite sums
  have hsum_R : (R.card : ℤ) = ∑ z : Fin n, indR z := by
    simp only [indR, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hswap : (R.card : ℤ) =
      ∑ u : Fin n, diffR u * ((Finset.univ.filter (IsBinAnc u)).card : ℤ) := by
    rw [hsum_R]
    calc
      ∑ z : Fin n, indR z
          = ∑ z : Fin n, ∑ u : Fin n, if IsBinAnc u z then diffR u else 0 := by
            refine Finset.sum_congr rfl fun z _ ↦ ?_
            rw [htelescope z, Finset.sum_filter]
      _ = ∑ u : Fin n, ∑ z : Fin n, if IsBinAnc u z then diffR u else 0 := Finset.sum_comm
      _ = ∑ u : Fin n, diffR u * ((Finset.univ.filter (IsBinAnc u)).card : ℤ) := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [← Finset.sum_filter]
            simp [mul_comm]
  -- 3) Separate `u = 0` and vanish off `crossNodes`
  let r0 : Fin n := ⟨0, hn_pos⟩
  let crossNodes : Finset (Fin n) :=
    Finset.univ.filter fun u : Fin n ↦ 1 ≤ u.val ∧ ((u ∈ R) ↔ par u ∉ R)
  have hr0_not_cross : r0 ∉ crossNodes := by simp [crossNodes, r0]
  have hdesc_r0 : (Finset.univ.filter (IsBinAnc r0)).card = n := by
    have hall : Finset.univ.filter (IsBinAnc r0) = Finset.univ := by
      ext z; simp [r0, isBinAnc_zero z hn_pos]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  have hsplit0 : (R.card : ℤ) =
      indR r0 * (n : ℤ) +
        ∑ u ∈ crossNodes, diffR u * ((Finset.univ.filter (IsBinAnc u)).card : ℤ) := by
    rw [hswap, ← Finset.add_sum_erase _ _ (Finset.mem_univ r0)]
    have h0_term : diffR r0 * ((Finset.univ.filter (IsBinAnc r0)).card : ℤ) = indR r0 * (n : ℤ) := by
      rw [hdesc_r0]; simp [diffR, r0]
    rw [h0_term]
    congr 1
    have hsub_cr : crossNodes ⊆ Finset.univ.erase r0 := by
      intro u hu
      exact Finset.mem_erase.mpr ⟨fun heq ↦ hr0_not_cross (heq ▸ hu), Finset.mem_univ u⟩
    symm
    refine Finset.sum_subset hsub_cr fun u hu_er hu_not_cr ↦ ?_
    have hu_ne0 : u ≠ r0 := (Finset.mem_erase.mp hu_er).1
    have hu1 : 1 ≤ u.val := by
      by_contra h0; have : u.val = 0 := by omega
      exact hu_ne0 (Fin.ext this)
    have hsame : (u ∈ R) ↔ (par u ∈ R) := by
      simp only [crossNodes, Finset.mem_filter, Finset.mem_univ, true_and, hu1] at hu_not_cr
      tauto
    have hdiff0 : diffR u = 0 := by
      dsimp [diffR, indR]
      rw [if_pos hu1]
      by_cases huR : u ∈ R
      · simp [huR, hsame.mp huR]
      · have hpR : par u ∉ R := fun hp ↦ huR (hsame.mpr hp)
        simp [huR, hpR]
    rw [hdiff0, zero_mul]
  -- 4) Embed `crossNodes` (`card ≤ 36`) into `Fin 36` via `Finset.equivFin`
  let k := crossNodes.card
  have hk36 : k ≤ 36 := hcross_le
  let eCr : Fin k ≃ crossNodes := (crossNodes.equivFin).symm
  have hlog_lt : ∀ u : Fin n, Nat.log 2 (u.val + 1) < h := fun u ↦ by
    by_contra hge
    have hp : 2 ^ h ≤ 2 ^ Nat.log 2 (u.val + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hle := Nat.pow_log_le_self 2 (show u.val + 1 ≠ 0 by omega)
    have := u.isLt
    omega
  let f : Fin 36 → Fin 3 × Fin h := fun j ↦
    if hj : j.val < k then
      let u := (eCr ⟨j.val, hj⟩).1
      let sgn : Fin 3 := if u ∈ R then 1 else 2
      (sgn, ⟨Nat.log 2 (u.val + 1), hlog_lt u⟩)
    else
      (0, ⟨0, by omega⟩)
  refine ⟨(decide (r0 ∈ R), f), ?_⟩
  dsimp [signedSumRep]
  have hb0_eq : (if decide (r0 ∈ R) = true then ((2 : ℤ) ^ h - 1) else 0) = indR r0 * (n : ℤ) := by
    have hn_cast : (n : ℤ) = (2 : ℤ) ^ h - 1 := by
      dsimp [n]
      have hp1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by decide)
      rw [Nat.cast_sub hp1]
      push_cast
      rfl
    rw [hn_cast]
    by_cases hr : r0 ∈ R <;> simp [indR, hr]
  rw [hb0_eq, hsplit0]
  congr 1
  -- Split `∑ j : Fin 36` into `j.val < k` and `j.val ≥ k`
  have hsum_36 :
      (∑ j : Fin 36,
        (match (f j).1 with | 0 => (0 : ℤ) | 1 => 1 | _ => -1) *
          ((2 : ℤ) ^ (h - (f j).2.val) - 1)) =
      ∑ i : Fin k,
        diffR (eCr i).1 * ((Finset.univ.filter (IsBinAnc (eCr i).1)).card : ℤ) := by
    let term36 : Fin 36 → ℤ := fun j ↦
      (match (f j).1 with | 0 => (0 : ℤ) | 1 => 1 | _ => -1) *
        ((2 : ℤ) ^ (h - (f j).2.val) - 1)
    let embK : Fin k ↪ Fin 36 :=
      ⟨fun i ↦ ⟨i.val, by omega⟩, fun a b hab ↦ Fin.ext (by
        have := congrArg Fin.val hab; dsimp at this; exact this)⟩
    have hembK : ∀ i : Fin k, embK i = ⟨i.val, by omega⟩ := fun _ ↦ rfl
    have hsupp : ∀ j : Fin 36, j ∉ Finset.univ.map embK → term36 j = 0 := by
      intro j hj_not
      have hj_ge : ¬ j.val < k := by
        intro hlt
        exact hj_not (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
      dsimp [term36, f]
      rw [dif_neg hj_ge]
      simp
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map embK)) (fun j _ hj ↦ hsupp j hj),
      Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [term36]
    rw [hembK i]
    dsimp [f]
    rw [dif_pos i.isLt]
    dsimp
    set u := (eCr i).1
    have hu_cr : u ∈ crossNodes := (eCr i).2
    rcases (Finset.mem_filter.mp hu_cr).2 with ⟨hu1, hu_iff⟩
    have hcard_u := card_descendants_binTree (by omega : 1 ≤ h) u
    have hpow_pos : 1 ≤ 2 ^ (h - Nat.log 2 (u.val + 1)) := Nat.one_le_pow _ 2 (by decide)
    have hcast_u : ((Finset.univ.filter (IsBinAnc u)).card : ℤ) =
        (2 : ℤ) ^ (h - Nat.log 2 (u.val + 1)) - 1 := by
      rw [hcard_u, Nat.cast_sub hpow_pos]
      push_cast
      rfl
    rw [hcast_u]
    refine congrArg (· * ((2 : ℤ) ^ (h - Nat.log 2 (u.val + 1)) - 1)) ?_
    dsimp [diffR, indR]
    rw [if_pos hu1]
    by_cases huR : u ∈ R
    · have hpR : par u ∉ R := hu_iff.mp huR
      simp [huR, hpR]
    · have hpR : par u ∈ R := by by_contra hc; exact huR (hu_iff.mpr hc)
      simp [huR, hpR]
  rw [hsum_36]
  -- Bijection `eCr : Fin k ≃ crossNodes` preserves sum
  rw [← Finset.sum_attach crossNodes, ← Finset.univ_eq_attach]
  exact Fintype.sum_equiv eCr _ _ fun _ ↦ rfl

/-! ### Section 5: Final Disproof Theorem (`¬ AlecuLozinQuestion1`) -/

/-- Parameterized counting disproof at height `h ≥ 3` whenever `2 * (3 * h)^36 + 5 ≤ 2^h`.
Keeping `h : ℕ` abstract prevents kernel/elaborator WHNF unfolding of `2^400` inside `Fin n`. -/
private theorem not_question1_of_height {h : ℕ} (hh3 : 3 ≤ h)
    (hbound : 2 * (3 * h) ^ 36 + 5 ≤ 2 ^ h) : ¬ AlecuLozinQuestion1 := by
  classical
  intro hQ1
  let n : ℕ := 2 ^ h - 1
  have h8 : 8 ≤ 2 ^ h := by
    calc 8 = 2 ^ 3 := rfl
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by decide) hh3
  have hn4 : 4 ≤ n := by dsimp [n]; omega
  have hn1 : 1 ≤ n := by omega
  let T : SimpleGraph (Fin n) := binTree n
  have hT_tree : T.IsTree := isTree_binTree hn1
  -- Image of `signedSumRep h` in `ℤ` has cardinality `< n - 3`
  let repSet : Finset ℤ := Finset.univ.image (signedSumRep h)
  have hrep_card : repSet.card < n - 3 := by
    have hdom_card : Fintype.card (Bool × (Fin 36 → Fin 3 × Fin h)) = 2 * (3 * h) ^ 36 := by
      simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    have hle_dom : repSet.card ≤ 2 * (3 * h) ^ 36 := by
      rw [← hdom_card]
      exact le_trans Finset.card_image_le (by simp)
    have hlt_n3 : 2 * (3 * h) ^ 36 < n - 3 := by
      dsimp [n]
      omega
    exact lt_of_le_of_lt hle_dom hlt_n3
  -- Consider the `n - 3` integers `{1, 2, ..., n - 3}` inside `ℤ`
  let targets : Finset ℤ := (Finset.Icc 1 (n - 3)).map ⟨Nat.cast, Nat.cast_injective⟩
  have htargets_card : targets.card = n - 3 := by
    rw [Finset.card_map, Nat.card_Icc]
    omega
  have hlt_targets : (targets ∩ repSet).card < targets.card := by
    calc
      (targets ∩ repSet).card ≤ repSet.card := Finset.card_le_card Finset.inter_subset_right
      _ < n - 3 := hrep_card
      _ = targets.card := htargets_card.symm
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt_targets with ⟨aZ, haZ_mem, haZ_not⟩
  have haZ_not_rep : aZ ∉ repSet := fun h_in ↦ haZ_not (Finset.mem_inter.mpr ⟨haZ_mem, h_in⟩)
  rcases Finset.mem_map.mp haZ_mem with ⟨a, ha_icc, rfl⟩
  rcases Finset.mem_Icc.mp ha_icc with ⟨ha1, ha_hi⟩
  have han3 : a + 3 ≤ n := by omega
  -- Apply `AlecuLozinQuestion1` to `T` and `C := doubleStar n a ha1`
  let C : SimpleGraph (Fin n) := doubleStar n a ha1
  have hC_cat : IsCaterpillar C := isCaterpillar_doubleStar ha1 han3
  rcases hQ1 n hn1 T C hT_tree hC_cat with ⟨φ, htw_glue⟩
  -- Pull `gluing T C φ` back along `φ : Fin n ≃ Fin n` so `T` stays in standard coordinates!
  let H : SimpleGraph (Fin n) := (gluing T C φ).comap φ
  have htw_H : HasTreewidthLeTwo H := by
    rcases htw_glue with ⟨m, hm1, Td, bag, hTd, hcard, hcov, hedge, hconn⟩
    refine ⟨m, hm1, Td, fun i ↦ (bag i).map φ.symm.toEmbedding, hTd, ?_, ?_, ?_, ?_⟩
    · intro i; rw [Finset.card_map]; exact hcard i
    · intro v
      rcases hcov (φ v) with ⟨i, hi⟩
      refine ⟨i, Finset.mem_map.mpr ⟨φ v, hi, by simp⟩⟩
    · intro u v huv
      rcases hedge (φ u) (φ v) huv with ⟨i, hui, hvi⟩
      exact ⟨i, Finset.mem_map.mpr ⟨φ u, hui, by simp⟩, Finset.mem_map.mpr ⟨φ v, hvi, by simp⟩⟩
    · intro v
      have hset_eq : {i : Fin m | v ∈ (bag i).map φ.symm.toEmbedding} = {i : Fin m | φ v ∈ bag i} := by
        ext i
        dsimp
        simp only [Finset.mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨w, hw, hsym⟩
          have hwv : w = φ v := by simpa using congrArg φ hsym
          exact hwv ▸ hw
        · intro hφv
          exact ⟨φ v, hφv, φ.symm_apply_apply v⟩
      rw [hset_eq]
      exact hconn (φ v)
  have hT_le_H : binTree n ≤ H := by
    intro u v huv
    change (T.comap φ.symm ⊔ C).Adj (φ u) (φ v)
    exact Or.inl (by simpa [T] using huv)
  have hC_in_H : ∀ u v : Fin n, C.Adj (φ u) (φ v) → H.Adj u v := by
    intro u v huv
    exact Or.inr huv
  let x : Fin n := φ.symm ⟨0, by omega⟩
  let y : Fin n := φ.symm ⟨1, by omega⟩
  have hφx : φ x = ⟨0, by omega⟩ := φ.apply_symm_apply _
  have hφy : φ y = ⟨1, by omega⟩ := φ.apply_symm_apply _
  have hxy_adj : H.Adj x y := by
    apply hC_in_H
    rw [hφx, hφy]
    exact Or.inr ⟨by dsimp; omega, by dsimp; rw [if_pos (by omega)]⟩
  let L₁ : Finset (Fin n) := Finset.univ.filter fun w : Fin n ↦ 2 ≤ w.val ∧ w.val < 2 + a
  have hL₁_card : L₁.card = a := by
    let embL₁ : Fin a ↪ Fin n :=
      ⟨fun i ↦ ⟨2 + i.val, by omega⟩, fun p q hpq ↦ Fin.ext (by
        have := congrArg Fin.val hpq; dsimp at this; omega)⟩
    have hembL₁ : ∀ i : Fin a, (embL₁ i).val = 2 + i.val := fun _ ↦ rfl
    have hL₁_eq : L₁ = Finset.univ.map embL₁ := by
      ext w
      simp only [L₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨w.val - 2, by omega⟩, Fin.ext (by rw [hembL₁]; dsimp; omega)⟩
      · rintro ⟨i, rfl⟩
        rw [hembL₁]; omega
    rw [hL₁_eq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  let R : Finset (Fin n) := L₁.map φ.symm.toEmbedding
  have hR_card : R.card = a := by rw [Finset.card_map, hL₁_card]
  have hxR : x ∉ R := by
    simp only [R, L₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, not_exists, not_and]
    intro w hw1 hwx
    have : w = ⟨0, by omega⟩ := φ.symm.injective hwx
    have hv := congrArg Fin.val this; dsimp at hv; have := hw1.1; omega
  have hyR : y ∉ R := by
    simp only [R, L₁, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply, not_exists, not_and]
    intro w hw1 hwy
    have : w = ⟨1, by omega⟩ := φ.symm.injective hwy
    have hv := congrArg Fin.val this; dsimp at hv; have := hw1.1; omega
  have hR_adj : ∀ u ∈ R, H.Adj u x := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨w, hwL₁, rfl⟩
    rcases (Finset.mem_filter.mp hwL₁).2 with ⟨hw2, hwa⟩
    apply hC_in_H
    simp only [Equiv.toEmbedding_apply, Equiv.apply_symm_apply, hφx]
    exact Or.inl ⟨by omega, by dsimp; rw [if_pos hwa]⟩
  have hB_adj : ∀ v : Fin n, v ∉ R → v ≠ x → v ≠ y → H.Adj v y := by
    intro v hvR hvx hvy
    have hφv_ne0 : (φ v).val ≠ 0 := fun h0 ↦ hvx (by
      apply φ.injective; rw [hφx]; exact Fin.ext h0)
    have hφv_ne1 : (φ v).val ≠ 1 := fun h1 ↦ hvy (by
      apply φ.injective; rw [hφy]; exact Fin.ext h1)
    have hφv_ge : 2 + a ≤ (φ v).val := by
      by_contra hlt
      apply hvR
      refine Finset.mem_map.mpr ⟨φ v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, by omega⟩, ?_⟩
      · omega
      · exact φ.symm_apply_apply v
    apply hC_in_H
    rw [hφy]
    exact Or.inl ⟨by omega, by dsimp; rw [if_neg (by omega)]⟩
  have hcross36 := card_crossNodes_le_36 hn4 htw_H hT_le_H hxy_adj R hxR hyR hR_adj hB_adj
  have hmem_range := card_R_mem_range_signedSumRep hh3 R hcross36
  rw [hR_card] at hmem_range
  rcases hmem_range with ⟨cfg, hcfg⟩
  exact haZ_not_rep (Finset.mem_image.mpr ⟨cfg, Finset.mem_univ cfg, hcfg⟩)

/-- Negative resolution of Alecu et al. (2024), Section 5, Question 1:
it is NOT always possible to glue an `n`-vertex tree and an `n`-vertex caterpillar to a graph
of treewidth at most `2` (already failing when `T` is a perfect binary tree and `C` is a double star). -/
public theorem alecu_lozin_question_1_false : ¬ AlecuLozinQuestion1 := by
  apply not_question1_of_height (h := 400) (by decide)
  have h1200_le : 3 * 400 ≤ 2 ^ 11 := by decide
  have hpow36 : (3 * 400) ^ 36 ≤ (2 ^ 11) ^ 36 := Nat.pow_le_pow_left h1200_le 36
  have h5_base : 5 ≤ (2 ^ 11) ^ 1 := by decide
  have h5_pow : 5 ≤ (2 ^ 11) ^ 36 :=
    le_trans h5_base (@Nat.pow_le_pow_right (2 ^ 11) (by decide) 1 36 (by decide))
  calc
    2 * (3 * 400) ^ 36 + 5 ≤ 2 * (2 ^ 11) ^ 36 + 5 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 hpow36) 5
    _ ≤ 2 * (2 ^ 11) ^ 36 + (2 ^ 11) ^ 36 := Nat.add_le_add_left h5_pow _
    _ = (2 + 1) * (2 ^ 11) ^ 36 := (Nat.succ_mul 2 _).symm
    _ ≤ 2 ^ 2 * (2 ^ 11) ^ 36 := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ 2 * 2 ^ (11 * 36) := by rw [← pow_mul]
    _ = 2 ^ (2 + 11 * 36) := (pow_add 2 2 (11 * 36)).symm
    _ ≤ 2 ^ 400 := @Nat.pow_le_pow_right 2 (by decide) (2 + 11 * 36) 400 (by decide)

end AlecuLozin
