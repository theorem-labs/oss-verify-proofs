(*            (shared C5               , rules                ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* unit-d            (ASan deflate() G2, the gzip RECORD path): image-free kit lemmas the record walks share, closed (no
   Section), so every walk file cites them with its own Section's facts:
   - the record's hull [G, G + 72) apart from each of deflate()'s regions of at least 9 bytes, from
     DeflApiF6a.gzx_apartA's per-cell facts (no gap between the eight cells holds 9 bytes);
   - the flags byte as the code computes it (U: D6U/Defl6x_1.gzx_flags_mach), and its model (deflate_gzip_header_g's);
   - the low byte of a time / length field (U: Defl6x_1.land255_mod and the shift forms). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel DSLayout ZSLayout SymAux.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflApiF6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(* a range disjoint from a franges list misses each of its ranges *)
Lemma disj_linD : forall (F : franges) a n b k, disj_franges F a n -> In (b, k) F -> 0 < n -> 0 < k ->
  a + n <= b \/ b + k <= a.
Proof using .
  intros F a n b k H Hin Hn Hk. destruct (Z_le_gt_dec (a + n) b) as [L1|L1]; [left; exact L1|].
  destruct (Z_le_gt_dec (b + k) a) as [L2|L2]; [right; exact L2|]. exfalso.
  apply (H (Z.max a b)); [lia|]. clear H. induction F as [|[lo len] F IH]; [destruct Hin|].
  destruct Hin as [Hin|Hin]; cbn [in_franges]; [injection Hin as -> ->; left; lia | right; exact (IH Hin)].
Qed.

Lemma disj_sub1D : forall (F : franges) b k a n, In (b, k) F -> disj_franges F a n -> disj_franges [(b, k)] a n.
Proof using .
  intros F b k a n Hin H x Hx Hb. apply (H x Hx). destruct Hb as [Hb|[]]. clear H Hx.
  induction F as [|[lo len] F IH]; [destruct Hin|].
  destruct Hin as [Hin|Hin]; cbn [in_franges]; [injection Hin as -> ->; left; exact Hb | right; exact (IH Hin)].
Qed.

(* the record's hull [G, G + 72) misses a range of at least 9 bytes the eight cells miss *)
Lemma gz_hullG : forall G b k, 9 <= k ->
  (forall o w, In (o, w) gzx_rcellsA -> disj_franges [(b, k)] (G + o) w) -> G + 72 <= b \/ b + k <= G.
Proof using .
  intros G b k Hk H.
  assert (LL : forall o w, In (o, w) gzx_rcellsA -> G + o + w <= b \/ b + k <= G + o).
  { intros o w Hin. pose proof (H o w Hin) as D.
    assert (Hw : 0 < w)
      by (cbn in Hin; repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- <-; lia|]); destruct Hin).
    exact (disj_linD _ _ _ _ _ D ltac:(cbn; tauto) Hw ltac:(lia)). }
  pose proof (LL 0 4 ltac:(cbn; tauto)). pose proof (LL 8 8 ltac:(cbn; tauto)). pose proof (LL 20 4 ltac:(cbn; tauto)).
  pose proof (LL 24 8 ltac:(cbn; tauto)). pose proof (LL 32 4 ltac:(cbn; tauto)). pose proof (LL 40 8 ltac:(cbn; tauto)).
  pose proof (LL 56 8 ltac:(cbn; tauto)). pose proof (LL 68 4 ltac:(cbn; tauto)). lia.
Qed.

Section Hull.
Variables (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (sp K : Z) (L : ABase.alayout)
          (G E N C : Z) (h : gz_header).
Hypothesis HGA : gzx_apartA S p zp ds sp K L G E N C h.

Lemma gz_hull_regG : forall b k, 9 <= k -> In (b, k) (gzx_regionsA S p zp ds sp K L) -> G + 72 <= b \/ b + k <= G.
Proof using HGA.
  intros b k Hk Hin. pose proof HGA as (AG & _). apply gz_hullG; [exact Hk|].
  intros o w Ho. exact (disj_sub1D _ _ _ _ _ Hin (AG o w Ho)).
Qed.

Lemma DGS_lG : G + 72 <= S \/ S + 5968 <= G.
Proof using HGA. apply (gz_hull_regG S 5968); [lia | unfold gzx_regionsA, ds6a_SIZE; cbn; tauto]. Qed.
Lemma DGZ_lG : G + 72 <= p_strm p \/ p_strm p + 112 <= G.
Proof using HGA. apply (gz_hull_regG (p_strm p) 112); [lia | unfold gzx_regionsA, zsl_SIZE; cbn; tauto]. Qed.
Lemma DGF_lG : 9 <= K -> G + 72 <= sp - K \/ sp - K + K <= G.
Proof using HGA. intros HK. apply (gz_hull_regG (sp - K) K); [lia | unfold gzx_regionsA; cbn; tauto]. Qed.
Lemma DGP_lG : 9 <= ds_lit_bufsize ds * 4 ->
  G + 72 <= p_pending_buf p \/ p_pending_buf p + ds_lit_bufsize ds * 4 <= G.
Proof using HGA. intros H9. apply gz_hull_regG; [exact H9 | unfold gzx_regionsA; cbn; tauto]. Qed.
End Hull.

(** * The flags byte (DeflateGz.deflate_gzip_header_g's), and as the code computes it *)
Definition gzr_flags (h : gz_header) : Z :=
  (if negb (gzh_text h =? 0) then 1 else 0) + (if negb (gzh_hcrc h =? 0) then 2 else 0)
  + (match gzh_extra h with Some _ => 4 | None => 0 end)
  + (match gzh_name h with Some _ => 8 | None => 0 end)
  + (match gzh_comment h with Some _ => 16 | None => 0 end).

(* snez of a loaded int (lw sign-extends) (U: Defl6x_1.snez32) *)
Lemma snez32A : forall v x, x = v mod 2 ^ 32 -> -2 ^ 31 <= v < 2 ^ 31 -> (0 <? szwrap 32 x mod 2 ^ 64) = negb (v =? 0).
Proof using .
  intros v x -> Hv. unfold szwrap. change (32 - 1) with 31.
  destruct (Z.ltb_spec 0 (((v mod 2 ^ 32 + 2 ^ 31) mod 2 ^ 32 - 2 ^ 31) mod 2 ^ 64)) as [H|H];
    destruct (Z.eqb_spec v 0) as [Ev|Ev]; cbn [negb]; try reflexivity; exfalso;
    revert H; Z.div_mod_to_equations; lia.
Qed.

(* a pointer field is nonzero exactly when the record has the buffer *)
Lemma gzx_buf_nzA : forall o E0 n m, gzx_bufA o E0 n m -> 0 <= E0 ->
  (0 <? E0) = match o with Some _ => true | None => false end.
Proof using . intros [l|] E0 n m H HE; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst E0; reflexivity]. Qed.

Lemma gzx_str_nzA : forall o P m, gzx_strA o P m -> 0 <= P ->
  (0 <? P) = match o with Some _ => true | None => false end.
Proof using . intros [l|] P m H HP0; cbn in H; [destruct H as (H & _); apply Z.ltb_lt; lia | subst P; reflexivity]. Qed.

Lemma gzx_flags_machA : forall h E0 N0 C0 hc tx,
  hc = gzh_hcrc h mod 2 ^ 32 -> -2 ^ 31 <= gzh_hcrc h < 2 ^ 31 ->
  tx = gzh_text h mod 2 ^ 32 -> -2 ^ 31 <= gzh_text h < 2 ^ 31 ->
  (0 <? E0) = match gzh_extra h with Some _ => true | None => false end ->
  (0 <? N0) = match gzh_name h with Some _ => true | None => false end ->
  (0 <? C0) = match gzh_comment h with Some _ => true | None => false end ->
  gzr_flags h mod 2 ^ 8 =
  Z.lor (Z.lor (Z.lor ((if 0 <? szwrap 32 hc mod 2 ^ 64 then 1 else 0) * 2 ^ 1)
                      (if 0 <? szwrap 32 tx mod 2 ^ 64 then 1 else 0))
               (Z.lor ((if 0 <? E0 then 1 else 0) * 2 ^ 2) ((if 0 <? N0 then 1 else 0) * 2 ^ 3)))
        ((if 0 <? C0 then 1 else 0) * 2 ^ 4) mod 2 ^ 8.
Proof using .
  intros h E0 N0 C0 hc tx H1 R1 H2 R2 HE HN HC.
  rewrite (snez32A _ _ H1 R1), (snez32A _ _ H2 R2), HE, HN, HC. unfold gzr_flags.
  destruct (gzh_text h =? 0), (gzh_hcrc h =? 0), (gzh_extra h), (gzh_name h), (gzh_comment h); reflexivity.
Qed.

(** * Low bytes (U: Defl6x_1.land255_mod, szwrap_low8, low8_of32) *)
Lemma land255_modA : forall x, Z.land x 255 mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_mod. lia. Qed.

Lemma szwrap_low8A : forall x, szwrap 32 x mod 2 ^ 8 = x mod 2 ^ 8.
Proof using . intros x. unfold szwrap. change (32 - 1) with 31. Z.div_mod_to_equations. lia. Qed.

Lemma low8_of32A : forall v, (v mod 2 ^ 32) mod 2 ^ 8 = v mod 2 ^ 8.
Proof using . intros v. Z.div_mod_to_equations. lia. Qed.

End FXG.
