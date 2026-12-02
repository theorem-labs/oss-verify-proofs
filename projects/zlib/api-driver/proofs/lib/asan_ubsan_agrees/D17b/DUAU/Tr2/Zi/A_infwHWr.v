(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwHWr.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* g-residue (inflate() G6 case H-W, the record across the window's socket,           ): the socket
   (A_infwUwc.uwc_stmtA) keeps client bytes only (eqonUA), so the header record crosses it byte by byte:
   - hrepA_ptW: hrepA (rw_cells over the record's DSL ranges) at any memory equal to it on those ranges;
   - hfpA_keptW: the final record's DSL ranges are among the entry's (ZiHdKept: a buffer kept at its length or cleared);
   - eqon_patchW: the socket's client frame between the record-patched memories (A_infwHJRp.patchA), for case W's
     frame lemma run there (as A_infwHX at the exit);
   - wview_ptW, in_franges_ofW, shadow_of_8W: plumbing. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Image Walk Step Arr Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHX2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwUwc.
#[local] Set Keyed Unification.   (*                   , as in the placed A twin                           (the AU                  sets it #[local]) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** wview reads one byte *)
Lemma wview_ptW : forall (m1 m2 : mem) x, m1 x = m2 x -> wview psegs m1 x = wview psegs m2 x.
Proof. intros m1 m2 x E. unfold wview. rewrite E. reflexivity. Qed.

(** the socket's client frame between the record-patched memories *)
Lemma eqon_patchW : forall (M m3 m' : mem) H hb g a, 0 <= a < 2 ^ 64 -> A_infwUwc.eqonUA M m3 a ->
  A_infwUwc.eqonUA (A_infwHJRp.patchA H hb g m' M) (A_infwHJRp.patchA H hb g m' m3) a.
Proof.
  intros M m3 m' H hb g a Ha (V & Wv). unfold A_infwUwc.eqonUA in *.
  destruct (A_infwHX2.hfpA6_dec H hb g a) as [B|B].
  - assert (B' : InflHdSA.hfpA6 H hb g (bv_unsigned (Mem.wa a))) by (rewrite Mem.wa_unsigned by exact Ha; exact B).
    assert (E1 : A_infwHJRp.patchA H hb g m' m3 (Mem.wa a) = A_infwHJRp.patchA H hb g m' M (Mem.wa a))
      by (rewrite !A_infwHX2.patchA_on by exact B'; reflexivity).
    split; [exact E1|]. rewrite (wview_ptW _ _ _ E1). exact (fun X => X).
  - assert (B' : ~ InflHdSA.hfpA6 H hb g (bv_unsigned (Mem.wa a))) by (rewrite Mem.wa_unsigned by exact Ha; exact B).
    assert (E1 : A_infwHJRp.patchA H hb g m' m3 (Mem.wa a) = m3 (Mem.wa a))
      by exact (A_infwHX2.patchA_off H hb g m' m3 _ B').
    assert (E2 : A_infwHJRp.patchA H hb g m' M (Mem.wa a) = M (Mem.wa a))
      by exact (A_infwHX2.patchA_off H hb g m' M _ B').
    split; [rewrite E1, E2; exact V|]. rewrite (wview_ptW _ _ _ E1), (wview_ptW _ _ _ E2). exact Wv.
Qed.

(** range-list plumbing *)
Lemma in_franges_ofW : forall F r x, In r F -> fst r <= x < fst r + snd r -> MemRel.in_franges F x.
Proof.
  induction F as [|[a n] F IH]; intros r x Hi Hx; [destruct Hi|]. cbn [MemRel.in_franges].
  destruct Hi as [<-|Hi]; [left; exact Hx | right; exact (IH r x Hi Hx)].
Qed.

Lemma shadow_of_8W : forall q k, shadow_of (8 * q + 8 * k) = shadow_of (8 * q) + k.
Proof.
  intros q k. unfold shadow_of. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  replace (8 * q + 8 * k) with ((q + k) * 8) by ring. replace (8 * q) with (q * 8) by ring.
  rewrite !Z.div_mul by lia. ring.
Qed.

(** the final record's DSL ranges are among the entry's *)
Lemma obuf_range_keptW : forall HA key (o o' : option (list Z)), ZiHdKept.hbuf_kept o o' ->
  forall r, In r (ZtRepA.obuf_rangeA HA key o') -> In r (ZtRepA.obuf_rangeA HA key o).
Proof.
  intros HA key o [l'|] K r Hr; [| cbn in Hr; destruct Hr].
  destruct K as (l & -> & EL). unfold ZtRepA.obuf_rangeA in *.
  destruct (HA key) as [p|]; [| cbn in Hr; destruct Hr].
  change (In r [(p, Z.of_nat (length l))]). change (In r [(p, Z.of_nat (length l'))]) in Hr.
  rewrite <- EL. exact Hr.
Qed.

Lemma hfpA_keptW : forall HA id g g' a, ZiHdKept.hbufs_kept g g' ->
  A_infwStmt.hfpA HA id g' a -> A_infwStmt.hfpA HA id g a.
Proof.
  intros HA id g g' a (KX & KN & KC & _) (r & Hr & Ha). exists r. split; [| exact Ha].
  unfold ZtRepA.head_rangesA in *. cbv beta iota in Hr |- *. rewrite !in_app_iff in Hr |- *.
  destruct Hr as [Hr|[Hr|[Hr|Hr]]].
  - left. exact Hr.
  - right; left. exact (obuf_range_keptW HA _ _ _ KX r Hr).
  - right; right; left. exact (obuf_range_keptW HA _ _ _ KN r Hr).
  - right; right; right. exact (obuf_range_keptW HA _ _ _ KC r Hr).
Qed.

(** hrepA at a memory equal on the record's DSL ranges *)
Lemma obuf_ptW : forall (m m' : mem) HA key (o : option (list Z)), A_infwStmt.obuf_cells0A m HA key o ->
  (forall a, 0 <= a < 2 ^ 64 -> (exists r, In r (ZtRepA.obuf_rangeA HA key o) /\ fst r <= a < fst r + snd r) ->
     m' (Mem.wa a) = m (Mem.wa a)) ->
  A_infwStmt.obuf_cells0A m' HA key o.
Proof.
  intros m m' HA key [l|] OC EQ; [| exact I].
  destruct OC as (p & HP & RW & P0 & PB & PL & BY).
  exists p. split; [exact HP|]. split; [| exact (conj P0 (conj PB (conj PL BY)))].
  apply (LibRepAP.rw_cells_keepA m m' p _ RW). intros x Hx1 Hx2. apply EQ; [exact Hx1|].
  exists (p, Z.of_nat (length l)). split.
  - unfold ZtRepA.obuf_rangeA. rewrite HP. left. reflexivity.
  - cbn [fst snd]. cbn [cells_size ZtRepA.zbytesA csize] in Hx2. rewrite Nat.add_0_r in Hx2. exact Hx2.
Qed.

Lemma hrepA_ptW : forall (m m' : mem) HA id g, A_infwStmt.hrepA m HA id g ->
  (forall a, 0 <= a < 2 ^ 64 -> A_infwStmt.hfpA HA id g a -> m' (Mem.wa a) = m (Mem.wa a)) ->
  A_infwStmt.hrepA m' HA id g.
Proof.
  intros m m' HA id g (ID0 & (s & HS & GC) & OX & ON & OC) EQ.
  assert (RW : forall A n cs, rw_cells psegs m A cs -> Z.of_nat (cells_size cs) = n ->
                 (forall a, A <= a < A + n -> A_infwStmt.hfpA HA id g a) -> rw_cells psegs m' A cs).
  { intros A n cs C En H. apply (LibRepAP.rw_cells_keepA m m' A cs C). intros x Hx1 Hx2.
    apply EQ; [exact Hx1 | apply H; rewrite <- En; exact Hx2]. }
  assert (HS80 : forall a, s <= a < s + 80 -> A_infwStmt.hfpA HA id g a).
  { intros a Ha. exists (s, 80). split; [exact (A_infwHX2.rg_head_in HA id s g HS) | exact Ha]. }
  assert (BUF : forall k o, (forall r, In r (ZtRepA.obuf_rangeA HA (ZtRepA.hkeyA id k) o) ->
                              In r (ZtRepA.head_rangesA HA (id, g))) ->
                A_infwStmt.obuf_cells0A m HA (ZtRepA.hkeyA id k) o ->
                A_infwStmt.obuf_cells0A m' HA (ZtRepA.hkeyA id k) o).
  { intros k o Hin OC0. apply (obuf_ptW m m' HA _ _ OC0). intros a Ha (r & Hr & Hr2). apply EQ; [exact Ha|].
    exists r. split; [exact (Hin r Hr) | exact Hr2]. }
  split; [exact ID0|].
  split.
  - exists s. split; [exact HS|].
    destruct GC as (S0 & S8 & S256 & ex & nm & cm & PX & PN & PC & C0 & C8 & C16 & C20 & C24 & C32 & C36 & C40 & C48
                    & C56 & C64 & C68 & C72 & R).
    unfold ZtRepA.gzh_cellsA. split; [exact S0|]. split; [exact S8|]. split; [exact S256|].
    exists ex, nm, cm. split; [exact PX|]. split; [exact PN|]. split; [exact PC|].
    repeat match goal with
           | |- rw_cells _ _ _ _ /\ _ =>
               split; [eapply RW; [eassumption | reflexivity | intros a Ha; apply HS80; cbn in Ha; lia]|]
           end.
    exact R.
  - split; [| split].
    + apply (BUF 1 _ (fun r Hr => ltac:(unfold ZtRepA.head_rangesA; cbv beta iota; rewrite !in_app_iff;
                                           right; left; exact Hr)) OX).
    + apply (BUF 2 _ (fun r Hr => ltac:(unfold ZtRepA.head_rangesA; cbv beta iota; rewrite !in_app_iff;
                                           right; right; left; exact Hr)) ON).
    + apply (BUF 3 _ (fun r Hr => ltac:(unfold ZtRepA.head_rangesA; cbv beta iota; rewrite !in_app_iff;
                                           right; right; right; exact Hr)) OC).
Qed.
