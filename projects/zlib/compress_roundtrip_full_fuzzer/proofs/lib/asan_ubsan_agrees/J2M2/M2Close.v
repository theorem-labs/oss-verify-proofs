(*         (J2-M2 closing side,           ,                    ): M2's FINISH_STATE side on             's item
   ledger (M2Ledger's [EvChainI] over [SEv ev | SAlign | SStored0]):
   - [m2_fold_strict]: M1Fold's [m1_fold_strict] over items. An event's block decodes by its EvBits (strict arm);
     a marker is one non-final block that decodes to nothing ([dec_blk_strict_align] / [dec_blk_strict_stored0], the
     strict twins of M2Dec's); the final event by its EvBitsFin. The item-level prefix fold is [items_fold];
   - [m2_trailer_fin]: M1Close's [m1_trailer_fin] at [m2_closing];
   - [keep_closing2]: from m2_closing, m1_fin or m1_dead, one call at any M2 flush keeps [m2_inv], and Z_STREAM_END
     leaves an ended state (M1Tail's [keep_tail_ioc] at [m2_closing]).
   The [ts0 : TSt] arguments only supply a tree state to run the BW-level marker lemmas (stated on [TSt]) through.
   r1-pl3 (            ,                  , level 0 = (B)): the fourth item [SStoredD d] (a non-final stored block of
   data [d]; [bwb_storedD] / [bw_storedD_stream] from G3Stored) and the item tiling [ItTile] (M2Ledger r3) in place
   of [EvTile] over [item_evs]: [items_fold] and [m2_fold_strict] read the tile, and a stored block's data is the
   tile's span of [done]. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Decapp.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Bridge OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.EnoughFitsB14 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require StoredRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame D4bSyms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Run M1Entry M1Init M1Keep M1Tail.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Bits M2Dec M2Inv.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The markers, strictly decoded *)

Lemma dec_blk_strict_align : forall acc rest,
  Gap7Strict.dec_blk_strict (zwrite 3 2 ++ zwrite 7 0 ++ rest) acc = Some (false, acc, rest).
Proof.
  intros acc rest. unfold Gap7Strict.dec_blk_strict.
  assert (R1 : read_bits 1%nat (zwrite 3 2 ++ zwrite 7 0 ++ rest) = Some (0, [true; false] ++ zwrite 7 0 ++ rest))
    by reflexivity.
  rewrite R1.
  assert (R2 : read_bits 2%nat ([true; false] ++ zwrite 7 0 ++ rest) = Some (1, zwrite 7 0 ++ rest))
    by reflexivity.
  rewrite R2.
  change (Z.eqb 1 0) with false. change (Z.eqb 1 1) with true. change (Z.eqb 0 1) with false.
  cbv beta iota zeta.
  rewrite decode_end_fixed. rewrite resolve_lz_end. reflexivity.
Qed.

Lemma dec_blk_strict_stored0 : forall acc k rest, (k < 8)%nat -> (length rest mod 8 = 0)%nat ->
  Gap7Strict.dec_blk_strict (zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest) acc
  = Some (false, acc, rest).
Proof.
  intros acc k rest Hk H8. unfold Gap7Strict.dec_blk_strict.
  assert (R1 : read_bits 1%nat (zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest)
               = Some (0, [false; false] ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest))
    by reflexivity.
  rewrite R1.
  assert (R2 : read_bits 2%nat ([false; false] ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest)
               = Some (0, repeat false k ++ zwrite 16 0 ++ zwrite 16 65535 ++ rest))
    by reflexivity.
  rewrite R2.
  change (Z.eqb 0 0) with true. change (Z.eqb 0 1) with false.
  cbv beta iota zeta.
  rewrite (decode_stored0 k rest Hk H8). rewrite app_nil_r. reflexivity.
Qed.

(** ** 2. The markers on the writer *)

Lemma bw_align_stream : forall (ts0 : TSt) b, bw_wf b ->
  bw_stream (bw_align b) = bw_stream b ++ zwrite 3 2 ++ zwrite 7 0 /\ bw_wf (bw_align b).
Proof.
  intros ts0 b Hwf. pose proof (tr_align_stream (set_bw b ts0) Hwf) as H.
  rewrite ts_bw_align in H. exact H.
Qed.

Lemma bw_stored0_stream : forall (ts0 : TSt) b, bw_wf b ->
  exists k, (k < 8)%nat
    /\ bw_stream (bw_stored0 b) = bw_stream b ++ zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535
    /\ bw_wf (bw_stored0 b) /\ bw_valid (bw_stored0 b) = 0.
Proof.
  intros ts0 b Hwf. pose proof (tr_stored_empty_stream (set_bw b ts0) Hwf) as (S & W & V).
  rewrite ts_bw_stored0 in S, W, V.
  destruct (bw_send_bits_stream 0 3 b Hwf ltac:(unfold Buf_size; lia) ltac:(split; [lia| reflexivity]))
    as [_ W0].
  exists (Z.to_nat (bw_pad (bw_send_bits 0 3 b))).
  split; [exact (bw_pad_lt8 _ W0)|]. split; [exact S|]. split; [exact W | exact V].
Qed.

Lemma bwb_align : forall b, BwBytes b -> BwBytes (bw_align b).
Proof. intros b H. unfold bw_align, send_code. apply bwb_flush. apply bwb_send_bits. apply bwb_send_bits. exact H. Qed.

Lemma bwb_stored0 : forall (ts0 : TSt) b, BwBytes b -> BwBytes (bw_stored0 b).
Proof.
  intros ts0 b H. change (BwBytes (bw_stored0 (ts_bw (set_bw b ts0)))). rewrite <- ts_bw_stored0.
  apply bwb_tr_stored_block. exact H.
Qed.

(** r3 (            , level 0 = (B)): the data-carrying stored block [SStoredD d], by G3Stored's emitter lemma at
    [last = 0]: its delta decodes strictly to [acc ++ d], and the writer is left byte aligned. *)
Lemma bwb_storedD : forall (ts0 : TSt) d b, BwBytes b -> BwBytes (bw_storedD d b).
Proof.
  intros ts0 d b H. change (BwBytes (bw_storedD d (ts_bw (set_bw b ts0)))). rewrite <- ts_bw_storedD.
  apply bwb_tr_stored_block. exact H.
Qed.

Lemma bw_storedD_stream : forall (ts0 : TSt) d b, bw_wf b -> zlen d < 65536 -> Forall (fun v => 0 <= v < 256) d ->
  exists delta,
    bw_stream (bw_storedD d b) = bw_stream b ++ delta
    /\ bw_wf (bw_storedD d b) /\ bw_valid (bw_storedD d b) = 0
    /\ (forall tail acc, (length tail mod 8 = 0)%nat ->
         Gap7Strict.dec_blk_strict (delta ++ tail) acc = Some (false, acc ++ d, tail)).
Proof.
  intros ts0 d b Hwf L B.
  assert (L0 : 0 <= zlen d < 65536) by (split; [unfold zlen; lia | exact L]).
  destruct (G3Stored.tr_stored_block_dec_blk d (zlen d) 0 (set_bw b ts0) Hwf (or_introl eq_refl) eq_refl L0 B)
    as (delta & S & W & V & _ & _ & Hdec).
  rewrite ts_bw_storedD in S, W, V.
  exists delta. split; [exact S|]. split; [exact W|]. split; [exact V|].
  intros tail acc Ht. exact (Hdec tail acc Ht).
Qed.

(** ** 3. The item chain: bytes, its last event, its tiles *)

Lemma items_bytes : forall (ts0 : TSt) its bw out bwE outE,
  EvChainI its bw out bwE outE -> Forall (fun v => 0 <= v < 256) (out ++ bw_out bw) ->
  Forall (fun v => 0 <= v < 256) (outE ++ bw_out bwE).
Proof.
  intros ts0 its. induction its as [|[ev| | |d] r IH]; intros bw out bwE outE H Hb; cbn [EvChainI] in H.
  - exact (bwo_eq_bytes _ _ _ _ H Hb).
  - destruct H as (He & Hr). apply (IH _ _ _ _ Hr).
    pose proof (bwo_eq_bytes _ _ _ _ He Hb) as Hs. apply Forall_app in Hs. destruct Hs as (Ho & Hq).
    destruct (flush_block_only_bytes (fe_last ev) (fe_s ev) Hq Ho) as (Ho' & Hq').
    apply Forall_app. split; [exact Ho' | exact Hq'].
  - destruct H as (b0 & o0 & He & Hr). apply (IH _ _ _ _ Hr).
    pose proof (bwo_eq_bytes _ _ _ _ He Hb) as Hs. apply Forall_app in Hs. destruct Hs as (Ho & Hq).
    apply Forall_app. split; [exact Ho | exact (bwb_align _ Hq)].
  - destruct H as (b0 & o0 & He & Hr). apply (IH _ _ _ _ Hr).
    pose proof (bwo_eq_bytes _ _ _ _ He Hb) as Hs. apply Forall_app in Hs. destruct Hs as (Ho & Hq).
    apply Forall_app. split; [exact Ho | exact (bwb_stored0 ts0 _ Hq)].
  - destruct H as (_ & _ & b0 & o0 & He & Hr). apply (IH _ _ _ _ Hr).
    pose proof (bwo_eq_bytes _ _ _ _ He Hb) as Hs. apply Forall_app in Hs. destruct Hs as (Ho & Hq).
    apply Forall_app. split; [exact Ho | exact (bwb_storedD ts0 d _ Hq)].
Qed.

Lemma EvChainI_snoc : forall its ev b o b' o',
  EvChainI (its ++ [SEv ev]) b o b' o' ->
  EvChainI its b o (ts_bw (d_ts (fe_s ev))) (zs_out (d_strm (fe_s ev)))
  /\ bwo_eq (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
            (zs_out (d_strm (flush_block_only (fe_last ev) (fe_s ev)))) b' o'.
Proof.
  induction its as [|[e| | |d] r IH]; intros ev b o b' o' H; cbn [app EvChainI] in H |- *.
  - destruct H as (H1 & H2). split; [exact H1 | exact H2].
  - destruct H as (H1 & H2). destruct (IH _ _ _ _ _ H2) as (A & B). split; [split; [exact H1 | exact A] | exact B].
  - destruct H as (b0 & o0 & H1 & H2). destruct (IH _ _ _ _ _ H2) as (A & B).
    split; [exists b0, o0; split; [exact H1 | exact A] | exact B].
  - destruct H as (b0 & o0 & H1 & H2). destruct (IH _ _ _ _ _ H2) as (A & B).
    split; [exists b0, o0; split; [exact H1 | exact A] | exact B].
  - destruct H as (L & Bd & b0 & o0 & H1 & H2). destruct (IH _ _ _ _ _ H2) as (A & B).
    split; [refine (conj L (conj Bd _)); exists b0, o0; split; [exact H1 | exact A] | exact B].
Qed.

Lemma evtile_snoc : forall evs evf p q, EvTile (evs ++ [evf]) p q ->
  exists m, EvTile evs p m /\ fe_start evf = m /\ fe_end evf = q.
Proof.
  induction evs as [|e r IH]; intros evf p q H; cbn [app EvTile] in H |- *.
  - destruct H as (H1 & H2). exists p. split; [reflexivity | split; [exact H1 | symmetry; exact H2]].
  - destruct H as (H1 & H2). destruct (IH _ _ _ H2) as (m & A & B & C).
    exists m. split; [split; [exact H1 | exact A] | split; assumption].
Qed.

(** ** 4. The item-level prefix fold *)

Lemma items_fold : forall (ts0 : TSt) wrap done its bw out bwE outE p0 p1,
  Forall (m1_ev_dec wrap done) (item_evs its) ->
  Forall (fun e => fe_last e = 0) (item_evs its) ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChainI its bw out bwE outE ->
  ItTile done its p0 p1 ->
  bw_wf bw ->
  exists dI,
    bytes_bits outE ++ bw_stream bwE = (bytes_bits out ++ bw_stream bw) ++ dI
    /\ bw_wf bwE
    /\ (forall sufT fuel,
         ((length (bytes_bits out ++ bw_stream bw) + (length dI + length sufT)) mod 8 = 0)%nat ->
         (length (dI ++ sufT) + length its < fuel)%nat ->
         Gap7Strict.dec_stream_strict_fuel fuel (dI ++ sufT) (firstn (Z.to_nat p0) done)
         = Gap7Strict.dec_stream_strict_fuel (fuel - length its) sufT (firstn (Z.to_nat p1) done)).
Proof.
  intros ts0 wrap done its. induction its as [|it r IH]; intros bw out bwE outE p0 p1 HO H0 Hb HC HT Hwf.
  - cbn [EvChainI item_evs ItTile] in HC, HT. subst p1.
    exists []. split; [rewrite app_nil_r; exact (eq_sym (bwo_eq_dst _ _ _ _ HC))|].
    split; [exact (bwo_eq_wf _ _ _ _ HC Hwf)|].
    intros sufT fuel _ _. cbn [app length]. rewrite Nat.sub_0_r. reflexivity.
  - destruct it as [ev | | | d].
    + (* an event *)
      cbn [EvChainI] in HC. destruct HC as (Hb0 & HC).
      cbn [item_evs] in HO, H0. cbn [ItTile] in HT.
      destruct (Forall_inv HO) as (HE & Hl & HS & HD).
      pose proof (Forall_inv H0) as Hl0.
      destruct HT as (Hst & HT).
      destruct (event_bits (d_cfg (fe_s ev)) wrap done ev Hl HE HS HD Hb (bwo_eq_wf _ _ _ _ Hb0 Hwf))
        as (delta & Hdst & Hwf' & HB0 & _).
      pose proof (HB0 Hl0) as HB.
      destruct (IH _ _ _ _ (fe_end ev) p1 (Forall_inv_tail HO) (Forall_inv_tail H0) Hb HC HT Hwf')
        as (dI & Ed & HwfE & Hdec).
      assert (Ee : dst_stream (fe_s ev) = bytes_bits out ++ bw_stream bw)
        by (unfold dst_stream; symmetry; exact (bwo_eq_dst _ _ _ _ Hb0)).
      assert (Ef : bytes_bits (zs_out (d_strm (flush_block_only (fe_last ev) (fe_s ev))))
                   ++ bw_stream (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
                   = (bytes_bits out ++ bw_stream bw) ++ delta)
        by (change (dst_stream (flush_block_only (fe_last ev) (fe_s ev))
                    = (bytes_bits out ++ bw_stream bw) ++ delta); rewrite Hdst, Ee; reflexivity).
      exists (delta ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT fuel Hpar Hfuel.
      destruct fuel as [|fuel']; [cbn [length] in Hfuel; lia|].
      cbn [Gap7Strict.dec_stream_strict_fuel]. rewrite <- app_assoc.
      rewrite (length_app delta dI) in Hpar.
      assert (Hstep : Gap7Strict.dec_blk_strict (delta ++ (dI ++ sufT)) (firstn (Z.to_nat p0) done)
                      = Some (false, firstn (Z.to_nat (fe_end ev)) done, dI ++ sufT)).
      { destruct HB as (_ & [(E0 & _ & Hdecs) | (E0 & Hmod & _ & Hdecs)]).
        - rewrite <- Hst.
          apply (Hdecs Gap7Bridge.build_accepts_of_kraft_holds EnoughFitsB14.enough_fits_capped_final).
        - rewrite <- Hst.
          apply (Hdecs Gap7Bridge.build_accepts_of_kraft_holds EnoughFitsB14.enough_fits_capped_final).
          change (length (dst_stream (flush_block_only (fe_last ev) (fe_s ev))) mod 8 = 0)%nat in Hmod.
          rewrite Hdst, Ee, length_app in Hmod. rewrite length_app.
          apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length delta)); [|exact Hmod].
          replace (length (bytes_bits out ++ bw_stream bw) + length delta + (length dI + length sufT))%nat
            with (length (bytes_bits out ++ bw_stream bw) + (length delta + length dI + length sufT))%nat by lia.
          exact Hpar. }
      rewrite Hstep. cbv beta iota.
      replace (S fuel' - length (SEv ev :: r))%nat with (fuel' - length r)%nat by (cbn [length]; lia).
      apply Hdec.
      * rewrite Ef, length_app.
        replace (length (bytes_bits out ++ bw_stream bw) + length delta + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length delta + length dI + length sufT))%nat by lia.
        exact Hpar.
      * rewrite !length_app in Hfuel. rewrite !length_app. cbn [length] in Hfuel. lia.
    + (* the align marker *)
      cbn [EvChainI] in HC. destruct HC as (b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0. cbn [ItTile] in HT.
      destruct (bw_align_stream ts0 b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf)) as (Es & Hwfa).
      destruct (IH (bw_align b0) o0 bwE outE p0 p1 HO H0 Hb HC HT Hwfa) as (dI & Ed & HwfE & Hdec).
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_align b0)
                   = (bytes_bits out ++ bw_stream bw) ++ (zwrite 3 2 ++ zwrite 7 0))
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      exists ((zwrite 3 2 ++ zwrite 7 0) ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT fuel Hpar Hfuel.
      destruct fuel as [|fuel']; [cbn [length] in Hfuel; lia|].
      cbn [Gap7Strict.dec_stream_strict_fuel]. rewrite <- !app_assoc.
      rewrite dec_blk_strict_align. cbv beta iota.
      replace (S fuel' - length (SAlign :: r))%nat with (fuel' - length r)%nat by (cbn [length]; lia).
      rewrite (length_app (zwrite 3 2 ++ zwrite 7 0) dI) in Hpar.
      apply Hdec.
      * rewrite Ef, length_app.
        replace (length (bytes_bits out ++ bw_stream bw) + length (zwrite 3 2 ++ zwrite 7 0)
                 + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw)
                + (length (zwrite 3 2 ++ zwrite 7 0) + length dI + length sufT))%nat by lia.
        exact Hpar.
      * rewrite !length_app in Hfuel. rewrite !length_app. cbn [length] in Hfuel. lia.
    + (* the empty stored block *)
      cbn [EvChainI] in HC. destruct HC as (b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0. cbn [ItTile] in HT.
      destruct (bw_stored0_stream ts0 b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf)) as (k & Hk & Es & Hwfs & Hvs).
      destruct (IH (bw_stored0 b0) o0 bwE outE p0 p1 HO H0 Hb HC HT Hwfs) as (dI & Ed & HwfE & Hdec).
      set (m := zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535) in *.
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_stored0 b0) = (bytes_bits out ++ bw_stream bw) ++ m)
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      (* after the empty stored block the writer is byte aligned *)
      assert (Hal : (length (bytes_bits o0 ++ bw_stream (bw_stored0 b0)) mod 8 = 0)%nat).
      { unfold bw_stream. rewrite Hvs, zwrite_0, app_nil_r, <- bytes_bits_app. apply bytes_bits_mod8. }
      exists (m ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT fuel Hpar Hfuel.
      destruct fuel as [|fuel']; [cbn [length] in Hfuel; lia|].
      rewrite (length_app m dI) in Hpar.
      assert (Hr8 : (length (dI ++ sufT) mod 8 = 0)%nat).
      { rewrite Ef, length_app in Hal. rewrite length_app.
        apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length m)); [|exact Hal].
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar. }
      cbn [Gap7Strict.dec_stream_strict_fuel]. rewrite <- app_assoc. unfold m. rewrite <- !app_assoc.
      rewrite (dec_blk_strict_stored0 _ k (dI ++ sufT) Hk Hr8). cbv beta iota.
      replace (S fuel' - length (SStored0 :: r))%nat with (fuel' - length r)%nat by (cbn [length]; lia).
      apply Hdec.
      * rewrite Ef, length_app. fold m.
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar.
      * rewrite !length_app in Hfuel. rewrite !length_app. cbn [length] in Hfuel. lia.
    + (* r3: the data-carrying stored block: it decodes to its data, which is the tile's span of [done] *)
      cbn [EvChainI] in HC. destruct HC as (L & Bd & b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0.
      cbn [ItTile] in HT. destruct HT as ((_ & Etile) & HT).
      destruct (bw_storedD_stream ts0 d b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf) L Bd) as (m & Es & Hwfs & Hvs & Hdm).
      destruct (IH (bw_storedD d b0) o0 bwE outE (p0 + zlen d) p1 HO H0 Hb HC HT Hwfs) as (dI & Ed & HwfE & Hdec).
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_storedD d b0) = (bytes_bits out ++ bw_stream bw) ++ m)
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      assert (Hal : (length (bytes_bits o0 ++ bw_stream (bw_storedD d b0)) mod 8 = 0)%nat).
      { unfold bw_stream. rewrite Hvs, zwrite_0, app_nil_r, <- bytes_bits_app. apply bytes_bits_mod8. }
      exists (m ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT fuel Hpar Hfuel.
      destruct fuel as [|fuel']; [cbn [length] in Hfuel; lia|].
      rewrite (length_app m dI) in Hpar.
      assert (Hr8 : (length (dI ++ sufT) mod 8 = 0)%nat).
      { rewrite Ef, length_app in Hal. rewrite length_app.
        apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length m)); [|exact Hal].
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar. }
      cbn [Gap7Strict.dec_stream_strict_fuel]. rewrite <- app_assoc.
      rewrite (Hdm (dI ++ sufT) (firstn (Z.to_nat p0) done) Hr8). cbv beta iota.
      rewrite Etile.
      replace (S fuel' - length (SStoredD d :: r))%nat with (fuel' - length r)%nat by (cbn [length]; lia).
      apply Hdec.
      * rewrite Ef, length_app.
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar.
      * rewrite !length_app in Hfuel. rewrite !length_app. cbn [length] in Hfuel. lia.
Qed.

(** ** 5. The fold *)

Theorem m2_fold_strict : forall (ts0 : TSt) wrap done its evf hdr bwE outE,
  Forall (m1_ev_dec wrap done) (item_evs its ++ [evf]) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) (item_evs its) -> fe_last evf = 1 ->
  EvChainI (its ++ [SEv evf]) (mkBW hdr 0 0) [] bwE outE ->
  ItTile done (its ++ [SEv evf]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ Forall (fun b => 0 <= b < 256) body
    /\ m1_body_strict body done.
Proof.
  intros ts0 wrap done its evf hdr bwE outE HO Hbytes Hhb H0s Hl1 HC HT HvE.
  assert (HbE : Forall (fun v => 0 <= v < 256) (outE ++ bw_out bwE))
    by (apply (items_bytes ts0 _ _ _ _ _ HC); cbn [app bw_out]; exact Hhb).
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  apply Forall_app in HO. destruct HO as [HO0 HOf]. apply Forall_inv in HOf.
  destruct HOf as (HEf & Hlf & HSf & HDf).
  destruct (EvChainI_snoc _ _ _ _ _ _ HC) as (HC0 & Hend).
  destruct (ittile_snoc_ev _ _ _ _ _ HT) as (pm & HT0 & Hpm & Hpe).
  destruct (items_fold ts0 wrap done its (mkBW hdr 0 0) [] _ _ 0 pm HO0 H0s Hbytes HC0 HT0 Hwf0)
    as (dI & EdI & Hwfm & Hdec).
  destruct (event_bits (d_cfg (fe_s evf)) wrap done evf Hlf HEf HSf HDf Hbytes Hwfm)
    as (deltaf & Hdstf & Hwff & _ & HB1).
  destruct (HB1 Hl1) as (HFin & Hmod).
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  assert (Emid : dst_stream (fe_s evf) = bytes_bits hdr ++ dI).
  { unfold dst_stream. rewrite EdI, Ed0. reflexivity. }
  assert (Edend : bytes_bits outE ++ bw_stream bwE = dst_stream (fe_s evf) ++ deltaf).
  { rewrite <- Hdstf. unfold dst_stream. symmetry. exact (bwo_eq_dst _ _ _ _ Hend). }
  assert (EbwE : bw_stream bwE = bytes_bits (bw_out bwE)).
  { unfold bw_stream. rewrite HvE, zwrite_0. apply app_nil_r. }
  assert (Eall : bytes_bits (outE ++ bw_out bwE) = bytes_bits hdr ++ (dI ++ deltaf)).
  { rewrite bytes_bits_app, <- EbwE, Edend, Emid, <- app_assoc. reflexivity. }
  destruct (bytes_bits_prefix hdr (outE ++ bw_out bwE) _ Hhb HbE Eall) as (body & Eend).
  assert (Ebits : bytes_bits body = dI ++ deltaf).
  { rewrite Eend, bytes_bits_app in Eall. exact (app_inv_head _ _ _ Eall). }
  assert (Hpar : ((length (bytes_bits [] ++ bw_stream (mkBW hdr 0 0)) + (length dI + length deltaf)) mod 8 = 0)%nat).
  { change (length (dst_stream (flush_block_only (fe_last evf) (fe_s evf))) mod 8 = 0)%nat in Hmod.
    rewrite Hdstf, Emid, <- app_assoc, !length_app in Hmod. rewrite Ed0. exact Hmod. }
  destruct HFin as (_ & _ & pad & Hpadlen & _ & HdecfsG).
  pose proof (HdecfsG Gap7Bridge.build_accepts_of_kraft_holds EnoughFitsB14.enough_fits_capped_final [] eq_refl)
    as Hfs.
  rewrite !app_nil_r in Hfs.
  exists body. split; [exact Eend|].
  split; [rewrite Eend in HbE; apply Forall_app in HbE; exact (proj2 HbE)|].
  exists pad. split; [|exact Hpadlen].
  rewrite Ebits. unfold Gap7Strict.dec_stream_from_strict.
  rewrite (dec_stream_strict_fuel_indep (S (length (dI ++ deltaf))) (S (length (dI ++ deltaf) + length its))
             (dI ++ deltaf) []) by lia.
  replace (@nil Z) with (firstn (Z.to_nat 0) done) by reflexivity.
  rewrite (Hdec deltaf (S (length (dI ++ deltaf) + length its)) Hpar ltac:(lia)).
  destruct (S (length (dI ++ deltaf) + length its) - length its)%nat as [|fuel2'] eqn:Ef2; [lia|].
  cbn [Gap7Strict.dec_stream_strict_fuel].
  rewrite <- Hpm, Hfs. cbv beta iota.
  rewrite Hpe. unfold zlen. rewrite Nat2Z.id, firstn_all. reflexivity.
Qed.

(** ** 5b. D1b (mmap-port): J1's block check over the item chain, at any window [W]

    [items_fold]'s walk on the lenient decoder J1's [blocks_ok_fuel] walks: an event's block passes by
    D4bSyms.blk_event_bits (its tokens within [W]); the align marker is a fixed block holding only end-of-block;
    a stored block passes as soon as its 3 header bits are read. *)

Lemma blk_ok_hd0 : forall W rest, J1Frame.blk_ok_b W (zwrite 3 0 ++ rest) = true.
Proof.
  intros W rest. unfold J1Frame.blk_ok_b.
  change (zwrite 3 0) with [false; false; false].
  change (read_bits 1%nat ([false; false; false] ++ rest)) with (Some (0, [false; false] ++ rest)).
  cbv beta iota zeta.
  change (read_bits 2%nat ([false; false] ++ rest)) with (Some (0, rest)).
  reflexivity.
Qed.

Lemma blk_ok_hd1 : forall W rest, J1Frame.blk_ok_b W (zwrite 3 1 ++ rest) = true.
Proof.
  intros W rest. unfold J1Frame.blk_ok_b.
  change (zwrite 3 1) with [true; false; false].
  change (read_bits 1%nat ([true; false; false] ++ rest)) with (Some (1, [false; false] ++ rest)).
  cbv beta iota zeta.
  change (read_bits 2%nat ([false; false] ++ rest)) with (Some (0, rest)).
  reflexivity.
Qed.

Lemma blk_ok_align : forall W rest, J1Frame.blk_ok_b W (zwrite 3 2 ++ zwrite 7 0 ++ rest) = true.
Proof.
  intros W rest. unfold J1Frame.blk_ok_b.
  assert (R1 : read_bits 1%nat (zwrite 3 2 ++ zwrite 7 0 ++ rest) = Some (0, [true; false] ++ zwrite 7 0 ++ rest))
    by reflexivity.
  rewrite R1. cbv beta iota zeta.
  assert (R2 : read_bits 2%nat ([true; false] ++ zwrite 7 0 ++ rest) = Some (1, zwrite 7 0 ++ rest))
    by reflexivity.
  rewrite R2. cbv beta iota zeta.
  change (Z.eqb 1 0) with false. change (Z.eqb 1 1) with true. cbv iota.
  rewrite decode_end_fixed. reflexivity.
Qed.

Lemma bw_storedD_head : forall (ts0 : TSt) d b, bw_wf b -> zlen d < 65536 ->
  exists rest, bw_stream (bw_storedD d b) = bw_stream b ++ zwrite 3 0 ++ rest.
Proof.
  intros ts0 d b Hwf L.
  destruct (StoredRt.tr_stored_block_stream d (zlen d) 0 (set_bw b ts0) Hwf ltac:(lia)
              ltac:(split; [unfold zlen; lia | exact L])) as (pad & _ & Hs).
  rewrite ts_bw_storedD in Hs. cbn [ts_bw set_bw] in Hs.
  eexists. exact Hs.
Qed.

Lemma items_blocks : forall W (ts0 : TSt) wrap done its bw out bwE outE p0 p1,
  Forall (m1_ev_dec wrap done) (item_evs its) ->
  Forall (fun e => fe_last e = 0) (item_evs its) ->
  Forall (fun e => D4bSyms.ToksWin W (fe_toks e)) (item_evs its) ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChainI its bw out bwE outE ->
  ItTile done its p0 p1 ->
  bw_wf bw ->
  exists dI,
    bytes_bits outE ++ bw_stream bwE = (bytes_bits out ++ bw_stream bw) ++ dI
    /\ bw_wf bwE
    /\ (forall sufT,
         ((length (bytes_bits out ++ bw_stream bw) + (length dI + length sufT)) mod 8 = 0)%nat ->
         (forall fuel, (length sufT < fuel)%nat ->
            J1Frame.blocks_ok_fuel fuel W sufT (firstn (Z.to_nat p1) done) = true) ->
         forall fuel, (length (dI ++ sufT) < fuel)%nat ->
         J1Frame.blocks_ok_fuel fuel W (dI ++ sufT) (firstn (Z.to_nat p0) done) = true).
Proof.
  intros W ts0 wrap done its. induction its as [|it r IH]; intros bw out bwE outE p0 p1 HO H0 HTW Hb HC HT Hwf.
  - cbn [EvChainI item_evs ItTile] in HC, HT. subst p1.
    exists []. split; [rewrite app_nil_r; exact (eq_sym (bwo_eq_dst _ _ _ _ HC))|].
    split; [exact (bwo_eq_wf _ _ _ _ HC Hwf)|].
    intros sufT _ Hk fuel Hfuel. cbn [app] in *. exact (Hk fuel Hfuel).
  - destruct it as [ev | | | d].
    + (* an event *)
      cbn [EvChainI] in HC. destruct HC as (Hb0 & HC).
      cbn [item_evs] in HO, H0, HTW. cbn [ItTile] in HT.
      destruct (Forall_inv HO) as (HE & Hl & HS & HD).
      pose proof (Forall_inv H0) as Hl0.
      destruct HT as (Hst & HT).
      destruct (D4bSyms.blk_event_bits (d_cfg (fe_s ev)) wrap done ev Hl HE HS HD Hb (bwo_eq_wf _ _ _ _ Hb0 Hwf))
        as (delta & Hdst & Hwf' & HB0 & _ & Hk).
      pose proof (HB0 Hl0) as HB.
      destruct (IH _ _ _ _ (fe_end ev) p1 (Forall_inv_tail HO) (Forall_inv_tail H0) (Forall_inv_tail HTW) Hb HC HT
                  Hwf')
        as (dI & Ed & HwfE & Hdec).
      assert (Ee : dst_stream (fe_s ev) = bytes_bits out ++ bw_stream bw)
        by (unfold dst_stream; symmetry; exact (bwo_eq_dst _ _ _ _ Hb0)).
      assert (Ef : bytes_bits (zs_out (d_strm (flush_block_only (fe_last ev) (fe_s ev))))
                   ++ bw_stream (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
                   = (bytes_bits out ++ bw_stream bw) ++ delta)
        by (change (dst_stream (flush_block_only (fe_last ev) (fe_s ev))
                    = (bytes_bits out ++ bw_stream bw) ++ delta); rewrite Hdst, Ee; reflexivity).
      exists (delta ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar Hkk fuel Hfuel.
      destruct fuel as [|fuel']; [rewrite !length_app in Hfuel; lia|].
      rewrite <- app_assoc.
      rewrite (length_app delta dI) in Hpar.
      assert (Hstep : dec_blk (delta ++ (dI ++ sufT)) (firstn (Z.to_nat p0) done)
                      = Some (false, firstn (Z.to_nat (fe_end ev)) done, dI ++ sufT)).
      { destruct HB as (_ & [(E0 & Hdecl & _) | (E0 & Hmod & Hdecl & _)]).
        - rewrite <- Hst. apply Hdecl.
        - rewrite <- Hst. apply Hdecl.
          change (length (dst_stream (flush_block_only (fe_last ev) (fe_s ev))) mod 8 = 0)%nat in Hmod.
          rewrite Hdst, Ee, length_app in Hmod. rewrite length_app.
          apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length delta)); [|exact Hmod].
          replace (length (bytes_bits out ++ bw_stream bw) + length delta + (length dI + length sufT))%nat
            with (length (bytes_bits out ++ bw_stream bw) + (length delta + length dI + length sufT))%nat by lia.
          exact Hpar. }
      pose proof (dec_blk_shorter _ _ _ _ _ Hstep) as Hsh.
      cbn [J1Frame.blocks_ok_fuel]. rewrite Hstep. cbv beta iota.
      rewrite (Hk W (dI ++ sufT) (Forall_inv HTW)), andb_true_l.
      apply Hdec.
      * rewrite Ef, length_app.
        replace (length (bytes_bits out ++ bw_stream bw) + length delta + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length delta + length dI + length sufT))%nat by lia.
        exact Hpar.
      * exact Hkk.
      * rewrite ?length_app in Hfuel. rewrite ?length_app in Hsh. rewrite ?length_app in Hsh. rewrite ?length_app. lia.
    + (* the align marker *)
      cbn [EvChainI] in HC. destruct HC as (b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0, HTW.
      cbn [ItTile] in HT.
      destruct (bw_align_stream ts0 b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf)) as (Es & Hwfa).
      destruct (IH (bw_align b0) o0 bwE outE p0 p1 HO H0 HTW Hb HC HT Hwfa) as (dI & Ed & HwfE & Hdec).
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_align b0)
                   = (bytes_bits out ++ bw_stream bw) ++ (zwrite 3 2 ++ zwrite 7 0))
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      exists ((zwrite 3 2 ++ zwrite 7 0) ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar Hkk fuel Hfuel.
      destruct fuel as [|fuel']; [rewrite !length_app in Hfuel; lia|].
      rewrite (length_app (zwrite 3 2 ++ zwrite 7 0) dI) in Hpar.
      rewrite <- !app_assoc.
      pose proof (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _
                    (dec_blk_strict_align (firstn (Z.to_nat p0) done) (dI ++ sufT))) as Hstp.
      pose proof (dec_blk_shorter _ _ _ _ _ Hstp) as Hsh.
      cbn [J1Frame.blocks_ok_fuel].
      rewrite Hstp.
      cbv beta iota.
      rewrite blk_ok_align, andb_true_l.
      apply Hdec.
      * rewrite Ef, length_app.
        replace (length (bytes_bits out ++ bw_stream bw) + length (zwrite 3 2 ++ zwrite 7 0)
                 + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw)
                + (length (zwrite 3 2 ++ zwrite 7 0) + length dI + length sufT))%nat by lia.
        exact Hpar.
      * exact Hkk.
      * rewrite ?length_app in Hfuel. rewrite ?length_app in Hsh. rewrite ?length_app in Hsh. rewrite ?length_app. lia.
    + (* the empty stored block *)
      cbn [EvChainI] in HC. destruct HC as (b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0, HTW.
      cbn [ItTile] in HT.
      destruct (bw_stored0_stream ts0 b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf)) as (k & Hk & Es & Hwfs & Hvs).
      destruct (IH (bw_stored0 b0) o0 bwE outE p0 p1 HO H0 HTW Hb HC HT Hwfs) as (dI & Ed & HwfE & Hdec).
      set (m := zwrite 3 0 ++ repeat false k ++ zwrite 16 0 ++ zwrite 16 65535) in *.
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_stored0 b0) = (bytes_bits out ++ bw_stream bw) ++ m)
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      assert (Hal : (length (bytes_bits o0 ++ bw_stream (bw_stored0 b0)) mod 8 = 0)%nat).
      { unfold bw_stream. rewrite Hvs, zwrite_0, app_nil_r, <- bytes_bits_app. apply bytes_bits_mod8. }
      exists (m ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar Hkk fuel Hfuel.
      destruct fuel as [|fuel']; [rewrite !length_app in Hfuel; lia|].
      rewrite (length_app m dI) in Hpar.
      assert (Hr8 : (length (dI ++ sufT) mod 8 = 0)%nat).
      { rewrite Ef, length_app in Hal. rewrite length_app.
        apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length m)); [|exact Hal].
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar. }
      rewrite <- app_assoc. unfold m. rewrite <- !app_assoc.
      pose proof (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _
                    (dec_blk_strict_stored0 (firstn (Z.to_nat p0) done) k (dI ++ sufT) Hk Hr8)) as Hstp.
      pose proof (dec_blk_shorter _ _ _ _ _ Hstp) as Hsh.
      cbn [J1Frame.blocks_ok_fuel].
      rewrite Hstp.
      cbv beta iota.
      rewrite blk_ok_hd0, andb_true_l.
      apply Hdec.
      * rewrite Ef, length_app. fold m.
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar.
      * exact Hkk.
      * unfold m in Hfuel. rewrite ?length_app in Hfuel. rewrite ?length_app in Hsh. rewrite ?length_app in Hsh. rewrite ?length_app. lia.
    + (* the data-carrying stored block *)
      cbn [EvChainI] in HC. destruct HC as (L & Bd & b0 & o0 & Hb0 & HC). cbn [item_evs] in HO, H0, HTW.
      cbn [ItTile] in HT. destruct HT as ((_ & Etile) & HT).
      destruct (bw_storedD_stream ts0 d b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf) L Bd) as (m & Es & Hwfs & Hvs & Hdm).
      destruct (bw_storedD_head ts0 d b0 (bwo_eq_wf _ _ _ _ Hb0 Hwf) L) as (mr & Eh).
      assert (Em : m = zwrite 3 0 ++ mr) by (rewrite Es in Eh; exact (app_inv_head _ _ _ Eh)).
      destruct (IH (bw_storedD d b0) o0 bwE outE (p0 + zlen d) p1 HO H0 HTW Hb HC HT Hwfs) as (dI & Ed & HwfE & Hdec).
      assert (Ef : bytes_bits o0 ++ bw_stream (bw_storedD d b0) = (bytes_bits out ++ bw_stream bw) ++ m)
        by (rewrite Es, (bwo_eq_dst _ _ _ _ Hb0), <- !app_assoc; reflexivity).
      assert (Hal : (length (bytes_bits o0 ++ bw_stream (bw_storedD d b0)) mod 8 = 0)%nat).
      { unfold bw_stream. rewrite Hvs, zwrite_0, app_nil_r, <- bytes_bits_app. apply bytes_bits_mod8. }
      exists (m ++ dI).
      split; [rewrite Ed, Ef, <- !app_assoc; reflexivity|].
      split; [exact HwfE|].
      intros sufT Hpar Hkk fuel Hfuel.
      destruct fuel as [|fuel']; [rewrite !length_app in Hfuel; lia|].
      rewrite (length_app m dI) in Hpar.
      assert (Hr8 : (length (dI ++ sufT) mod 8 = 0)%nat).
      { rewrite Ef, length_app in Hal. rewrite length_app.
        apply (mod8_split (length (bytes_bits out ++ bw_stream bw) + length m)); [|exact Hal].
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar. }
      rewrite <- app_assoc.
      pose proof (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _ (Hdm (dI ++ sufT) (firstn (Z.to_nat p0) done) Hr8))
        as Hstp.
      pose proof (dec_blk_shorter _ _ _ _ _ Hstp) as Hsh.
      cbn [J1Frame.blocks_ok_fuel].
      rewrite Hstp.
      cbv beta iota.
      rewrite Em, <- app_assoc, blk_ok_hd0, andb_true_l.
      rewrite Etile.
      apply Hdec.
      * rewrite Ef, length_app.
        replace (length (bytes_bits out ++ bw_stream bw) + length m + (length dI + length sufT))%nat
          with (length (bytes_bits out ++ bw_stream bw) + (length m + length dI + length sufT))%nat by lia.
        exact Hpar.
      * exact Hkk.
      * rewrite ?length_app in Hfuel. rewrite ?length_app in Hsh. rewrite ?length_app in Hsh. rewrite ?length_app. lia.
Qed.

(** [m2_fold_strict] plus J1's block check: the same body, and every block of it passes at [W]. *)
Theorem m2_fold_blocks : forall W (ts0 : TSt) wrap done its evf hdr bwE outE,
  Forall (fun e => D4bSyms.ToksWin W (fe_toks e)) (item_evs its ++ [evf]) ->
  Forall (m1_ev_dec wrap done) (item_evs its ++ [evf]) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) (item_evs its) -> fe_last evf = 1 ->
  EvChainI (its ++ [SEv evf]) (mkBW hdr 0 0) [] bwE outE ->
  ItTile done (its ++ [SEv evf]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ Forall (fun b => 0 <= b < 256) body
    /\ m1_body_strict body done /\ J1Frame.blocks_ok_b W (bytes_bits body) = true.
Proof.
  intros W ts0 wrap done its evf hdr bwE outE HTW HO Hbytes Hhb H0s Hl1 HC HT HvE.
  destruct (m2_fold_strict ts0 wrap done its evf hdr bwE outE HO Hbytes Hhb H0s Hl1 HC HT HvE)
    as (body & Eend & Hbb & Hstr).
  exists body. split; [exact Eend|]. split; [exact Hbb|]. split; [exact Hstr|].
  assert (HbE : Forall (fun v => 0 <= v < 256) (outE ++ bw_out bwE))
    by (apply (items_bytes ts0 _ _ _ _ _ HC); cbn [app bw_out]; exact Hhb).
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  apply Forall_app in HO. destruct HO as [HO0 HOf]. apply Forall_inv in HOf.
  destruct HOf as (HEf & Hlf & HSf & HDf).
  apply Forall_app in HTW. destruct HTW as [HTW0 HTWf]. apply Forall_inv in HTWf.
  destruct (EvChainI_snoc _ _ _ _ _ _ HC) as (HC0 & Hend).
  destruct (ittile_snoc_ev _ _ _ _ _ HT) as (pm & HT0 & Hpm & Hpe).
  destruct (items_blocks W ts0 wrap done its (mkBW hdr 0 0) [] _ _ 0 pm HO0 H0s HTW0 Hbytes HC0 HT0 Hwf0)
    as (dI & EdI & Hwfm & Hdecb).
  destruct (D4bSyms.blk_event_bits (d_cfg (fe_s evf)) wrap done evf Hlf HEf HSf HDf Hbytes Hwfm)
    as (deltaf & Hdstf & Hwff & _ & HB1 & Hkf).
  destruct (HB1 Hl1) as (HFin & Hmod).
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  assert (Emid : dst_stream (fe_s evf) = bytes_bits hdr ++ dI).
  { unfold dst_stream. rewrite EdI, Ed0. reflexivity. }
  assert (Edend : bytes_bits outE ++ bw_stream bwE = dst_stream (fe_s evf) ++ deltaf).
  { rewrite <- Hdstf. unfold dst_stream. symmetry. exact (bwo_eq_dst _ _ _ _ Hend). }
  assert (EbwE : bw_stream bwE = bytes_bits (bw_out bwE)).
  { unfold bw_stream. rewrite HvE, zwrite_0. apply app_nil_r. }
  assert (Eall : bytes_bits (outE ++ bw_out bwE) = bytes_bits hdr ++ (dI ++ deltaf)).
  { rewrite bytes_bits_app, <- EbwE, Edend, Emid, <- app_assoc. reflexivity. }
  assert (Ebits : bytes_bits body = dI ++ deltaf).
  { rewrite Eend, bytes_bits_app in Eall. exact (app_inv_head _ _ _ Eall). }
  assert (Hpar : ((length (bytes_bits [] ++ bw_stream (mkBW hdr 0 0)) + (length dI + length deltaf)) mod 8 = 0)%nat).
  { change (length (dst_stream (flush_block_only (fe_last evf) (fe_s evf))) mod 8 = 0)%nat in Hmod.
    rewrite Hdstf, Emid, <- app_assoc, !length_app in Hmod. rewrite Ed0. exact Hmod. }
  rewrite Ebits. unfold J1Frame.blocks_ok_b.
  replace (@nil Z) with (firstn (Z.to_nat 0) done) by reflexivity.
  apply (Hdecb deltaf Hpar).
  - intros fuel Hfu. rewrite <- Hpm.
    exact (D4bSyms.bokw_final W done evf deltaf HFin (fun suffix => Hkf W suffix HTWf) fuel Hfu).
  - lia.
Qed.

(** ** 6. Closing to fin *)

(* D1 r7 (mmap-port,           ): zlib and gzip at every window ([0 <= wbits]); raw is [m2_closing_raw_fin] *)
Theorem m2_trailer_fin : forall wbits t fed c t2,
  m1_wb_ok wbits -> 0 <= wbits -> m2_closing wbits t fed -> deflate_trailer t = DfRet c t2 ->
  m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed).
Proof.
  intros wbits t fed c t2 Hw Hnn Hc Htr.
  destruct Hc as (hdr & its & evf & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & Hl1 & HC & HT & Hv0
                  & Hfb).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (m2_fold_blocks (2 ^ m1_w wbits) (d_ts t) (m1_wrap wbits) fed its evf hdr (ts_bw (d_ts t))
              (zs_out (d_strm t)) (m1_evs_toksw _ _ _ _ Hev)
              (m1_evs_dec _ _ _ _ Hev) Hfb Hhb H0 Hl1 HC HT Hv0)
    as (body & Ebody & Hbb & Hstr & Hblk).
  destruct (Z_le_gt_dec wbits 15) as [Hz15 | Hg15].
  - assert (Ew : m1_wrap wbits = 1) by (apply m1_wrap_z; lia).
    rewrite Ew in Hwr, Hck.
    destruct (trailer_z t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(_ & b0 & b1 & -> & Hok & Hb0 & Hb1 & Hci) | [(E & _) | (E & _)]]; [| lia | lia].
    assert (Hfin : m1_fin wbits t2 fed).
    { split.
      { left. split; [lia|]. exists b0, b1, body, (zs_adler (d_strm t)).
        split; [unfold ZlibFramed; rewrite Ecat, app_assoc, Ebody, <- app_assoc; reflexivity|].
        split; [exact Hok|]. split; [exact Hstr|].
        split; [unfold TrailerMatchesPayload, adler_init; rewrite ((proj1 Hck) eq_refl), Hdn; reflexivity|].
        split; [exact Hci | exact Hblk]. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb | apply be32_bytes]. }
      split; [rewrite Hst2; exact Hst|]. split; [rewrite Ew; exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin | intros E; exact (conj Hfin (Hend E))].
  - assert (Ew : m1_wrap wbits = 2) by (apply m1_wrap_g; lia).
    rewrite Ew in Hwr, Hck.
    destruct (trailer_g t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(E & _) | [(_ & xfl & Hx & ->) | (E & _)]]; [lia | | lia].
    assert (Hfin : m1_fin wbits t2 fed).
    { split.
      { right; left. split; [lia|]. exists xfl, body.
        split; [exact Hx|]. split; [|split; [exact Hstr | exact Hblk]].
        rewrite Ecat, app_assoc, Ebody, <- !app_assoc.
        rewrite ((proj2 Hck) eq_refl), Hdn, Hti. reflexivity. }
      split; [exact Hfb|].
      split.
      { rewrite Ecat, app_assoc, Ebody, <- app_assoc. apply Forall_app. split; [exact Hhb|].
        apply Forall_app. split; [exact Hbb|]. apply Forall_app. split; apply le32_bytes. }
      split; [rewrite Hst2; exact Hst|]. split; [rewrite Ew; exact Hw2|]. split; [rewrite Hls2; exact Hla|].
      split; [rewrite Hin2; exact Hin|]. split; [rewrite Hdn2; exact Hdn | exact Hv2]. }
    split; [exact Hfin | intros E; exact (conj Hfin (Hend E))].
Qed.

(** D1 r7: raw writes no header and no trailer, so an M2 closing state is already a fin state *)
Theorem m2_closing_raw_fin : forall wbits t fed, wbits < 0 -> m2_closing wbits t fed -> m1_fin wbits t fed.
Proof.
  intros wbits t fed Hneg Hc.
  destruct Hc as (hdr & its & evf & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & Hl1 & HC & HT & Hv0
                  & Hfb).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (m2_fold_blocks (2 ^ m1_w wbits) (d_ts t) (m1_wrap wbits) fed its evf hdr (ts_bw (d_ts t))
              (zs_out (d_strm t)) (m1_evs_toksw _ _ _ _ Hev)
              (m1_evs_dec _ _ _ _ Hev) Hfb Hhb H0 Hl1 HC HT Hv0)
    as (body & Ebody & Hbb & Hstr & Hblk).
  destruct Hh as [(E & _) | [(E & _) | (_ & ->)]]; [lia | lia |].
  split; [right; right; split; [exact Hneg | rewrite Ebody; split; [exact Hstr | exact Hblk]]|].
  split; [exact Hfb|].
  split; [rewrite Ebody; exact Hbb|].
  split; [exact Hst|]. split; [rewrite Hwr, (m1_wrap_r wbits Hneg); reflexivity|].
  split; [exact Hla|]. split; [exact Hin|]. split; [exact Hdn | exact Hv0].
Qed.

(** ** 7. The closing state's frames, and the keep *)

Lemma m2c_shape : forall wbits t fed, m2_closing wbits t fed ->
  d_status t = FINISH_STATE /\ d_wrap t = m1_wrap wbits /\ ls_lookahead (d_ls t) = 0 /\ zs_in (d_strm t) = [].
Proof.
  intros wbits t fed (hdr & its & evf & _ & Hst & Hwr & Hla & Hin & _). repeat split; assumption.
Qed.

Lemma m2_closing_ncr : forall wbits t fed ao, m2_closing wbits t fed ->
  m2_closing wbits (next_call_rt t (zs_in (d_strm t) ++ []) ao) fed.
Proof.
  intros wbits t fed ao (hdr & its & evf & Hh & Hst & Hw & Hla & Hin & H).
  exists hdr, its, evf. split; [exact Hh|]. split; [exact Hst|]. split; [exact Hw|]. split; [exact Hla|].
  split; [cbn [next_call_rt setD_strm setZ_availout setZ_in d_strm zs_in]; rewrite Hin; reflexivity | exact H].
Qed.

Lemma m2_closing_lastflush : forall wbits t fed f, m2_closing wbits t fed ->
  m2_closing wbits (setD_lastflush f t) fed.
Proof. intros wbits t fed f (hdr & its & evf & H). exists hdr, its, evf. exact H. Qed.

Lemma m2_closing_fp : forall wbits t fed, m2_closing wbits t fed -> m2_closing wbits (flush_pending t) fed.
Proof.
  intros wbits t fed (hdr & its & evf & Hh & Hst & Hw & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & Hl1 & HC & HT & Hv
                      & Hfb).
  destruct (flush_pending_frame t) as (Els & Ecfg & Ewr & Estat & Ein & Edone & Ead & Etin & _).
  destruct (flush_pending_cat t Hv) as (Ecat & Hv').
  assert (Hbuf : bw_buf (ts_bw (d_ts (flush_pending t))) = bw_buf (ts_bw (d_ts t))) by exact (fp_bw0 t Hv).
  assert (Hbwo : bwo_eq (ts_bw (d_ts t)) (zs_out (d_strm t))
                        (ts_bw (d_ts (flush_pending t))) (zs_out (d_strm (flush_pending t)))).
  { split.
    - unfold bw_stream. rewrite Hv, Hv', !zwrite_0, !app_nil_r, <- !bytes_bits_app, Ecat. reflexivity.
    - split.
      + intros Hwf. unfold bw_wf in *. rewrite Hv', Hbuf. rewrite Hv in Hwf. exact Hwf.
      + intros Hb. rewrite Ecat. exact Hb. }
  exists hdr, its, evf.
  split; [exact Hh|]. split; [rewrite Estat; exact Hst|]. split; [rewrite Ewr; exact Hw|].
  split; [rewrite Els; exact Hla|]. split; [rewrite Ein; exact Hin|]. split; [rewrite Edone; exact Hdn|].
  split; [rewrite Etin; exact Hti|].
  split; [unfold CkInv in *; rewrite Ead, Edone; exact Hck|].
  split; [rewrite Ecfg; exact Hev|]. split; [exact H0|]. split; [exact Hl1|].
  split; [exact (EvChainI_post _ _ _ _ _ _ _ HC Hbwo)|]. split; [exact HT|]. split; [exact Hv' | exact Hfb].
Qed.

(** From closing, fin or dead: one call at any M2 flush keeps [m2_inv]. *)
Theorem keep_closing2 : forall wbits t fed extra ao flush c t1, m1_wb_ok wbits ->
  (m2_closing wbits t fed \/ m1_fin wbits t fed \/ m1_dead wbits t fed) ->
  Forall (fun b => 0 <= b < 256) extra -> 0 < ao -> m2_flush flush ->
  deflate flush (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  exact (keep_tail_ioc m1_init m2_open m2_closing m2c_shape m2_closing_ncr m2_closing_lastflush m2_closing_fp
           m2_trailer_fin m2_closing_raw_fin).
Qed.

(** The closing exits of a FINISH call from m2_open (for             's M2 run). *)
Lemma run_finstarted2 : forall wbits s' fed c t1, m1_wb_ok wbits ->
  m2_closing wbits (setD_status FINISH_STATE s') fed ->
  DfRet Z_OK (if Z.eqb (zs_availout (d_strm (setD_status FINISH_STATE s'))) 0
              then setD_lastflush (-1) (setD_status FINISH_STATE s') else setD_status FINISH_STATE s')
    = DfRet c t1 ->
  m2_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof. exact (run_finstarted_ioc m1_init m2_open m2_closing m2_closing_lastflush). Qed.

Lemma run_findone2 : forall wbits s' fed c t1, m1_wb_ok wbits ->
  m2_closing wbits (setD_status FINISH_STATE s') fed ->
  (wbits < 0 -> bw_out (ts_bw (d_ts s')) = []) ->
  (if negb (Z.eqb Z_FINISH Z_FINISH) then DfRet Z_OK (setD_status FINISH_STATE s')
   else if Z.leb (d_wrap (setD_status FINISH_STATE s')) 0 then DfRet Z_STREAM_END (setD_status FINISH_STATE s')
   else deflate_trailer (setD_status FINISH_STATE s')) = DfRet c t1 ->
  m2_inv wbits t1 fed /\ (c = Z_STREAM_END -> m1_ended wbits t1 fed).
Proof. exact (run_findone_ioc m1_init m2_open m2_closing m2c_shape m2_trailer_fin m2_closing_raw_fin). Qed.
