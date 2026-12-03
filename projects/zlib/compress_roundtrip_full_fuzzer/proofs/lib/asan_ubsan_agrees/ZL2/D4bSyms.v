(** * ZL2.D4bSyms —        D4b: the body a walk writes is a [J1Body w] at EVERY window, from its tokens' distances.

    OWNER: mmap-port (          ). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    ZL2/D5dBody gives J1's block checker at W >= 32768 (window 15) from the decoder alone.  Below that the symbol
    half needs each block's own distances: [tr_flush_block_syms] / [flush_block_only_syms] are G3Block's / G3Event's
    dispatch for the symbol half, with the static arm from D4bCb and the dynamic arm from D4bDyn (each: the symbol
    half IS the tokens' window check); [blk_event_bits] joins it to D5dBody's header half per event.  The threading
    ([bokw_events]) is D5dBody's with the per-event block fact in place of the decoder lemma.  The faces:
    [body_blocks_ok_w] (one call, ZREmitBody.body_decodes' premises) and [m1_fold_blocks_ok_w] / [j1_body_of_fold_w]
    (the session fold, M1Fold.m1_fold_strict's premises), each plus: every event's tokens are no farther back than
    the window ([WinOkTok], D2's clause). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec Deflate Trees CbEmit
  StreamPos CresChain CbFold StoredRt TokLzBridge.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BtFrame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Stored OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Static OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Bridge OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.EnoughFitsB14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D6Blk D6Arm D4bCb D4bDyn D5dBody D4bBody.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** The tokens' window check, the one fact the symbol half needs per block. *)
Definition ToksWin (W : Z) (toks : list Tok) : Prop :=
  J1Frame.syms_within_b W (map tok_to_lz toks ++ [LzEnd]) = true.

(** A stored block's symbol half holds as soon as its 3 header bits are written. *)
Lemma blk_syms_ok_stored : forall W last rest, last = 0 \/ last = 1 ->
  blk_syms_ok_b W (zwrite 3 (Z.shiftl STORED_BLOCK 1 + last) ++ rest) = true.
Proof.
  intros W last rest Hl. unfold blk_syms_ok_b.
  destruct Hl as [-> | ->].
  - change (zwrite 3 (Z.shiftl STORED_BLOCK 1 + 0)) with [false; false; false].
    change (read_bits 1%nat ([false; false; false] ++ rest)) with (Some (0, [false; false] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([false; false] ++ rest)) with (Some (0, rest)).
    reflexivity.
  - change (zwrite 3 (Z.shiftl STORED_BLOCK 1 + 1)) with [true; false; false].
    change (read_bits 1%nat ([true; false; false] ++ rest)) with (Some (1, [false; false] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([false; false] ++ rest)) with (Some (0, rest)).
    reflexivity.
Qed.

(** G3Block.tr_flush_block_bits for the symbol half. *)
Theorem tr_flush_block_syms :
  forall buf stored_len last level strat dtype ts toks acc out,
  0 < level ->
  bw_wf (ts_bw ts) ->
  last = 0 \/ last = 1 ->
  BufToks (ts_symbuf ts) 0 (ts_symnext ts) toks ->
  cEnc toks ->
  resolve acc toks = Some out ->
  (forall dat, buf = Some dat ->
     Z.leb (stored_len + 4)
       (if (Z.leb (u64 (ts_statlen (snd (build_bl_tree (build_tree TK_D
                     (build_tree TK_L ts)))) + 3 + 7) / 8)
              (u64 (ts_optlen (snd (build_bl_tree (build_tree TK_D
                     (build_tree TK_L ts)))) + 3 + 7) / 8))
           || (Z.eqb strat Z_FIXED)
        then u64 (ts_statlen (snd (build_bl_tree (build_tree TK_D
               (build_tree TK_L ts)))) + 3 + 7) / 8
        else u64 (ts_optlen (snd (build_bl_tree (build_tree TK_D
               (build_tree TK_L ts)))) + 3 + 7) / 8) = true ->
     stored_len = zlen dat /\ 0 <= stored_len < 65536
     /\ Forall (fun b => 0 <= b < 256) dat /\ acc ++ dat = out) ->
  (forall mbi s2,
     (mbi, s2) = build_bl_tree (build_tree TK_D (build_tree TK_L ts)) ->
     exists delta,
       bw_stream (dyn_bw last mbi s2) = bw_stream (ts_bw ts) ++ delta
       /\ bw_wf (dyn_bw last mbi s2)
       /\ (forall W suffix, blk_syms_ok_b W (delta ++ suffix)
                            = J1Frame.syms_within_b W (map tok_to_lz toks ++ [LzEnd]))) ->
  bw_wf (ts_bw (snd (tr_flush_block buf stored_len last level strat dtype ts)))
  /\ forall delta,
       bw_stream (ts_bw (snd (tr_flush_block buf stored_len last level strat dtype ts)))
         = bw_stream (ts_bw ts) ++ delta ->
       forall W suffix, ToksWin W toks -> blk_syms_ok_b W (delta ++ suffix) = true.
Proof.
  intros buf stored_len last level strat dtype ts toks acc out
         Hlevel Hwf Hl Hbuf Henc Hres Hstored Hdyn.
  unfold tr_flush_block. cbv zeta.
  rewrite (proj2 (Z.ltb_lt 0 level) Hlevel).
  cbv iota.
  destruct (build_bl_tree (build_tree TK_D (build_tree TK_L ts)))
    as [mbi s2] eqn:EP.
  cbn [fst snd].
  assert (HF : TFrame s2 ts).
  { assert (Es2 : s2 = snd (build_bl_tree (build_tree TK_D
                             (build_tree TK_L ts))))
      by (rewrite EP; reflexivity).
    rewrite Es2.
    eapply tframe_trans; [apply build_bl_tree_frame|].
    eapply tframe_trans; apply build_tree_frame. }
  destruct HF as (Fsb & Fsn & Fbw & Fm).
  assert (Einit : forall X, ts_bw (init_block X) = ts_bw X)
    by (intro X; reflexivity).
  (* the static arm: its delta and its symbol half, shared by both [buf] cases *)
  assert (Hstat : exists d0,
      bw_stream (compress_block (ts_symbuf s2) (ts_symnext s2) static_ltree static_dtree
                   (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw s2)))
        = bw_stream (ts_bw ts) ++ d0
      /\ bw_wf (compress_block (ts_symbuf s2) (ts_symnext s2) static_ltree static_dtree
                  (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw s2)))
      /\ (forall W suffix, blk_syms_ok_b W (d0 ++ suffix)
                           = J1Frame.syms_within_b W (map tok_to_lz toks ++ [LzEnd]))).
  { destruct (static_arm_dec_blk (ts_symbuf s2) (ts_symnext s2) toks
                (ts_bw s2) last acc out
                ltac:(rewrite Fbw; exact Hwf) Hl
                ltac:(rewrite Fsb, Fsn; exact Hbuf) Henc Hres)
      as (d0 & Hs0 & Hw0 & _ & _).
    exists d0. split; [rewrite Hs0, Fbw; reflexivity|]. split; [exact Hw0|].
    exact (static_arm_syms (ts_symbuf s2) (ts_symnext s2) toks (ts_bw s2) last
             ltac:(rewrite Fbw; exact Hwf) Hl ltac:(rewrite Fsb, Fsn; exact Hbuf) Henc d0 Hs0). }
  destruct buf as [dat|].
  - destruct (Z.leb (stored_len + 4)
                (if (Z.leb (u64 (ts_statlen s2 + 3 + 7) / 8)
                       (u64 (ts_optlen s2 + 3 + 7) / 8))
                    || (Z.eqb strat Z_FIXED)
                 then u64 (ts_statlen s2 + 3 + 7) / 8
                 else u64 (ts_optlen s2 + 3 + 7) / 8)) eqn:Eguard.
    + (* ---- STORED ---- *)
      cbv iota.
      assert (Hstored' := Hstored dat eq_refl).
      try rewrite EP in Hstored'. cbn [snd] in Hstored'.
      destruct (Hstored' Eguard) as (Hlen & Hrange & Hbytes & Hout).
      clear Hstored'.
      destruct (tr_stored_block_stream dat stored_len last s2
                  ltac:(rewrite Fbw; exact Hwf) ltac:(destruct Hl; lia) Hrange)
        as (pad & _ & Hs).
      destruct (tr_stored_block_dec_blk dat stored_len last s2
                  ltac:(rewrite Fbw; exact Hwf) Hl Hlen Hrange Hbytes)
        as (_ & _ & Hw & _).
      set (s4 := tr_stored_block dat stored_len last s2) in *.
      rewrite Fbw in Hs.
      destruct Hl; subst last.
      * cbn [Z.eqb]. cbv iota.
        rewrite Einit.
        split; [exact Hw|].
        intros delta Htot W suffix _.
        rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
        rewrite <- app_assoc.
        apply blk_syms_ok_stored. left; reflexivity.
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw].
        rewrite Einit.
        split; [apply bw_windup_wf|].
        intros delta Htot W suffix _.
        rewrite (bw_windup_stream (ts_bw s4) Hw), Hs, <- !app_assoc in Htot.
        apply app_inv_head in Htot. subst delta.
        rewrite <- !app_assoc.
        apply blk_syms_ok_stored. right; reflexivity.
    + cbv iota.
      destruct (Z.eqb (u64 (ts_statlen s2 + 3 + 7) / 8)
                  (if (Z.leb (u64 (ts_statlen s2 + 3 + 7) / 8)
                         (u64 (ts_optlen s2 + 3 + 7) / 8))
                      || (Z.eqb strat Z_FIXED)
                   then u64 (ts_statlen s2 + 3 + 7) / 8
                   else u64 (ts_optlen s2 + 3 + 7) / 8)).
      * (* ---- STATIC ---- *)
        cbv iota.
        destruct Hstat as (d0 & Hs & Hw & Hy).
        set (b4 := compress_block (ts_symbuf s2) (ts_symnext s2)
                   static_ltree static_dtree
                   (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3
                      (ts_bw s2))) in *.
        destruct Hl; subst last.
        -- cbn [Z.eqb]. cbv iota.
           cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
           split; [exact Hw|].
           intros delta Htot W suffix HT.
           rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
           rewrite Hy. exact HT.
        -- cbn [Z.eqb]. cbv iota.
           cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
           split; [apply bw_windup_wf|].
           intros delta Htot W suffix HT.
           rewrite (bw_windup_stream b4 Hw), Hs, <- !app_assoc in Htot.
           apply app_inv_head in Htot. subst delta.
           rewrite <- app_assoc, Hy. exact HT.
      * (* ---- DYNAMIC ---- *)
        cbv iota.
        destruct (Hdyn mbi s2 ltac:(try rewrite EP; reflexivity))
          as (d0 & Hs & Hw & Hy).
        change (compress_block (ts_symbuf s2) (ts_symnext s2)
                (ts_trees s2 TK_L) (ts_trees s2 TK_D)
                (send_all_trees (ts_maxcode s2 TK_L + 1)
                   (ts_maxcode s2 TK_D + 1) (mbi + 1)
                   (set_bw (bw_send_bits (Z.shiftl DYN_TREES 1 + last) 3
                      (ts_bw s2)) s2)))
          with (dyn_bw last mbi s2).
        destruct Hl; subst last.
        -- cbn [Z.eqb]. cbv iota.
           cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
           split; [exact Hw|].
           intros delta Htot W suffix HT.
           rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
           rewrite Hy. exact HT.
        -- cbn [Z.eqb]. cbv iota.
           cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
           split; [apply bw_windup_wf|].
           intros delta Htot W suffix HT.
           rewrite (bw_windup_stream (dyn_bw 1 mbi s2) Hw), Hs, <- !app_assoc in Htot.
           apply app_inv_head in Htot. subst delta.
           rewrite <- app_assoc, Hy. exact HT.
  - cbv iota.
    destruct (Z.eqb (u64 (ts_statlen s2 + 3 + 7) / 8)
                (if (Z.leb (u64 (ts_statlen s2 + 3 + 7) / 8)
                       (u64 (ts_optlen s2 + 3 + 7) / 8))
                    || (Z.eqb strat Z_FIXED)
                 then u64 (ts_statlen s2 + 3 + 7) / 8
                 else u64 (ts_optlen s2 + 3 + 7) / 8)).
    + (* STATIC *)
      cbv iota.
      destruct Hstat as (d0 & Hs & Hw & Hy).
      set (b4 := compress_block (ts_symbuf s2) (ts_symnext s2)
                   static_ltree static_dtree
                   (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3
                      (ts_bw s2))) in *.
      destruct Hl; subst last.
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
        split; [exact Hw|].
        intros delta Htot W suffix HT.
        rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
        rewrite Hy. exact HT.
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
        split; [apply bw_windup_wf|].
        intros delta Htot W suffix HT.
        rewrite (bw_windup_stream b4 Hw), Hs, <- !app_assoc in Htot.
        apply app_inv_head in Htot. subst delta.
        rewrite <- app_assoc, Hy. exact HT.
    + (* DYNAMIC *)
      cbv iota.
      destruct (Hdyn mbi s2 ltac:(try rewrite EP; reflexivity))
        as (d0 & Hs & Hw & Hy).
      change (compress_block (ts_symbuf s2) (ts_symnext s2)
                (ts_trees s2 TK_L) (ts_trees s2 TK_D)
                (send_all_trees (ts_maxcode s2 TK_L + 1)
                   (ts_maxcode s2 TK_D + 1) (mbi + 1)
                   (set_bw (bw_send_bits (Z.shiftl DYN_TREES 1 + last) 3
                      (ts_bw s2)) s2)))
        with (dyn_bw last mbi s2).
      destruct Hl; subst last.
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
        split; [exact Hw|].
        intros delta Htot W suffix HT.
        rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
        rewrite Hy. exact HT.
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
        split; [apply bw_windup_wf|].
        intros delta Htot W suffix HT.
        rewrite (bw_windup_stream (dyn_bw 1 mbi s2) Hw), Hs, <- !app_assoc in Htot.
        apply app_inv_head in Htot. subst delta.
        rewrite <- app_assoc, Hy. exact HT.
Qed.

(** G3Event.flush_block_only_bits for the symbol half. *)
Theorem flush_block_only_syms : forall g wrap done ev,
  EvOk g wrap done ev ->
  0 < dg_level g ->
  ZR_SpanGuard ev ->
  Forall (fun b => 0 <= b < 256) done ->
  bw_wf (ts_bw (d_ts (fe_s ev))) ->
  (forall mbi s2,
     (mbi, s2) = build_bl_tree (build_tree TK_D
                    (build_tree TK_L (d_ts (fe_s ev)))) ->
     exists delta,
       bw_stream (dyn_bw (fe_last ev) mbi s2)
         = bw_stream (ts_bw (d_ts (fe_s ev))) ++ delta
       /\ bw_wf (dyn_bw (fe_last ev) mbi s2)
       /\ (forall W suffix, blk_syms_ok_b W (delta ++ suffix)
                            = J1Frame.syms_within_b W (map tok_to_lz (fe_toks ev) ++ [LzEnd]))) ->
  forall delta,
    dst_stream (flush_block_only (fe_last ev) (fe_s ev)) = dst_stream (fe_s ev) ++ delta ->
    forall W suffix, ToksWin W (fe_toks ev) -> blk_syms_ok_b W (delta ++ suffix) = true.
Proof.
  intros g wrap done ev HE Hlevel Hspan Hbytes Hwf Hdyn.
  destruct HE as (Ecfg & Ewrap & Hbuf & Hfreq & Henc & Hsn & Hse & Hend
                  & Hres & Hspan_eq & Hwin & Hlast01).
  set (s := fe_s ev) in *.
  set (bs := ls_blockstart (d_ls s)) in *.
  set (slen := ls_strstart (d_ls s) - bs) in *.
  assert (Hl : fe_last ev = 0 \/ fe_last ev = 1) by lia.
  assert (Hslen : slen = fe_end ev - fe_start ev) by lia.
  assert (Hslen0 : 0 <= slen) by lia.
  assert (Hsplit : firstn (Z.to_nat (fe_start ev)) done
                     ++ firstn (Z.to_nat (fe_end ev - fe_start ev))
                          (skipn (Z.to_nat (fe_start ev)) done)
                   = firstn (Z.to_nat (fe_end ev)) done).
  { rewrite <- firstn_split.
    f_equal. lia. }
  assert (HstoredF : forall dat,
            (if Z.leb 0 bs
             then Some (win_take (ls_window (d_ls s)) bs slen) else None)
            = Some dat ->
            Z.leb (slen + 4)
              (if (Z.leb (u64 (ts_statlen (snd (build_bl_tree
                            (build_tree TK_D (build_tree TK_L (d_ts s)))))
                          + 3 + 7) / 8)
                     (u64 (ts_optlen (snd (build_bl_tree
                            (build_tree TK_D (build_tree TK_L (d_ts s)))))
                          + 3 + 7) / 8))
                  || (Z.eqb (dg_strategy (d_cfg s)) Z_FIXED)
               then u64 (ts_statlen (snd (build_bl_tree
                      (build_tree TK_D (build_tree TK_L (d_ts s)))))
                    + 3 + 7) / 8
               else u64 (ts_optlen (snd (build_bl_tree
                      (build_tree TK_D (build_tree TK_L (d_ts s)))))
                    + 3 + 7) / 8) = true ->
            slen = zlen dat /\ 0 <= slen < 65536
            /\ Forall (fun b => 0 <= b < 256) dat
            /\ firstn (Z.to_nat (fe_start ev)) done ++ dat
               = firstn (Z.to_nat (fe_end ev)) done).
  { intros dat Edat Hguard.
    destruct (Z.leb_spec 0 bs) as [Hbs0|Hbs0]; [|discriminate].
    injection Edat as Edat. subst dat.
    pose proof (Hwin Hbs0) as Hdat.
    pose proof (Hspan Hbs0 Hguard) as Hspan'.
    split; [symmetry; apply win_take_zlen; exact Hslen0|].
    split; [lia|].
    split.
    - rewrite Hdat.
      apply forall_firstn_b, forall_skipn_b. exact Hbytes.
    - rewrite Hdat. exact Hsplit. }
  destruct (tr_flush_block_syms
              (if Z.leb 0 bs
               then Some (win_take (ls_window (d_ls s)) bs slen) else None)
              slen (fe_last ev) (dg_level (d_cfg s)) (dg_strategy (d_cfg s))
              (zs_datatype (d_strm s)) (d_ts s) (fe_toks ev)
              (firstn (Z.to_nat (fe_start ev)) done)
              (firstn (Z.to_nat (fe_end ev)) done)
              ltac:(rewrite Ecfg; exact Hlevel)
              Hwf Hl Hbuf Henc Hres HstoredF Hdyn)
    as (Hw & Hh).
  unfold flush_block_only. cbv zeta.
  fold s bs slen.
  set (r := tr_flush_block
              (if Z.leb 0 bs
               then Some (win_take (ls_window (d_ls s)) bs slen) else None)
              slen (fe_last ev) (dg_level (d_cfg s)) (dg_strategy (d_cfg s))
              (zs_datatype (d_strm s)) (d_ts s)) in *.
  set (s2d := setD_ls (setL_blockstart (ls_strstart (d_ls s)) (d_ls s))
                (setD_ts (snd r)
                   (setD_strm (setZ_datatype (fst r) (d_strm s)) s))).
  assert (E2ts : d_ts s2d = snd r) by reflexivity.
  assert (E2out : zs_out (d_strm s2d) = zs_out (d_strm s)) by reflexivity.
  assert (Hw2 : bw_wf (ts_bw (d_ts s2d))) by (rewrite E2ts; exact Hw).
  destruct (flush_pending_stream s2d Hw2) as [Sfp _].
  intros delta Htot W suffix HT.
  apply (Hh delta); [|exact HT].
  rewrite Sfp in Htot. unfold dst_stream in Htot.
  rewrite E2ts, E2out, <- app_assoc in Htot.
  exact (app_inv_head _ _ _ Htot).
Qed.

(** ZREmitBody.event_bits with J1's whole block check of the same delta, given the tokens' window check. *)
Lemma blk_event_bits : forall g wrap done ev,
  0 < dg_level g ->
  EvOk g wrap done ev ->
  ZR_SpanGuard ev ->
  ZR_DynEntry (d_ts (fe_s ev)) ->
  Forall (fun b => 0 <= b < 256) done ->
  bw_wf (ts_bw (d_ts (fe_s ev))) ->
  exists delta,
    dst_stream (flush_block_only (fe_last ev) (fe_s ev))
      = dst_stream (fe_s ev) ++ delta
    /\ bw_wf (ts_bw (d_ts (flush_block_only (fe_last ev) (fe_s ev))))
    /\ (fe_last ev = 0 -> EvBits done ev delta)
    /\ (fe_last ev = 1 ->
        EvBitsFin done ev delta
        /\ (length (dst_stream (flush_block_only (fe_last ev) (fe_s ev)))
            mod 8 = 0)%nat)
    /\ (forall W suffix, ToksWin W (fe_toks ev) -> J1Frame.blk_ok_b W (delta ++ suffix) = true).
Proof.
  intros g wrap done ev Hlvl HE Hspan Hdyn Hbytes Hwf.
  pose proof HE as HE'.
  destruct HE' as (Ecfg & Ewrap & Hbuf & Hfrq & Henc & Hsn & Hrange & Hendle
                   & Hres & Hspaneq & Hwin & Hl01).
  pose proof Hdyn as Hdyn'.
  destruct Hdyn' as (D1 & D2 & D3 & D4 & D5 & D6 & D7 & D8 & D9 & D10).
  assert (Hdynhyp : forall mbi s2,
      (mbi, s2) = build_bl_tree (build_tree TK_D
                     (build_tree TK_L (d_ts (fe_s ev)))) ->
      exists delta,
        bw_stream (dyn_bw (fe_last ev) mbi s2)
          = bw_stream (ts_bw (d_ts (fe_s ev))) ++ delta
        /\ bw_wf (dyn_bw (fe_last ev) mbi s2)
        /\ (forall W suffix, blk_syms_ok_b W (delta ++ suffix)
                             = J1Frame.syms_within_b W (map tok_to_lz (fe_toks ev) ++ [LzEnd]))).
  { intros mbi s2 Epair.
    assert (Es2 : s2 = snd (build_bl_tree (build_tree TK_D
                             (build_tree TK_L (d_ts (fe_s ev))))))
      by (rewrite <- Epair; reflexivity).
    destruct (dyn_arm_syms (d_ts (fe_s ev)) (fe_toks ev) (fe_last ev)
                (firstn (Z.to_nat (fe_start ev)) done)
                (firstn (Z.to_nat (fe_end ev)) done) mbi s2
                Epair Hwf ltac:(lia) Hbuf Hfrq Henc Hres
                D1 D2 D3 D4 D5 D6 D7 D8
                ltac:(rewrite Es2; exact D9)
                ltac:(rewrite Es2; exact D10))
      as (delta & Hs & Hw & _ & _ & Hy).
    exists delta. exact (conj Hs (conj Hw Hy)). }
  destruct (hdr_event_bits g wrap done ev Hlvl HE Hspan Hdyn Hbytes Hwf)
    as (delta & Hdst & Hwf' & H0 & H1 & Hh).
  exists delta.
  split; [exact Hdst|]. split; [exact Hwf'|]. split; [exact H0|]. split; [exact H1|].
  intros W suffix HT.
  apply blk_ok_b_of_halves; [exact (Hh suffix)|].
  exact (flush_block_only_syms g wrap done ev HE Hlvl Hspan Hbytes Hwf Hdynhyp delta Hdst W suffix HT).
Qed.

(** One 0-final block's wire facts with J1's block check at [W]. *)
Definition EvBitsW (W : Z) (done : list Z) (ev : FlushEv) (delta : list bool) : Prop :=
  EvBits done ev delta /\ (forall suffix, J1Frame.blk_ok_b W (delta ++ suffix) = true).

Lemma evbitsw_evbits : forall W done evs deltas,
  Forall2 (EvBitsW W done) evs deltas -> Forall2 (EvBits done) evs deltas.
Proof.
  intros W done evs deltas H. induction H as [|ev d evs ds Hb Hr IH]; constructor; [exact (proj1 Hb) | exact IH].
Qed.

(** ZREmitBody.chain_bits (one call) with J1's block checks. *)
Lemma blk_chain_bits : forall W g wrap done evs bw out avo bw' out' avo',
  0 < dg_level g ->
  Forall (EvOk g wrap done) evs ->
  Forall (fun e => fe_last e = 0) evs ->
  Forall ZR_SpanGuard evs ->
  Forall (fun e => ZR_DynEntry (d_ts (fe_s e))) evs ->
  Forall (fun e => ToksWin W (fe_toks e)) evs ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChain evs bw out avo bw' out' avo' ->
  bw_wf bw ->
  exists deltas,
    Forall2 (EvBitsW W done) evs deltas
    /\ bw_wf bw'.
Proof.
  intros W g wrap done evs; induction evs as [|ev evs IH];
    intros bw out avo bw' out' avo' Hlvl HO H0 HS HD HT Hbytes HC Hwf.
  - cbn [EvChain] in HC. destruct HC as (-> & _ & _).
    exists []. split; [constructor | exact Hwf].
  - cbn [EvChain] in HC.
    destruct HC as (Hb & Ho & Ha & HC).
    destruct (blk_event_bits g wrap done ev Hlvl
                (Forall_inv HO) (Forall_inv HS) (Forall_inv HD) Hbytes
                ltac:(rewrite Hb; exact Hwf))
      as (delta & Hdst & Hwf' & HB0 & _ & Hk).
    destruct (IH _ _ _ _ _ _ Hlvl
                (Forall_inv_tail HO) (Forall_inv_tail H0)
                (Forall_inv_tail HS) (Forall_inv_tail HD) (Forall_inv_tail HT) Hbytes HC Hwf')
      as (deltas & HF2 & Hwfend).
    exists (delta :: deltas).
    split; [|exact Hwfend].
    constructor; [split; [apply HB0; exact (Forall_inv H0) | intro suffix; exact (Hk W suffix (Forall_inv HT))]
                 | exact HF2].
Qed.

(** M1Fold.chain_bitsS (a session) with J1's block checks. *)
Lemma blk_chain_bitsS : forall W wrap done evs bw out bw' out',
  Forall (m1_ev_dec wrap done) evs ->
  Forall (fun e => fe_last e = 0) evs ->
  Forall (fun e => ToksWin W (fe_toks e)) evs ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChainS evs bw out bw' out' ->
  bw_wf bw ->
  exists deltas, Forall2 (EvBitsW W done) evs deltas /\ bw_wf bw'.
Proof.
  intros W wrap done evs; induction evs as [|ev evs IH]; intros bw out bw' out' HO H0 HT Hbytes HC Hwf.
  - cbn [EvChainS] in HC. exists []. split; [constructor | exact (bwo_eq_wf _ _ _ _ HC Hwf)].
  - cbn [EvChainS] in HC. destruct HC as (Hb & HC).
    destruct (Forall_inv HO) as (HE & Hl & HS & HD).
    destruct (blk_event_bits (d_cfg (fe_s ev)) wrap done ev Hl HE HS HD Hbytes (bwo_eq_wf _ _ _ _ Hb Hwf))
      as (delta & Hdst & Hwf' & HB0 & _ & Hk).
    destruct (IH _ _ _ _ (Forall_inv_tail HO) (Forall_inv_tail H0) (Forall_inv_tail HT) Hbytes HC Hwf')
      as (deltas & HF2 & Hwfend).
    exists (delta :: deltas). split; [|exact Hwfend].
    constructor; [split; [apply HB0; exact (Forall_inv H0) | intro suffix; exact (Hk W suffix (Forall_inv HT))]
                 | exact HF2].
Qed.

(* ==========================================================================
   The threading at any W.
   ========================================================================== *)

Lemma bokw_prefix :
  forall W evs0 deltas0 done p0 p1 sufT d0,
  Forall2 (EvBitsW W done) evs0 deltas0 ->
  DstChain evs0 d0 (d0 ++ concat deltas0) ->
  EvTile evs0 p0 p1 ->
  ((length d0 + (length (concat deltas0) + length sufT)) mod 8 = 0)%nat ->
  (forall fuel, (length sufT < fuel)%nat ->
     J1Frame.blocks_ok_fuel fuel W sufT (firstn (Z.to_nat p1) done) = true) ->
  forall fuel, (length (concat deltas0 ++ sufT) < fuel)%nat ->
    J1Frame.blocks_ok_fuel fuel W (concat deltas0 ++ sufT) (firstn (Z.to_nat p0) done) = true.
Proof.
  intros W evs0; induction evs0 as [|ev r IH];
    intros deltas0 done p0 p1 sufT d0 HF HD HT Hpar Hk fuel Hfuel.
  - inversion HF; subst deltas0.
    cbn [EvTile] in HT. subst p1.
    cbn [concat app] in *. exact (Hk fuel Hfuel).
  - inversion HF as [|ev' delta r' deltas' HBW HF' Ee Ed]; subst.
    cbn [DstChain] in HD. destruct HD as (Hd0 & HD').
    cbn [EvTile] in HT. destruct HT as (Hstart & HT').
    destruct HBW as (HB & Hok).
    pose proof HB as (Hdst & Harm).
    cbn [concat]. rewrite <- app_assoc.
    destruct fuel as [|fuel']; [lia|].
    assert (Hstep : dec_blk (delta ++ concat deltas' ++ sufT)
                      (firstn (Z.to_nat p0) done)
                    = Some (false, firstn (Z.to_nat (fe_end ev)) done,
                            concat deltas' ++ sufT)).
    { destruct Harm as [(E0 & Hdec & _)|(E0 & Hmod & Hdec & _)].
      - rewrite <- Hstart. apply Hdec.
      - rewrite <- Hstart. apply Hdec.
        rewrite Hdst, Hd0, length_app in Hmod.
        cbn [concat] in Hpar. rewrite length_app in Hpar.
        apply (mod8_split (length d0 + length delta)).
        + rewrite length_app. lia.
        + exact Hmod. }
    cbn [J1Frame.blocks_ok_fuel].
    rewrite Hstep. cbv beta iota.
    rewrite (Hok _).
    rewrite andb_true_l.
    pose proof (dec_blk_shorter _ _ _ _ _ Hstep) as Hsh.
    apply (IH deltas' done (fe_end ev) p1 sufT (d0 ++ delta) HF').
    + rewrite Hdst, Hd0 in HD'.
      rewrite <- app_assoc. exact HD'.
    + exact HT'.
    + cbn [concat] in Hpar. rewrite length_app in Hpar |- *. lia.
    + exact Hk.
    + rewrite !length_app in Hsh. cbn [concat] in Hfuel. rewrite !length_app in Hfuel.
      rewrite length_app. lia.
Qed.

Lemma bokw_final : forall W done evf deltaf,
  EvBitsFin done evf deltaf ->
  (forall suffix, J1Frame.blk_ok_b W (deltaf ++ suffix) = true) ->
  forall fuel, (length deltaf < fuel)%nat ->
    J1Frame.blocks_ok_fuel fuel W deltaf (firstn (Z.to_nat (fe_start evf)) done) = true.
Proof.
  intros W done evf deltaf HFin Hk fuel Hfuel.
  destruct HFin as (Hdstf & Elast & pad & Hpadlen & Hdecf & _).
  pose proof (Hdecf [] ltac:(reflexivity)) as Hf.
  rewrite !app_nil_r in Hf.
  destruct fuel as [|fuel']; [lia|].
  cbn [J1Frame.blocks_ok_fuel]. rewrite Hf. cbv beta iota.
  pose proof (Hk []) as Hk0. rewrite app_nil_r in Hk0.
  rewrite Hk0. reflexivity.
Qed.

Theorem bokw_events :
  forall W evs0 evf deltas0 deltaf done pend d0,
  Forall2 (EvBitsW W done) evs0 deltas0 ->
  EvBitsFin done evf deltaf ->
  (forall suffix, J1Frame.blk_ok_b W (deltaf ++ suffix) = true) ->
  DstChain (evs0 ++ [evf]) d0 ((d0 ++ concat deltas0) ++ deltaf) ->
  EvTile (evs0 ++ [evf]) 0 pend ->
  ((length d0 + (length (concat deltas0) + length deltaf)) mod 8 = 0)%nat ->
  J1Frame.blocks_ok_b W (concat deltas0 ++ deltaf) = true.
Proof.
  intros W evs0 evf deltas0 deltaf done pend d0 HF HFin Hkf HD HT Hpar.
  assert (Hsplit : forall (l : list FlushEv) d p dd,
      DstChain (l ++ [evf]) d dd ->
      EvTile (l ++ [evf]) p pend ->
      exists dmid pmid,
        DstChain l d dmid
        /\ dst_stream (fe_s evf) = dmid
        /\ EvTile l p pmid
        /\ fe_start evf = pmid
        /\ fe_end evf = pend).
  { clear HF HFin HD HT Hpar Hkf.
    induction l as [|ev r IH]; intros d p dd HD HT.
    - cbn [DstChain app EvTile] in HD, HT.
      destruct HD as (Hfe & Hend).
      destruct HT as (Hst & Hpe).
      exists d, p.
      cbn [DstChain EvTile].
      repeat split; try assumption; try reflexivity.
      symmetry; assumption.
    - cbn [DstChain app EvTile] in HD, HT.
      destruct HD as (Hfe & HD').
      destruct HT as (Hst & HT').
      destruct (IH _ _ _ HD' HT') as (dmid & pmid & H1 & H2 & H3 & H4 & H5).
      exists dmid, pmid.
      cbn [DstChain EvTile].
      repeat split; assumption. }
  destruct (Hsplit evs0 d0 0 _ HD HT)
    as (dmid & pmid & HD0 & Hdmid & HT0 & Hpmid & Hpendf).
  assert (Edmid : dmid = d0 ++ concat deltas0).
  { pose proof (evbitsw_evbits _ _ _ _ HF) as HFb.
    clear -HD0 HFb.
    revert deltas0 d0 HFb HD0.
    induction evs0 as [|ev r IH]; intros deltas0 d0 HF HD0.
    - inversion HF; subst. cbn [DstChain] in HD0. subst dmid.
      cbn [concat]. now rewrite app_nil_r.
    - inversion HF as [|? ? ? ? HB HF']; subst.
      cbn [DstChain] in HD0. destruct HD0 as (Hfe & HD').
      destruct HB as (Hdst & _).
      rewrite Hdst, Hfe in HD'.
      pose proof (IH _ _ HF' HD') as H.
      cbn [concat]. rewrite app_assoc. exact H. }
  unfold J1Frame.blocks_ok_b.
  replace (@nil Z) with (firstn (Z.to_nat 0) done) by reflexivity.
  apply (bokw_prefix W evs0 deltas0 done 0 pmid deltaf d0 HF).
  - rewrite <- Edmid. exact HD0.
  - exact HT0.
  - exact Hpar.
  - intros fuel Hfu. rewrite <- Hpmid. exact (bokw_final W done evf deltaf HFin Hkf fuel Hfu).
  - lia.
Qed.

(* ==========================================================================
   The faces at any window.
   ========================================================================== *)

(** The one-call faces at any W: [body_decodes]' premises plus every event's tokens' window check. *)
Theorem body_blocks_ok_w : forall W g wrap x sd s' evs0 evf body hdr,
  Forall (fun e => ToksWin W (fe_toks e)) (evs0 ++ [evf]) ->
  0 < dg_level g ->
  Forall (fun b => 0 <= b < 256) x ->
  Forall (EvOk g wrap (zs_done (d_strm s'))) (evs0 ++ [evf]) ->
  EvChain (evs0 ++ [evf]) (ts_bw (d_ts sd)) (zs_out (d_strm sd))
          (zs_availout (d_strm sd))
          (ts_bw (d_ts s')) (zs_out (d_strm s'))
          (zs_availout (d_strm s')) ->
  zs_out (d_strm sd) = hdr ->
  bw_out (ts_bw (d_ts sd)) = [] ->
  bw_valid (ts_bw (d_ts sd)) = 0 ->
  bw_buf (ts_bw (d_ts sd)) = 0 ->
  0 <= zs_availout (d_strm sd) ->
  Forall (fun e => fe_last e = 0) evs0 ->
  fe_last evf = 1 ->
  EvTile (evs0 ++ [evf]) 0 (zlen (zs_done (d_strm s'))) ->
  zs_done (d_strm s') = x ->
  zs_out (d_strm s') = hdr ++ body ->
  1 <= zs_availout (d_strm s') ->
  Forall ZR_SpanGuard (evs0 ++ [evf]) ->
  Forall (fun e => ZR_DynEntry (d_ts (fe_s e))) (evs0 ++ [evf]) ->
  J1Frame.blocks_ok_b W (bytes_bits body) = true.
Proof.
  intros W g wrap x sd s' evs0 evf body hdr HTW
         Hlvl Hx HO HC Houtsd Hbwsd Hbvsd Hbufsd Havosd0
         H0s Hl1 HT Edone Eout' Havo4 HS HD.
  assert (Hbytes : Forall (fun b => 0 <= b < 256) (zs_done (d_strm s')))
    by (rewrite Edone; exact Hx).
  assert (Hwf0 : bw_wf (ts_bw (d_ts sd))).
  { unfold bw_wf. rewrite Hbvsd, Hbufsd.
    change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  apply Forall_app in HO; destruct HO as [HO0 HOf].
  apply Forall_app in HS; destruct HS as [HS0 HSf].
  apply Forall_app in HD; destruct HD as [HD0 HDf].
  apply Forall_app in HTW; destruct HTW as [HTW0 HTWf].
  apply Forall_inv in HOf. apply Forall_inv in HSf. apply Forall_inv in HDf. apply Forall_inv in HTWf.
  destruct (evchain_snoc_last _ _ _ _ _ _ _ _ HC) as (Ebw' & Eout2 & Eavo2).
  rewrite Hl1 in Ebw', Eout2, Eavo2.
  assert (Hchain0 : exists bwm outm avom,
      EvChain evs0 (ts_bw (d_ts sd)) (zs_out (d_strm sd))
              (zs_availout (d_strm sd)) bwm outm avom
      /\ ts_bw (d_ts (fe_s evf)) = bwm
      /\ zs_out (d_strm (fe_s evf)) = outm
      /\ zs_availout (d_strm (fe_s evf)) = avom).
  { clear -HC.
    revert HC.
    generalize (ts_bw (d_ts sd)) (zs_out (d_strm sd))
               (zs_availout (d_strm sd)).
    induction evs0 as [|e r IH]; intros bw out avo HC.
    - cbn [app EvChain] in HC.
      destruct HC as (Hb & Ho & Ha & _).
      exists bw, out, avo.
      split; [cbn [EvChain]; auto|auto].
    - cbn [app EvChain] in HC.
      destruct HC as (Hb & Ho & Ha & HC).
      destruct (IH _ _ _ HC) as (bwm & outm & avom & HC0 & E1 & E2 & E3).
      exists bwm, outm, avom.
      split; [|auto].
      cbn [EvChain]. auto. }
  destruct Hchain0 as (bwm & outm & avom & HC0 & Ebwm & Eoutm & Eavom).
  destruct (blk_chain_bits W g wrap (zs_done (d_strm s')) evs0 _ _ _ _ _ _
              Hlvl HO0 H0s HS0 HD0 HTW0 Hbytes HC0 Hwf0)
    as (deltas0 & HF2 & Hwfm).
  destruct (blk_event_bits g wrap (zs_done (d_strm s')) evf Hlvl
              HOf HSf HDf
              Hbytes ltac:(rewrite Ebwm; exact Hwfm))
    as (deltaf & Hdstf & _ & _ & HB1 & Hkf).
  destruct (HB1 Hl1) as (HFin & Hmod).
  rewrite Hl1 in Hdstf, Hmod.
  pose proof (evchain_dst _ _ _ _ _ _ _ HC) as HDC.
  pose proof (evchain_dst _ _ _ _ _ _ _ HC0) as HDC0.
  assert (Edmid : bytes_bits outm ++ bw_stream bwm
                  = dst_stream (fe_s evf))
    by (unfold dst_stream; rewrite Ebwm, Eoutm; reflexivity).
  assert (Emid : dst_stream (fe_s evf)
                 = (bytes_bits (zs_out (d_strm sd))
                    ++ bw_stream (ts_bw (d_ts sd))) ++ concat deltas0).
  { rewrite <- Edmid.
    exact (dstchain_concat _ _ _ _ _ (evbitsw_evbits _ _ _ _ HF2) HDC0). }
  assert (Edend : bytes_bits (zs_out (d_strm s')) ++ bw_stream (ts_bw (d_ts s'))
                  = dst_stream (fe_s evf) ++ deltaf).
  { rewrite <- Hdstf.
    unfold dst_stream. rewrite Ebw', Eout2. reflexivity. }
  assert (Ed0 : bytes_bits (zs_out (d_strm sd)) ++ bw_stream (ts_bw (d_ts sd))
                = bytes_bits hdr).
  { rewrite Houtsd. unfold bw_stream.
    rewrite Hbwsd, Hbvsd. rewrite zwrite_0.
    cbn [bytes_bits app]. rewrite !app_nil_r. reflexivity. }
  assert (Hsnap0 : 0 <= zs_availout (d_strm (fe_s evf))).
  { pose proof (evchain_snapshots_avo _ _ _ _ _ _ _ Havosd0 HC) as HFa.
    apply Forall_app in HFa. destruct HFa as [_ HFa].
    apply Forall_inv in HFa. exact HFa. }
  assert (Hbw' : bw_out (ts_bw (d_ts s')) = []).
  { rewrite Ebw'.
    destruct (flush_block_only_shape 1 (fe_s evf) Hsnap0)
      as (mv & _ & _ & _ & Hd).
    apply Hd. rewrite <- Eavo2. lia. }
  assert (Hbv' : bw_valid (ts_bw (d_ts s')) = 0).
  { rewrite Ebw'. apply flush_block_only_last_valid.
    destruct HOf as (Hcf & _). rewrite Hcf. exact Hlvl. }
  assert (Ebits : bytes_bits body = concat deltas0 ++ deltaf).
  { assert (E1 : bytes_bits (zs_out (d_strm s'))
                 ++ bw_stream (ts_bw (d_ts s'))
                 = bytes_bits hdr ++ (concat deltas0 ++ deltaf)).
    { rewrite Edend, Emid, Ed0, <- app_assoc. reflexivity. }
    rewrite Eout' in E1.
    unfold bw_stream in E1.
    rewrite Hbw', Hbv', zwrite_0 in E1.
    cbn [bytes_bits] in E1.
    rewrite app_nil_l, app_nil_r in E1.
    rewrite bytes_bits_app in E1.
    apply app_inv_head in E1.
    exact E1. }
  assert (Hpar : ((length (bytes_bits hdr)
                   + (length (concat deltas0) + length deltaf)) mod 8 = 0)%nat).
  { assert (Etot : dst_stream (flush_block_only 1 (fe_s evf))
                   = bytes_bits hdr ++ (concat deltas0 ++ deltaf)).
    { rewrite Hdstf, Emid, Ed0, <- app_assoc. reflexivity. }
    rewrite Etot in Hmod.
    rewrite !length_app in Hmod.
    exact Hmod. }
  assert (HDCn : DstChain (evs0 ++ [evf]) (bytes_bits hdr)
                   ((bytes_bits hdr ++ concat deltas0) ++ deltaf)).
  { rewrite <- Ed0.
    replace ((bytes_bits (zs_out (d_strm sd))
              ++ bw_stream (ts_bw (d_ts sd))) ++ concat deltas0)
      with (dst_stream (fe_s evf)) by (rewrite Emid; reflexivity).
    replace (dst_stream (fe_s evf) ++ deltaf)
      with (bytes_bits (zs_out (d_strm s'))
            ++ bw_stream (ts_bw (d_ts s'))) by (rewrite Edend; reflexivity).
    exact HDC. }
  rewrite Ebits.
  exact (bokw_events W evs0 evf deltas0 deltaf (zs_done (d_strm s'))
           (zlen (zs_done (d_strm s'))) (bytes_bits hdr)
           HF2 HFin (fun suffix => Hkf W suffix HTWf) HDCn HT Hpar).
Qed.

(** The session fold at any W: M1Fold.m1_fold_strict's premises plus every event's tokens' window check. *)
Theorem m1_fold_blocks_ok_w : forall W wrap done evs0 evf hdr bwE outE,
  Forall (fun e => ToksWin W (fe_toks e)) (evs0 ++ [evf]) ->
  Forall (m1_ev_dec wrap done) (evs0 ++ [evf]) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) evs0 -> fe_last evf = 1 ->
  EvChainS (evs0 ++ [evf]) (mkBW hdr 0 0) [] bwE outE ->
  EvTile (evs0 ++ [evf]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ Forall (fun b => 0 <= b < 256) body
    /\ m1_body_strict body done
    /\ J1Frame.blocks_ok_b W (bytes_bits body) = true.
Proof.
  intros W wrap done evs0 evf hdr bwE outE HTW HO Hbytes Hhb H0s Hl1 HC HT HvE.
  assert (HbE : Forall (fun v => 0 <= v < 256) (outE ++ bw_out bwE))
    by (exact (evchainS_bytes _ _ _ _ _ HC Hhb)).
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  apply Forall_app in HO. destruct HO as [HO0 HOf]. apply Forall_inv in HOf.
  apply Forall_app in HTW. destruct HTW as [HTW0 HTWf]. apply Forall_inv in HTWf.
  destruct HOf as (HEf & Hlf & HSf & HDf).
  destruct (evchainS_snoc _ _ _ _ _ _ HC) as (HC0 & Hend).
  rewrite Hl1 in Hend.
  destruct (blk_chain_bitsS W wrap done evs0 _ _ _ _ HO0 H0s HTW0 Hbytes HC0 Hwf0) as (deltas0 & HF2 & Hwfm).
  destruct (blk_event_bits (d_cfg (fe_s evf)) wrap done evf Hlf HEf HSf HDf Hbytes Hwfm)
    as (deltaf & Hdstf & Hwff & _ & HB1 & Hkf).
  destruct (HB1 Hl1) as (HFin & Hmod).
  rewrite Hl1 in Hdstf, Hmod, Hwff.
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  assert (Emid : dst_stream (fe_s evf) = bytes_bits hdr ++ concat deltas0).
  { rewrite <- Ed0. unfold dst_stream.
    exact (dstchain_concat _ _ _ _ _ (evbitsw_evbits _ _ _ _ HF2) (evchainS_dst _ _ _ _ _ HC0)). }
  assert (Edend : bytes_bits outE ++ bw_stream bwE = dst_stream (fe_s evf) ++ deltaf).
  { rewrite <- Hdstf. unfold dst_stream. symmetry. exact (bwo_eq_dst _ _ _ _ Hend). }
  assert (EbwE : bw_stream bwE = bytes_bits (bw_out bwE)).
  { unfold bw_stream. rewrite HvE, zwrite_0. apply app_nil_r. }
  assert (Eall : bytes_bits (outE ++ bw_out bwE) = bytes_bits hdr ++ (concat deltas0 ++ deltaf)).
  { rewrite bytes_bits_app, <- EbwE, Edend, Emid, <- app_assoc. reflexivity. }
  destruct (bytes_bits_prefix hdr (outE ++ bw_out bwE) _ Hhb HbE Eall) as (body & Eend).
  assert (Ebits : bytes_bits body = concat deltas0 ++ deltaf).
  { rewrite Eend, bytes_bits_app in Eall. exact (app_inv_head _ _ _ Eall). }
  assert (Hpar : ((length (bytes_bits hdr) + (length (concat deltas0) + length deltaf)) mod 8 = 0)%nat).
  { rewrite Hdstf, Emid, <- app_assoc, !length_app in Hmod. exact Hmod. }
  assert (HDCn : DstChain (evs0 ++ [evf]) (bytes_bits hdr) ((bytes_bits hdr ++ concat deltas0) ++ deltaf)).
  { pose proof (evchainS_dst _ _ _ _ _ HC) as HD. rewrite Ed0, Edend, Emid in HD. exact HD. }
  destruct (dec_blocks evs0 evf deltas0 deltaf done 0 (zlen done) (bytes_bits hdr)
              (evbitsw_evbits _ _ _ _ HF2) HFin HDCn HT Hpar)
    as (rem & _ & HdecsG & Hrlen).
  pose proof (HdecsG Gap7Bridge.build_accepts_of_kraft_holds EnoughFitsB14.enough_fits_capped_final) as Hdecs.
  change (Z.to_nat 0) with 0%nat in Hdecs. rewrite firstn_O in Hdecs.
  assert (Efn : firstn (Z.to_nat (zlen done)) done = done).
  { unfold zlen. rewrite Nat2Z.id. apply firstn_all. }
  rewrite Efn in Hdecs.
  exists body. split; [exact Eend|].
  split; [rewrite Eend in HbE; apply Forall_app in HbE; exact (proj2 HbE)|].
  split.
  - exists rem. split; [|exact Hrlen]. rewrite Ebits. exact Hdecs.
  - rewrite Ebits.
    exact (bokw_events W evs0 evf deltas0 deltaf done (zlen done) (bytes_bits hdr)
             HF2 HFin (fun suffix => Hkf W suffix HTWf) HDCn HT Hpar).
Qed.

(** D4b's frame body at any window: the session fold's body is a [J1Body w], given every event's tokens are no
    farther back than [2 ^ j1_weff w] (D2's [WinOkTok] at the event's own [dg_max_dist], weakened). *)
Theorem j1_body_of_fold_w : forall w wrap done evs0 evf hdr bwE outE,
  Forall (fun e => Forall (WinOkTok (2 ^ J1Frame.j1_weff w)) (fe_toks e)) (evs0 ++ [evf]) ->
  Forall (m1_ev_dec wrap done) (evs0 ++ [evf]) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) evs0 -> fe_last evf = 1 ->
  EvChainS (evs0 ++ [evf]) (mkBW hdr 0 0) [] bwE outE ->
  EvTile (evs0 ++ [evf]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ J1Frame.J1Body w body done.
Proof.
  intros w wrap done evs0 evf hdr bwE outE HW HO Hbytes Hhb H0s Hl1 HC HT HvE.
  assert (H0W : 0 <= 2 ^ J1Frame.j1_weff w) by (apply Z.pow_nonneg; lia).
  assert (HTW : Forall (fun e => ToksWin (2 ^ J1Frame.j1_weff w) (fe_toks e)) (evs0 ++ [evf])).
  { apply Forall_impl with (2 := HW). intros e He.
    exact (syms_within_toks _ _ _ (Z.le_refl _) H0W He). }
  destruct (m1_fold_blocks_ok_w (2 ^ J1Frame.j1_weff w) wrap done evs0 evf hdr bwE outE HTW
              HO Hbytes Hhb H0s Hl1 HC HT HvE)
    as (body & Eend & Hb & (rem & E & Hr) & Hok).
  exists body. split; [exact Eend|].
  unfold J1Frame.J1Body.
  split; [exact Hb|].
  split; [|exact Hok].
  exists rem. split; [|exact Hr].
  unfold DeflateSpec.dec_stream_rem.
  exact (Gap7Strict.dec_stream_from_strict_weaken _ _ _ _ E).
Qed.

(** WinOkTok weakens along the bound (for the walks' [dg_max_dist] <= 2 ^ w). *)
Lemma WinOkTok_mono : forall md md' toks, md <= md' -> Forall (WinOkTok md) toks -> Forall (WinOkTok md') toks.
Proof.
  intros md md' toks Hle H. apply Forall_impl with (2 := H). intros [b | len dist] Ht; cbn [WinOkTok] in *; [exact I | lia].
Qed.
