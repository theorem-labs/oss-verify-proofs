(** * ZL2.D5dBody —        D5d: the body deflate writes passes J1's block checker, so it is a [J1Body].

    OWNER: mmap-port (          ; D5d,          ; statement planned in                          s3). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    J1's [blocks_ok_b W] (ZL2/J1Frame) walks the body block by block, as [dec_stream_fuel] walks it, and asks of
    each block [blk_ok_b W] = D6's header half [blk_hdr_ok_b] && the symbol half [blk_syms_ok_b W] (D6Blk.
    blk_ok_b_split).  This file supplies both halves for every block the walks write, and threads them:

    - Section 1, the symbol half at the format's own window: a decoded distance is at most 32768 (RFC 1951's largest
      distance code, 29, is 24577 + 13 extra bits), so at [W >= 32768] the symbol half holds for EVERY block the
      decoder accepts ([blk_syms_ok_of_dec]).  That is window 15, where J1Body's W is 2 ^ 15.  Windows 9..14 need
      the tokens' own distances (D2's WinOkTok); that is a later file, not this one.
    - Section 2, the header half per event: [tr_flush_block_hdr] / [flush_block_only_hdr] are G3Block's
      [tr_flush_block_bits] and G3Event's [flush_block_only_bits] restated for the header half alone; the stored
      and static arms read their 3 header bits (D6Blk.blk_hdr_ok_nondyn), the dynamic arm is D6Arm's
      [dyn_arm_dec_blk_j1].  [hdr_event_bits] is ZREmitBody's [event_bits] with that fact added.
    - Section 3, the threading: [bok_events] is G5Body's [dec_blocks] for [blocks_ok_b].
    - Section 4, the one-call faces (D5): [body_blocks_ok] takes ZREmitBody.body_decodes' premises verbatim and
      concludes [blocks_ok_b W (bytes_bits body) = true]; [j1_body_one_call] concludes [J1Body 15 body x].
    The session fold (D4b) is ZL2/D4bBody.v, which Requires this file; this file Requires nothing from J2M1, so
    it builds in the compress tree's cone as well as in live. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec Deflate Trees CbEmit
  StreamPos CresChain CbFold StoredRt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.BtFrame OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Stored OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Static OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D6Blk D6Arm.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(* ==========================================================================
   1.  The symbol half at W >= 32768, from the decoder alone.
   ========================================================================== *)

(** Every distance code's largest distance, base + 2 ^ extra - 1, is at most 32768. *)
Lemma j1d_dist_tbl_ok :
  forallb (fun i => Z.leb (Z.of_nat (nth i dist_base 0%nat) + 2 ^ Z.of_nat (nth i dist_extra 0%nat)) 32769)
    (seq 0 30) = true.
Proof. vm_compute. reflexivity. Qed.

Lemma j1d_read_extra_dist_le : forall i bits n rem,
  read_extra dist_base dist_extra i bits = Some (n, rem) -> Z.of_nat n <= 32768.
Proof.
  intros i bits n rem H. unfold read_extra in H.
  destruct (nth_error dist_base i) as [b|] eqn:Eb; [|discriminate].
  destruct (nth_error dist_extra i) as [e|] eqn:Ee; [|discriminate].
  destruct (read_bits e bits) as [[v r]|] eqn:Er; [|discriminate].
  injection H as Hn _. subst n.
  pose proof (read_bits_bound _ _ _ _ Er) as Hv.
  assert (Hi : (i < length dist_base)%nat).
  { apply nth_error_Some. rewrite Eb. discriminate. }
  change (length dist_base) with 30%nat in Hi.
  pose proof (proj1 (forallb_forall _ _) j1d_dist_tbl_ok i
                (proj2 (in_seq 30 0 i) ltac:(lia))) as Ht.
  cbv beta in Ht.
  rewrite (nth_error_nth _ _ _ Eb), (nth_error_nth _ _ _ Ee) in Ht.
  apply Z.leb_le in Ht.
  rewrite Nat2Z.inj_add, Z2Nat.id by lia.
  lia.
Qed.

Definition j1d_dist_ok (s : lz_sym) : Prop :=
  match s with LzRef _ d => Z.of_nat d <= 32768 | _ => True end.

Lemma j1d_decode_lit_len_dist : forall ll dl bits s r,
  decode_lit_len ll dl bits = Some (s, r) -> j1d_dist_ok s.
Proof.
  intros ll dl bits s r H. unfold decode_lit_len in H.
  destruct (hdecode (code_table ll 15%nat) bits) as [[sym r1]|]; [|discriminate].
  destruct (Nat.ltb sym 256).
  { injection H as Hs _. subst s. exact I. }
  destruct (Nat.eqb sym 256).
  { injection H as Hs _. subst s. exact I. }
  destruct (read_extra length_base length_extra (sym - 257)%nat r1) as [[len r2]|]; [|discriminate].
  destruct (hdecode (code_table dl 15%nat) r2) as [[dsym r3]|]; [|discriminate].
  destruct (read_extra dist_base dist_extra dsym r3) as [[d r4]|] eqn:E4; [|discriminate].
  injection H as Hs _. subst s. exact (j1d_read_extra_dist_le _ _ _ _ E4).
Qed.

Lemma j1d_decode_symbols_fuel_dist : forall f ll dl bits syms r,
  decode_symbols_fuel f ll dl bits = Some (syms, r) -> Forall j1d_dist_ok syms.
Proof.
  induction f as [|f IH]; intros ll dl bits syms r H; cbn [decode_symbols_fuel] in H; [discriminate|].
  destruct (decode_lit_len ll dl bits) as [[s rem]|] eqn:E; [|discriminate].
  pose proof (j1d_decode_lit_len_dist _ _ _ _ _ E) as Hs.
  destruct (lz_is_end s).
  - injection H as Hy _. subst syms. constructor; [exact Hs | constructor].
  - destruct (decode_symbols_fuel f ll dl rem) as [[syms' rem']|] eqn:E2; [|discriminate].
    injection H as Hy _. subst syms. constructor; [exact Hs | exact (IH _ _ _ _ _ E2)].
Qed.

Lemma j1d_decode_symbols_dist : forall ll dl bits syms r,
  decode_symbols ll dl bits = Some (syms, r) -> Forall j1d_dist_ok syms.
Proof. intros ll dl bits syms r H. exact (j1d_decode_symbols_fuel_dist _ _ _ _ _ _ H). Qed.

Lemma j1d_syms_within_of_dist : forall W syms,
  32768 <= W -> Forall j1d_dist_ok syms -> J1Frame.syms_within_b W syms = true.
Proof.
  intros W syms HW H. unfold J1Frame.syms_within_b. apply forallb_forall. intros s Hin.
  pose proof (proj1 (Forall_forall _ _) H s Hin) as Hs.
  destruct s as [b|len d|]; cbv beta iota; [reflexivity| |reflexivity].
  unfold j1d_dist_ok in Hs. apply Z.leb_le. lia.
Qed.

(** The symbol half of any block the decoder accepts, at the format's window. *)
Lemma blk_syms_ok_of_dec : forall W bits acc res,
  32768 <= W -> dec_blk bits acc = Some res -> blk_syms_ok_b W bits = true.
Proof.
  intros W bits acc res HW H. unfold dec_blk in H. unfold blk_syms_ok_b.
  destruct (read_bits 1%nat bits) as [[bf r1]|]; [|discriminate].
  destruct (read_bits 2%nat r1) as [[bt r2]|]; [|discriminate].
  destruct (Z.eqb bt 0); [reflexivity|].
  destruct (Z.eqb bt 1).
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2) as [[syms r3]|] eqn:E; [|discriminate].
    exact (j1d_syms_within_of_dist W syms HW (j1d_decode_symbols_dist _ _ _ _ _ E)). }
  destruct (Z.eqb bt 2); [|discriminate].
  destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|]; [|discriminate].
  destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E; [|discriminate].
  exact (j1d_syms_within_of_dist W syms HW (j1d_decode_symbols_dist _ _ _ _ _ E)).
Qed.

(* ==========================================================================
   2.  The header half per event.
   ========================================================================== *)

(** G3Block.tr_flush_block_bits for the header half: the same premises, the dynamic arm's hypothesis carrying
    D6's header fact instead of the decode facts.  Every delta the block's stream equation admits passes the
    header half, and the writer stays well-formed. *)
Theorem tr_flush_block_hdr :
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
       /\ (forall suffix, blk_hdr_ok_b (delta ++ suffix) = true)) ->
  bw_wf (ts_bw (snd (tr_flush_block buf stored_len last level strat dtype ts)))
  /\ forall delta,
       bw_stream (ts_bw (snd (tr_flush_block buf stored_len last level strat dtype ts)))
         = bw_stream (ts_bw ts) ++ delta ->
       forall suffix, blk_hdr_ok_b (delta ++ suffix) = true.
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
  (* the static arm's stream, shared by both [buf] cases *)
  assert (Hstat : exists d',
      bw_stream (compress_block (ts_symbuf s2) (ts_symnext s2) static_ltree static_dtree
                   (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw s2)))
        = bw_stream (ts_bw ts) ++ zwrite 3 (Z.shiftl STATIC_TREES 1 + last) ++ d'
      /\ bw_wf (compress_block (ts_symbuf s2) (ts_symnext s2) static_ltree static_dtree
                  (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw s2)))).
  { destruct (bw_send_bits_stream (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw s2)
                ltac:(rewrite Fbw; exact Hwf)
                ltac:(unfold Buf_size; lia)
                ltac:(destruct Hl as [El | El]; rewrite El; vm_compute; (split; [discriminate | reflexivity])))
      as [S0 W0].
    destruct (compress_block_decodes (ts_symbuf s2) (ts_symnext s2) static_ltree static_dtree
                fixed_lit_lengths fixed_dist_lengths 288 30
                (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 (ts_bw s2)) toks acc out
                static_ltree_codes static_dtree_codes ltac:(lia) W0
                ltac:(rewrite Fsb, Fsn; exact Hbuf)
                (cEnc_tok_ok_static toks Henc)
                ltac:(apply lit_coded; lia)
                fixed_lit_valid fixed_dist_valid Henc Hres)
      as (d' & Hs' & Hw' & _).
    exists d'. split; [|exact Hw'].
    rewrite Hs', S0, Fbw, <- app_assoc. reflexivity. }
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
        intros delta Htot suffix.
        rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
        rewrite <- app_assoc.
        apply blk_hdr_ok_nondyn; [left; reflexivity | left; reflexivity].
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw].
        rewrite Einit.
        split; [apply bw_windup_wf|].
        intros delta Htot suffix.
        rewrite (bw_windup_stream (ts_bw s4) Hw), Hs, <- !app_assoc in Htot.
        apply app_inv_head in Htot. subst delta.
        rewrite <- !app_assoc.
        apply blk_hdr_ok_nondyn; [right; reflexivity | left; reflexivity].
    + cbv iota.
      destruct (Z.eqb (u64 (ts_statlen s2 + 3 + 7) / 8)
                  (if (Z.leb (u64 (ts_statlen s2 + 3 + 7) / 8)
                         (u64 (ts_optlen s2 + 3 + 7) / 8))
                      || (Z.eqb strat Z_FIXED)
                   then u64 (ts_statlen s2 + 3 + 7) / 8
                   else u64 (ts_optlen s2 + 3 + 7) / 8)).
      * (* ---- STATIC ---- *)
        cbv iota.
        destruct Hstat as (d' & Hs & Hw).
        set (b4 := compress_block (ts_symbuf s2) (ts_symnext s2)
                   static_ltree static_dtree
                   (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3
                      (ts_bw s2))) in *.
        destruct Hl; subst last.
        -- cbn [Z.eqb]. cbv iota.
           cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
           split; [exact Hw|].
           intros delta Htot suffix.
           rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
           rewrite <- app_assoc.
           apply blk_hdr_ok_nondyn; [left; reflexivity | right; reflexivity].
        -- cbn [Z.eqb]. cbv iota.
           cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
           split; [apply bw_windup_wf|].
           intros delta Htot suffix.
           rewrite (bw_windup_stream b4 Hw), Hs, <- !app_assoc in Htot.
           apply app_inv_head in Htot. subst delta.
           rewrite <- !app_assoc.
           apply blk_hdr_ok_nondyn; [right; reflexivity | right; reflexivity].
      * (* ---- DYNAMIC ---- *)
        cbv iota.
        destruct (Hdyn mbi s2 ltac:(try rewrite EP; reflexivity))
          as (d0 & Hs & Hw & Hh).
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
           intros delta Htot suffix.
           rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
           apply Hh.
        -- cbn [Z.eqb]. cbv iota.
           cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
           split; [apply bw_windup_wf|].
           intros delta Htot suffix.
           rewrite (bw_windup_stream (dyn_bw 1 mbi s2) Hw), Hs, <- !app_assoc in Htot.
           apply app_inv_head in Htot. subst delta.
           rewrite <- app_assoc. apply Hh.
  - cbv iota.
    destruct (Z.eqb (u64 (ts_statlen s2 + 3 + 7) / 8)
                (if (Z.leb (u64 (ts_statlen s2 + 3 + 7) / 8)
                       (u64 (ts_optlen s2 + 3 + 7) / 8))
                    || (Z.eqb strat Z_FIXED)
                 then u64 (ts_statlen s2 + 3 + 7) / 8
                 else u64 (ts_optlen s2 + 3 + 7) / 8)).
    + (* STATIC *)
      cbv iota.
      destruct Hstat as (d' & Hs & Hw).
      set (b4 := compress_block (ts_symbuf s2) (ts_symnext s2)
                   static_ltree static_dtree
                   (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3
                      (ts_bw s2))) in *.
      destruct Hl; subst last.
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
        split; [exact Hw|].
        intros delta Htot suffix.
        rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
        rewrite <- app_assoc.
        apply blk_hdr_ok_nondyn; [left; reflexivity | right; reflexivity].
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
        split; [apply bw_windup_wf|].
        intros delta Htot suffix.
        rewrite (bw_windup_stream b4 Hw), Hs, <- !app_assoc in Htot.
        apply app_inv_head in Htot. subst delta.
        rewrite <- !app_assoc.
        apply blk_hdr_ok_nondyn; [right; reflexivity | right; reflexivity].
    + (* DYNAMIC *)
      cbv iota.
      destruct (Hdyn mbi s2 ltac:(try rewrite EP; reflexivity))
        as (d0 & Hs & Hw & Hh).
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
        intros delta Htot suffix.
        rewrite Hs in Htot. apply app_inv_head in Htot. subst delta.
        apply Hh.
      * cbn [Z.eqb]. cbv iota.
        cbn [ts_bw set_bw]. rewrite Einit. cbn [ts_bw set_bw].
        split; [apply bw_windup_wf|].
        intros delta Htot suffix.
        rewrite (bw_windup_stream (dyn_bw 1 mbi s2) Hw), Hs, <- !app_assoc in Htot.
        apply app_inv_head in Htot. subst delta.
        rewrite <- app_assoc. apply Hh.
Qed.

(** G3Event.flush_block_only_bits for the header half. *)
Theorem flush_block_only_hdr : forall g wrap done ev,
  EvOk g wrap done ev ->
  0 < dg_level g ->
  (0 <= ls_blockstart (d_ls (fe_s ev)) ->
   Z.leb (ls_strstart (d_ls (fe_s ev)) - ls_blockstart (d_ls (fe_s ev)) + 4)
     (if (Z.leb (u64 (ts_statlen (snd (build_bl_tree (build_tree TK_D
                   (build_tree TK_L (d_ts (fe_s ev)))))) + 3 + 7) / 8)
            (u64 (ts_optlen (snd (build_bl_tree (build_tree TK_D
                   (build_tree TK_L (d_ts (fe_s ev)))))) + 3 + 7) / 8))
         || (Z.eqb (dg_strategy (d_cfg (fe_s ev))) Z_FIXED)
      then u64 (ts_statlen (snd (build_bl_tree (build_tree TK_D
             (build_tree TK_L (d_ts (fe_s ev)))))) + 3 + 7) / 8
      else u64 (ts_optlen (snd (build_bl_tree (build_tree TK_D
             (build_tree TK_L (d_ts (fe_s ev)))))) + 3 + 7) / 8)
     = true ->
   fe_end ev - fe_start ev < 65536) ->
  Forall (fun b => 0 <= b < 256) done ->
  bw_wf (ts_bw (d_ts (fe_s ev))) ->
  (forall mbi s2,
     (mbi, s2) = build_bl_tree (build_tree TK_D
                    (build_tree TK_L (d_ts (fe_s ev)))) ->
     exists delta,
       bw_stream (dyn_bw (fe_last ev) mbi s2)
         = bw_stream (ts_bw (d_ts (fe_s ev))) ++ delta
       /\ bw_wf (dyn_bw (fe_last ev) mbi s2)
       /\ (forall suffix, blk_hdr_ok_b (delta ++ suffix) = true)) ->
  forall delta,
    dst_stream (flush_block_only (fe_last ev) (fe_s ev)) = dst_stream (fe_s ev) ++ delta ->
    forall suffix, blk_hdr_ok_b (delta ++ suffix) = true.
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
  destruct (tr_flush_block_hdr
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
  intros delta Htot suffix.
  apply (Hh delta).
  rewrite Sfp in Htot. unfold dst_stream in Htot.
  rewrite E2ts, E2out, <- app_assoc in Htot.
  exact (app_inv_head _ _ _ Htot).
Qed.

(** ZREmitBody.event_bits with the header half of the same delta. *)
Lemma hdr_event_bits : forall g wrap done ev,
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
    /\ (forall suffix, blk_hdr_ok_b (delta ++ suffix) = true).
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
        /\ (forall suffix, blk_hdr_ok_b (delta ++ suffix) = true)).
  { intros mbi s2 Epair.
    assert (Es2 : s2 = snd (build_bl_tree (build_tree TK_D
                             (build_tree TK_L (d_ts (fe_s ev))))))
      by (rewrite <- Epair; reflexivity).
    destruct (dyn_arm_dec_blk_j1 (d_ts (fe_s ev)) (fe_toks ev) (fe_last ev)
                (firstn (Z.to_nat (fe_start ev)) done)
                (firstn (Z.to_nat (fe_end ev)) done) mbi s2
                Epair Hwf ltac:(lia) Hbuf Hfrq Henc Hres
                D1 D2 D3 D4 D5 D6 D7 D8
                ltac:(rewrite Es2; exact D9)
                ltac:(rewrite Es2; exact D10))
      as (delta & Hs & Hw & _ & _ & Hh).
    exists delta. exact (conj Hs (conj Hw Hh)). }
  destruct (event_bits g wrap done ev Hlvl HE Hspan Hdyn Hbytes Hwf)
    as (delta & Hdst & Hwf' & H0 & H1).
  exists delta.
  split; [exact Hdst|]. split; [exact Hwf'|]. split; [exact H0|]. split; [exact H1|].
  exact (flush_block_only_hdr g wrap done ev HE Hlvl Hspan Hbytes Hwf Hdynhyp delta Hdst).
Qed.

(** One 0-final block's wire facts with its header half. *)
Definition EvBitsH (done : list Z) (ev : FlushEv) (delta : list bool) : Prop :=
  EvBits done ev delta /\ (forall suffix, blk_hdr_ok_b (delta ++ suffix) = true).

Lemma evbitsh_evbits : forall done evs deltas,
  Forall2 (EvBitsH done) evs deltas -> Forall2 (EvBits done) evs deltas.
Proof.
  intros done evs deltas H. induction H as [|ev d evs ds Hb Hr IH]; constructor; [exact (proj1 Hb) | exact IH].
Qed.

(** ZREmitBody.chain_bits (one call, [EvChain]) with the header halves. *)
Lemma hdr_chain_bits : forall g wrap done evs bw out avo bw' out' avo',
  0 < dg_level g ->
  Forall (EvOk g wrap done) evs ->
  Forall (fun e => fe_last e = 0) evs ->
  Forall ZR_SpanGuard evs ->
  Forall (fun e => ZR_DynEntry (d_ts (fe_s e))) evs ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChain evs bw out avo bw' out' avo' ->
  bw_wf bw ->
  exists deltas,
    Forall2 (EvBitsH done) evs deltas
    /\ bw_wf bw'.
Proof.
  intros g wrap done evs; induction evs as [|ev evs IH];
    intros bw out avo bw' out' avo' Hlvl HO H0 HS HD Hbytes HC Hwf.
  - cbn [EvChain] in HC. destruct HC as (-> & _ & _).
    exists []. split; [constructor | exact Hwf].
  - cbn [EvChain] in HC.
    destruct HC as (Hb & Ho & Ha & HC).
    destruct (hdr_event_bits g wrap done ev Hlvl
                (Forall_inv HO) (Forall_inv HS) (Forall_inv HD) Hbytes
                ltac:(rewrite Hb; exact Hwf))
      as (delta & Hdst & Hwf' & HB0 & _ & Hh).
    destruct (IH _ _ _ _ _ _ Hlvl
                (Forall_inv_tail HO) (Forall_inv_tail H0)
                (Forall_inv_tail HS) (Forall_inv_tail HD) Hbytes HC Hwf')
      as (deltas & HF2 & Hwfend).
    exists (delta :: deltas).
    split; [|exact Hwfend].
    constructor; [split; [apply HB0; exact (Forall_inv H0) | exact Hh] | exact HF2].
Qed.

(* ==========================================================================
   3.  The threading: G5Body.dec_blocks for [blocks_ok_b].
   ========================================================================== *)

Lemma bok_prefix :
  forall W evs0 deltas0 done p0 p1 sufT d0,
  32768 <= W ->
  Forall2 (EvBitsH done) evs0 deltas0 ->
  DstChain evs0 d0 (d0 ++ concat deltas0) ->
  EvTile evs0 p0 p1 ->
  ((length d0 + (length (concat deltas0) + length sufT)) mod 8 = 0)%nat ->
  (forall fuel, (length sufT < fuel)%nat ->
     J1Frame.blocks_ok_fuel fuel W sufT (firstn (Z.to_nat p1) done) = true) ->
  forall fuel, (length (concat deltas0 ++ sufT) < fuel)%nat ->
    J1Frame.blocks_ok_fuel fuel W (concat deltas0 ++ sufT) (firstn (Z.to_nat p0) done) = true.
Proof.
  intros W evs0; induction evs0 as [|ev r IH];
    intros deltas0 done p0 p1 sufT d0 HW HF HD HT Hpar Hk fuel Hfuel.
  - inversion HF; subst deltas0.
    cbn [EvTile] in HT. subst p1.
    cbn [concat app] in *. exact (Hk fuel Hfuel).
  - inversion HF as [|ev' delta r' deltas' HBH HF' Ee Ed]; subst.
    cbn [DstChain] in HD. destruct HD as (Hd0 & HD').
    cbn [EvTile] in HT. destruct HT as (Hstart & HT').
    destruct HBH as (HB & Hhdr).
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
    rewrite (blk_ok_b_of_halves W _ (Hhdr _) (blk_syms_ok_of_dec W _ _ _ HW Hstep)).
    rewrite andb_true_l.
    pose proof (dec_blk_shorter _ _ _ _ _ Hstep) as Hsh.
    apply (IH deltas' done (fe_end ev) p1 sufT (d0 ++ delta) HW HF').
    + rewrite Hdst, Hd0 in HD'.
      rewrite <- app_assoc. exact HD'.
    + exact HT'.
    + cbn [concat] in Hpar. rewrite length_app in Hpar |- *. lia.
    + exact Hk.
    + rewrite !length_app in Hsh. cbn [concat] in Hfuel. rewrite !length_app in Hfuel.
      rewrite length_app. lia.
Qed.

Lemma bok_final : forall W done evf deltaf,
  32768 <= W ->
  EvBitsFin done evf deltaf ->
  (forall suffix, blk_hdr_ok_b (deltaf ++ suffix) = true) ->
  forall fuel, (length deltaf < fuel)%nat ->
    J1Frame.blocks_ok_fuel fuel W deltaf (firstn (Z.to_nat (fe_start evf)) done) = true.
Proof.
  intros W done evf deltaf HW HFin Hh fuel Hfuel.
  destruct HFin as (Hdstf & Elast & pad & Hpadlen & Hdecf & _).
  pose proof (Hdecf [] ltac:(reflexivity)) as Hf.
  rewrite !app_nil_r in Hf.
  destruct fuel as [|fuel']; [lia|].
  cbn [J1Frame.blocks_ok_fuel]. rewrite Hf. cbv beta iota.
  pose proof (Hh []) as Hh0. rewrite app_nil_r in Hh0.
  rewrite (blk_ok_b_of_halves W _ Hh0 (blk_syms_ok_of_dec W _ _ _ HW Hf)).
  reflexivity.
Qed.

(** The whole body: [dec_blocks]'s premises plus the header halves give J1's block checker. *)
Theorem bok_events :
  forall W evs0 evf deltas0 deltaf done pend d0,
  32768 <= W ->
  Forall2 (EvBitsH done) evs0 deltas0 ->
  EvBitsFin done evf deltaf ->
  (forall suffix, blk_hdr_ok_b (deltaf ++ suffix) = true) ->
  DstChain (evs0 ++ [evf]) d0 ((d0 ++ concat deltas0) ++ deltaf) ->
  EvTile (evs0 ++ [evf]) 0 pend ->
  ((length d0 + (length (concat deltas0) + length deltaf)) mod 8 = 0)%nat ->
  J1Frame.blocks_ok_b W (concat deltas0 ++ deltaf) = true.
Proof.
  intros W evs0 evf deltas0 deltaf done pend d0 HW HF HFin Hhf HD HT Hpar.
  assert (Hsplit : forall (l : list FlushEv) d p dd,
      DstChain (l ++ [evf]) d dd ->
      EvTile (l ++ [evf]) p pend ->
      exists dmid pmid,
        DstChain l d dmid
        /\ dst_stream (fe_s evf) = dmid
        /\ EvTile l p pmid
        /\ fe_start evf = pmid
        /\ fe_end evf = pend).
  { clear HF HFin HD HT Hpar Hhf.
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
  { pose proof (evbitsh_evbits _ _ _ HF) as HFb.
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
  apply (bok_prefix W evs0 deltas0 done 0 pmid deltaf d0 HW HF).
  - rewrite <- Edmid. exact HD0.
  - exact HT0.
  - exact Hpar.
  - intros fuel Hfu. rewrite <- Hpmid. exact (bok_final W done evf deltaf HW HFin Hhf fuel Hfu).
  - lia.
Qed.

(* ==========================================================================
   4.  The faces.
   ========================================================================== *)

(** The one-call emitter faces (D5): [body_decodes]' premises, verbatim, give J1's block checker at W >= 32768. *)
Theorem body_blocks_ok : forall W g wrap x sd s' evs0 evf body hdr,
  32768 <= W ->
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
  intros W g wrap x sd s' evs0 evf body hdr HW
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
  apply Forall_inv in HOf. apply Forall_inv in HSf. apply Forall_inv in HDf.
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
  destruct (hdr_chain_bits g wrap (zs_done (d_strm s')) evs0 _ _ _ _ _ _
              Hlvl HO0 H0s HS0 HD0 Hbytes HC0 Hwf0)
    as (deltas0 & HF2 & Hwfm).
  destruct (hdr_event_bits g wrap (zs_done (d_strm s')) evf Hlvl
              HOf HSf HDf
              Hbytes ltac:(rewrite Ebwm; exact Hwfm))
    as (deltaf & Hdstf & _ & _ & HB1 & Hhf).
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
    exact (dstchain_concat _ _ _ _ _ (evbitsh_evbits _ _ _ HF2) HDC0). }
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
  exact (bok_events W evs0 evf deltas0 deltaf (zs_done (d_strm s'))
           (zlen (zs_done (d_strm s'))) (bytes_bits hdr)
           HW HF2 HFin Hhf HDCn HT Hpar).
Qed.

(** D5's per-level glue: a one-         's [body_decodes] arguments plus the body's byte range give [J1Body 15]. *)
Theorem j1_body_one_call : forall g wrap x sd s' evs0 evf body hdr,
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
  J1Frame.j1_bytes body ->
  J1Frame.J1Body 15 body x.
Proof.
  intros g wrap x sd s' evs0 evf body hdr
         Hlvl Hx HO HC Houtsd Hbwsd Hbvsd Hbufsd Havosd0
         H0s Hl1 HT Edone Eout' Havo4 HS HD Hbody.
  destruct (body_decodes g wrap x sd s' evs0 evf body hdr
              Hlvl Hx HO HC Houtsd Hbwsd Hbvsd Hbufsd Havosd0
              H0s Hl1 HT Edone Eout' Havo4 HS HD)
    as (_ & Hvalid & _).
  unfold J1Frame.J1Body.
  split; [exact Hbody|].
  split; [exact Hvalid|].
  replace (2 ^ J1Frame.j1_weff 15) with 32768 by reflexivity.
  exact (body_blocks_ok 32768 g wrap x sd s' evs0 evf body hdr ltac:(lia)
           Hlvl Hx HO HC Houtsd Hbwsd Hbvsd Hbufsd Havosd0
           H0s Hl1 HT Edone Eout' Havo4 HS HD).
Qed.

