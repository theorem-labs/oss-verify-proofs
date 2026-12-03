(** * J2M2.M2L0Close — the level-0 closing state to the framed fin state (pc-inflate,           , J2-M2 level 0)

    - [bw_storedF_stream]: the final stored block on any well-formed writer (G3Stored at [last = 1]): its delta
      decodes strictly to [acc ++ d] as the final block, and the writer is left byte aligned;
    - [m2l0_fold_strict]: M2Close's [m2_fold_strict] with a final stored block in place of a final event: the items
      by M2Close's [items_fold], then the final block;
    - [m2l0_trailer_fin]: M2Close's [m2_trailer_fin] at [m2_closing0]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream Huff DeflateSpec EmitSym Deflate Trees StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Block OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Decapp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees Require G3Stored.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require StoredRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame D4bSyms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import
  M1Session M1Fold M1Frame M1Trail M1Close M1Run M1Entry M1Init M1Keep M1Tail M1L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M2 Require Import M2Ledger M2Close M2L0Session.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma bw_storedF_stream : forall (ts0 : TSt) d b, bw_wf b -> zlen d < 65536 -> Forall (fun v => 0 <= v < 256) d ->
  exists delta,
    bw_stream (bw_storedF d b) = bw_stream b ++ delta
    /\ bw_wf (bw_storedF d b) /\ bw_valid (bw_storedF d b) = 0
    /\ (forall tail acc, (length tail mod 8 = 0)%nat ->
         Gap7Strict.dec_blk_strict (delta ++ tail) acc = Some (true, acc ++ d, tail)).
Proof.
  intros ts0 d b Hwf L B.
  assert (L0 : 0 <= zlen d < 65536) by (split; [unfold zlen; lia | exact L]).
  destruct (G3Stored.tr_stored_block_dec_blk d (zlen d) 1 (set_bw b ts0) Hwf (or_intror eq_refl) eq_refl L0 B)
    as (delta & S & W & V & _ & _ & Hdec).
  rewrite ts_bw_storedF in S, W, V. cbn [ts_bw set_bw] in S, W, V.
  exists delta. split; [exact S|]. split; [exact W|]. split; [exact V|].
  intros tail acc Ht. exact (Hdec tail acc Ht).
Qed.

Lemma ittile_snoc_sd : forall done its d p q, ItTile done (its ++ [SStoredD d]) p q ->
  exists m, ItTile done its p m /\ 0 <= m /\ firstn (Z.to_nat m) done ++ d = firstn (Z.to_nat (m + zlen d)) done
    /\ q = m + zlen d.
Proof.
  intros done its. induction its as [|[e| | |d0] r IH]; intros d p q H; cbn [ItTile app] in H |- *.
  - destruct H as ((H0 & H1) & H2). exists p. split; [reflexivity|]. split; [exact H0|]. split; [exact H1 | exact H2].
  - destruct H as (H1 & H2). destruct (IH _ _ _ H2) as (m & A & B & C & D).
    exists m. split; [split; [exact H1 | exact A] | split; [exact B | split; assumption]].
  - exact (IH _ _ _ H).
  - exact (IH _ _ _ H).
  - destruct H as (H1 & H2). destruct (IH _ _ _ H2) as (m & A & B & C & D).
    exists m. split; [split; [exact H1 | exact A] | split; [exact B | split; assumption]].
Qed.

Theorem m2l0_fold_strict : forall (ts0 : TSt) wrap done its fin hdr b0 o0 bwE outE,
  Forall (m1_ev_dec wrap done) (item_evs its) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) (item_evs its) ->
  EvChainI its (mkBW hdr 0 0) [] b0 o0 ->
  st_blk_ok fin ->
  bwo_eq (bw_storedF fin b0) o0 bwE outE ->
  ItTile done (its ++ [SStoredD fin]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ Forall (fun b => 0 <= b < 256) body
    /\ m1_body_strict body done.
Proof.
  intros ts0 wrap done its fin hdr b0 o0 bwE outE HO Hbytes Hhb H0s HC [Lf Bf] Hb HT HvE.
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  destruct (ittile_snoc_sd _ _ _ _ _ HT) as (pm & HT0 & Hpm0 & Epm & Eq).
  destruct (items_fold ts0 wrap done its (mkBW hdr 0 0) [] b0 o0 0 pm HO H0s Hbytes HC HT0 Hwf0)
    as (dI & EdI & Hwfm & Hdec).
  destruct (bw_storedF_stream ts0 fin b0 Hwfm Lf Bf) as (deltaf & Sf & Wf & Vf & Hdf).
  assert (Hb0 : Forall (fun v => 0 <= v < 256) (o0 ++ bw_out b0))
    by (apply (items_bytes ts0 _ _ _ _ _ HC); cbn [app bw_out]; exact Hhb).
  assert (HbE : Forall (fun v => 0 <= v < 256) (outE ++ bw_out bwE)).
  { apply (bwo_eq_bytes _ _ _ _ Hb). apply Forall_app in Hb0. destruct Hb0 as [Ho0 Hq0].
    apply Forall_app. split; [exact Ho0|].
    change (BwBytes (bw_storedF fin (ts_bw (set_bw b0 ts0)))). rewrite <- ts_bw_storedF.
    apply bwb_tr_stored_block. exact Hq0. }
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  assert (EbwE : bw_stream bwE = bytes_bits (bw_out bwE)).
  { unfold bw_stream. rewrite HvE, zwrite_0. apply app_nil_r. }
  assert (Eall : bytes_bits (outE ++ bw_out bwE) = bytes_bits hdr ++ (dI ++ deltaf)).
  { rewrite bytes_bits_app, <- EbwE, <- (bwo_eq_dst _ _ _ _ Hb), Sf, app_assoc, EdI, Ed0, <- app_assoc.
    reflexivity. }
  destruct (bytes_bits_prefix hdr (outE ++ bw_out bwE) _ Hhb HbE Eall) as (body & Eend).
  assert (Ebits : bytes_bits body = dI ++ deltaf).
  { rewrite Eend, bytes_bits_app in Eall. exact (app_inv_head _ _ _ Eall). }
  assert (Hpar : ((length (bytes_bits [] ++ bw_stream (mkBW hdr 0 0)) + (length dI + length deltaf)) mod 8 = 0)%nat).
  { rewrite Ed0. assert (L := f_equal (@length bool) Eall).
    rewrite !length_app, !bytes_bits_length, ?length_app in L.
    rewrite !bytes_bits_length. replace (8 * length hdr + (length dI + length deltaf))%nat
      with (8 * (length outE + length (bw_out bwE)))%nat by lia.
    rewrite Nat.mul_comm. apply Nat.Div0.mod_mul. }
  exists body. split; [exact Eend|].
  split; [rewrite Eend in HbE; apply Forall_app in HbE; exact (proj2 HbE)|].
  exists []. split; [|cbn [length]; lia].
  rewrite Ebits. unfold Gap7Strict.dec_stream_from_strict.
  rewrite (dec_stream_strict_fuel_indep (S (length (dI ++ deltaf))) (S (length (dI ++ deltaf) + length its))
             (dI ++ deltaf) []) by lia.
  replace (@nil Z) with (firstn (Z.to_nat 0) done) by reflexivity.
  rewrite (Hdec deltaf (S (length (dI ++ deltaf) + length its)) Hpar ltac:(lia)).
  destruct (S (length (dI ++ deltaf) + length its) - length its)%nat as [|fuel2'] eqn:Ef2; [lia|].
  cbn [Gap7Strict.dec_stream_strict_fuel].
  pose proof (Hdf [] (firstn (Z.to_nat pm) done) eq_refl) as Hd1. rewrite app_nil_r in Hd1.
  rewrite Hd1. cbv beta iota.
  rewrite Epm, <- Eq. unfold zlen. rewrite Nat2Z.id, firstn_all. reflexivity.
Qed.

(** D1b (mmap-port): [m2l0_fold_strict] plus J1's block check at any window [W] (M2Close.items_blocks, then the
    final stored block, which passes as soon as its 3 header bits are read). *)
Lemma bw_storedF_head : forall (ts0 : TSt) d b, bw_wf b -> zlen d < 65536 ->
  exists rest, bw_stream (bw_storedF d b) = bw_stream b ++ zwrite 3 1 ++ rest.
Proof.
  intros ts0 d b Hwf L.
  destruct (StoredRt.tr_stored_block_stream d (zlen d) 1 (set_bw b ts0) Hwf ltac:(lia)
              ltac:(split; [unfold zlen; lia | exact L])) as (pad & _ & Hs).
  rewrite ts_bw_storedF in Hs. cbn [ts_bw set_bw] in Hs.
  eexists. exact Hs.
Qed.

Theorem m2l0_fold_blocks : forall W (ts0 : TSt) wrap done its fin hdr b0 o0 bwE outE,
  Forall (fun e => D4bSyms.ToksWin W (fe_toks e)) (item_evs its) ->
  Forall (m1_ev_dec wrap done) (item_evs its) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) (item_evs its) ->
  EvChainI its (mkBW hdr 0 0) [] b0 o0 ->
  st_blk_ok fin ->
  bwo_eq (bw_storedF fin b0) o0 bwE outE ->
  ItTile done (its ++ [SStoredD fin]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ Forall (fun b => 0 <= b < 256) body
    /\ m1_body_strict body done /\ J1Frame.blocks_ok_b W (bytes_bits body) = true.
Proof.
  intros W ts0 wrap done its fin hdr b0 o0 bwE outE HTW HO Hbytes Hhb H0s HC Hfok Hb HT HvE.
  destruct (m2l0_fold_strict ts0 wrap done its fin hdr b0 o0 bwE outE HO Hbytes Hhb H0s HC Hfok Hb HT HvE)
    as (body & Eend & Hbb & Hstr).
  exists body. split; [exact Eend|]. split; [exact Hbb|]. split; [exact Hstr|].
  destruct Hfok as [Lf Bf].
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  destruct (ittile_snoc_sd _ _ _ _ _ HT) as (pm & HT0 & Hpm0 & Epm & Eq).
  destruct (items_blocks W ts0 wrap done its (mkBW hdr 0 0) [] b0 o0 0 pm HO H0s HTW Hbytes HC HT0 Hwf0)
    as (dI & EdI & Hwfm & Hdecb).
  destruct (bw_storedF_stream ts0 fin b0 Hwfm Lf Bf) as (deltaf & Sf & Wf & Vf & Hdf).
  destruct (bw_storedF_head ts0 fin b0 Hwfm Lf) as (fr & Eh).
  assert (Ef : deltaf = zwrite 3 1 ++ fr) by (rewrite Sf in Eh; exact (app_inv_head _ _ _ Eh)).
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  assert (EbwE : bw_stream bwE = bytes_bits (bw_out bwE)).
  { unfold bw_stream. rewrite HvE, zwrite_0. apply app_nil_r. }
  assert (Eall : bytes_bits (outE ++ bw_out bwE) = bytes_bits hdr ++ (dI ++ deltaf)).
  { rewrite bytes_bits_app, <- EbwE, <- (bwo_eq_dst _ _ _ _ Hb), Sf, app_assoc, EdI, Ed0, <- app_assoc.
    reflexivity. }
  assert (Ebits : bytes_bits body = dI ++ deltaf).
  { rewrite Eend, bytes_bits_app in Eall. exact (app_inv_head _ _ _ Eall). }
  assert (Hpar : ((length (bytes_bits [] ++ bw_stream (mkBW hdr 0 0)) + (length dI + length deltaf)) mod 8 = 0)%nat).
  { rewrite Ed0. assert (L := f_equal (@length bool) Eall).
    rewrite !length_app, !bytes_bits_length, ?length_app in L.
    rewrite !bytes_bits_length. replace (8 * length hdr + (length dI + length deltaf))%nat
      with (8 * (length outE + length (bw_out bwE)))%nat by lia.
    rewrite Nat.mul_comm. apply Nat.Div0.mod_mul. }
  rewrite Ebits. unfold J1Frame.blocks_ok_b.
  replace (@nil Z) with (firstn (Z.to_nat 0) done) by reflexivity.
  apply (Hdecb deltaf Hpar).
  - intros fuel Hfu. destruct fuel as [|fuel']; [lia|].
    cbn [J1Frame.blocks_ok_fuel].
    pose proof (Hdf [] (firstn (Z.to_nat pm) done) eq_refl) as Hd1. rewrite app_nil_r in Hd1.
    rewrite (Gap7Strict.dec_blk_strict_weaken _ _ _ _ _ Hd1). cbv beta iota.
    rewrite Ef, blk_ok_hd1. reflexivity.
  - lia.
Qed.

Theorem m2l0_trailer_fin : forall wbits t fed c t2,
  m1_wb_ok wbits -> 0 <= wbits -> m2_closing0 wbits t fed -> deflate_trailer t = DfRet c t2 ->
  m1_fin wbits t2 fed /\ (c = Z_STREAM_END -> m1_ended wbits t2 fed).
Proof.
  intros wbits t fed c t2 Hw Hnn Hc Htr.
  destruct Hc as (hdr & its & fin & b0 & o0 & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & HC & Hok & Hbq
                  & HT & Hv0 & Hfb).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (m2l0_fold_blocks (2 ^ m1_w wbits) (d_ts t) (m1_wrap wbits) fed its fin hdr b0 o0 (ts_bw (d_ts t))
              (zs_out (d_strm t)) (m1_evs_toksw _ _ _ _ Hev)
              (m1_evs_dec _ _ _ _ Hev) Hfb Hhb H0 HC Hok Hbq HT Hv0)
    as (body & Ebody & Hbb & Hstr & Hblk).
  destruct (Z_le_gt_dec wbits 15) as [Hz15 | Hg15].
  - assert (Ew : m1_wrap wbits = 1) by (apply m1_wrap_z; lia).
    rewrite Ew in Hwr, Hck.
    destruct (trailer_z t c t2 Hv0 Hwr Htr) as (Hend & Ecat & Hv2 & Hw2 & Hst2 & Hls2 & Hin2 & Hdn2 & _).
    destruct Hh as [(_ & b0' & b1 & -> & Hok' & Hb0 & Hb1 & Hci) | [(E & _) | (E & _)]]; [| lia | lia].
    assert (Hfin : m1_fin wbits t2 fed).
    { split.
      { left. split; [lia|]. exists b0', b1, body, (zs_adler (d_strm t)).
        split; [unfold ZlibFramed; rewrite Ecat, app_assoc, Ebody, <- app_assoc; reflexivity|].
        split; [exact Hok'|]. split; [exact Hstr|].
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

(** D1 r7 (mmap-port,           ): raw writes no header and no trailer, so M2's level-0 closing state is already fin *)
Theorem m2l0_closing_raw_fin : forall wbits t fed, wbits < 0 -> m2_closing0 wbits t fed -> m1_fin wbits t fed.
Proof.
  intros wbits t fed Hneg Hc.
  destruct Hc as (hdr & its & fin & b0 & o0 & Hh & Hst & Hwr & Hla & Hin & Hdn & Hti & Hck & Hev & H0 & HC & Hok & Hbq
                  & HT & Hv0 & Hfb).
  pose proof (m1_hdr_bytes _ _ Hh) as Hhb.
  destruct (m2l0_fold_blocks (2 ^ m1_w wbits) (d_ts t) (m1_wrap wbits) fed its fin hdr b0 o0 (ts_bw (d_ts t))
              (zs_out (d_strm t)) (m1_evs_toksw _ _ _ _ Hev)
              (m1_evs_dec _ _ _ _ Hev) Hfb Hhb H0 HC Hok Hbq HT Hv0)
    as (body & Ebody & Hbb & Hstr & Hblk).
  destruct Hh as [(E & _) | [(E & _) | (_ & ->)]]; [lia | lia |].
  split; [right; right; split; [exact Hneg | rewrite Ebody; split; [exact Hstr | exact Hblk]]|].
  split; [exact Hfb|].
  split; [rewrite Ebody; exact Hbb|].
  split; [exact Hst|]. split; [rewrite Hwr, (m1_wrap_r wbits Hneg); reflexivity|].
  split; [exact Hla|]. split; [exact Hin|]. split; [exact Hdn | exact Hv0].
Qed.
