(** * ZL2.D4bBody —        D5d for the session fold (D4b): the body a session writes is a [J1Body].

    OWNER: mmap-port (          ; D5d,          ; statement planned in                          s3). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    ZL2/D5dBody supplies the per-event header halves, the symbol half at W >= 32768 and the threading
    ([bok_events]).  Here they meet M1Fold's session fold: [hdr_chain_bitsS] is M1Fold.chain_bitsS with the header
    halves, [m1_fold_blocks_ok] is M1Fold.m1_fold_strict with J1's block checker added to its conclusion, and
    [j1_body_of_fold] (the planned name) concludes [J1Body 15 body done].  Windows 9..14 need D2's WinOkTok for the
    symbol half; that is a later file. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Bridge OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.EnoughFitsB14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import D5dBody.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require J1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** M1Fold.chain_bitsS (a session, [EvChainS]) with the header halves. *)
Lemma hdr_chain_bitsS : forall wrap done evs bw out bw' out',
  Forall (m1_ev_dec wrap done) evs ->
  Forall (fun e => fe_last e = 0) evs ->
  Forall (fun b => 0 <= b < 256) done ->
  EvChainS evs bw out bw' out' ->
  bw_wf bw ->
  exists deltas, Forall2 (EvBitsH done) evs deltas /\ bw_wf bw'.
Proof.
  intros wrap done evs; induction evs as [|ev evs IH]; intros bw out bw' out' HO H0 Hbytes HC Hwf.
  - cbn [EvChainS] in HC. exists []. split; [constructor | exact (bwo_eq_wf _ _ _ _ HC Hwf)].
  - cbn [EvChainS] in HC. destruct HC as (Hb & HC).
    destruct (Forall_inv HO) as (HE & Hl & HS & HD).
    destruct (hdr_event_bits (d_cfg (fe_s ev)) wrap done ev Hl HE HS HD Hbytes (bwo_eq_wf _ _ _ _ Hb Hwf))
      as (delta & Hdst & Hwf' & HB0 & _ & Hh).
    destruct (IH _ _ _ _ (Forall_inv_tail HO) (Forall_inv_tail H0) Hbytes HC Hwf') as (deltas & HF2 & Hwfend).
    exists (delta :: deltas). split; [|exact Hwfend].
    constructor; [split; [apply HB0; exact (Forall_inv H0) | exact Hh] | exact HF2].
Qed.

(** The session fold (D4b): M1Fold.m1_fold_strict's premises, verbatim, give the strict body and J1's block
    checker at W >= 32768. *)
Theorem m1_fold_blocks_ok : forall W wrap done evs0 evf hdr bwE outE,
  32768 <= W ->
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
  intros W wrap done evs0 evf hdr bwE outE HW HO Hbytes Hhb H0s Hl1 HC HT HvE.
  assert (HbE : Forall (fun v => 0 <= v < 256) (outE ++ bw_out bwE))
    by (exact (evchainS_bytes _ _ _ _ _ HC Hhb)).
  assert (Hwf0 : bw_wf (mkBW hdr 0 0)).
  { unfold bw_wf. cbn [bw_valid bw_buf]. change Buf_size with 16. change (2 ^ 0) with 1. lia. }
  apply Forall_app in HO. destruct HO as [HO0 HOf]. apply Forall_inv in HOf.
  destruct HOf as (HEf & Hlf & HSf & HDf).
  destruct (evchainS_snoc _ _ _ _ _ _ HC) as (HC0 & Hend).
  rewrite Hl1 in Hend.
  destruct (hdr_chain_bitsS wrap done evs0 _ _ _ _ HO0 H0s Hbytes HC0 Hwf0) as (deltas0 & HF2 & Hwfm).
  destruct (hdr_event_bits (d_cfg (fe_s evf)) wrap done evf Hlf HEf HSf HDf Hbytes Hwfm)
    as (deltaf & Hdstf & Hwff & _ & HB1 & Hhf).
  destruct (HB1 Hl1) as (HFin & Hmod).
  rewrite Hl1 in Hdstf, Hmod, Hwff.
  assert (Ed0 : bytes_bits [] ++ bw_stream (mkBW hdr 0 0) = bytes_bits hdr).
  { unfold bw_stream. cbn [bw_out bw_valid bw_buf]. rewrite zwrite_0, app_nil_r. reflexivity. }
  assert (Emid : dst_stream (fe_s evf) = bytes_bits hdr ++ concat deltas0).
  { rewrite <- Ed0. unfold dst_stream.
    exact (dstchain_concat _ _ _ _ _ (evbitsh_evbits _ _ _ HF2) (evchainS_dst _ _ _ _ _ HC0)). }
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
              (evbitsh_evbits _ _ _ HF2) HFin HDCn HT Hpar)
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
    exact (bok_events W evs0 evf deltas0 deltaf done (zlen done) (bytes_bits hdr)
             HW HF2 HFin Hhf HDCn HT Hpar).
Qed.

(** A strictly decoding body that passes the block checker at 2 ^ 15 is a [J1Body 15]. *)
Lemma j1_body_of_strict : forall body X,
  Forall (fun b => 0 <= b < 256) body ->
  m1_body_strict body X ->
  J1Frame.blocks_ok_b 32768 (bytes_bits body) = true ->
  J1Frame.J1Body 15 body X.
Proof.
  intros body X Hb (rem & E & Hr) Hok.
  unfold J1Frame.J1Body.
  split; [exact Hb|].
  split.
  - exists rem. split; [|exact Hr].
    unfold DeflateSpec.dec_stream_rem.
    exact (Gap7Strict.dec_stream_from_strict_weaken _ _ _ _ E).
  - replace (2 ^ J1Frame.j1_weff 15) with 32768 by reflexivity. exact Hok.
Qed.

(** D5d (planned in                          s3), at window 15: the session fold's body is a [J1Body 15]. *)
Theorem j1_body_of_fold : forall wrap done evs0 evf hdr bwE outE,
  Forall (m1_ev_dec wrap done) (evs0 ++ [evf]) ->
  Forall (fun b => 0 <= b < 256) done ->
  Forall (fun b => 0 <= b < 256) hdr ->
  Forall (fun e => fe_last e = 0) evs0 -> fe_last evf = 1 ->
  EvChainS (evs0 ++ [evf]) (mkBW hdr 0 0) [] bwE outE ->
  EvTile (evs0 ++ [evf]) 0 (zlen done) ->
  bw_valid bwE = 0 ->
  exists body, outE ++ bw_out bwE = hdr ++ body /\ J1Frame.J1Body 15 body done.
Proof.
  intros wrap done evs0 evf hdr bwE outE HO Hbytes Hhb H0s Hl1 HC HT HvE.
  destruct (m1_fold_blocks_ok 32768 wrap done evs0 evf hdr bwE outE ltac:(lia)
              HO Hbytes Hhb H0s Hl1 HC HT HvE)
    as (body & Eend & Hb & Hs & Hok).
  exists body. split; [exact Eend|].
  exact (j1_body_of_strict body done Hb Hs Hok).
Qed.
