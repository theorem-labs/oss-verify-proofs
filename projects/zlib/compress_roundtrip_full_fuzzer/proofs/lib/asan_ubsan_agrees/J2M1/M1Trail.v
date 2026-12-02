(*         (J2-M1,           ): the trailer step, M1Session r4. From a closing state (the final block is written,
   the writer byte-aligned) deflate_trailer appends the zlib adler (big-endian) or the gzip crc + isize
   (little-endian) to the queue, drains what fits, negates the wrap, and answers Z_STREAM_END exactly when the queue is
   empty. With M1Fold's body that is a fin state: header, a strictly decoding body, the trailer. Any room. *)
From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits ZBitsOut BwStream DeflateSpec Deflate Trees
  StreamPos CresChain CbFold.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwWin OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwFill OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwTally OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwChain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwLm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwInv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwEv OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwStep OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.SwDrain OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynA OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3DynB OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G3Event OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.G5Body OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitShell OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBody OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitBytes OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRStrictSupply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRTreeState OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DfArm OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.RtSession OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZREmitFace.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.J2M1 Require Import M1Session M1Fold M1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma u8_land : forall x, u8 x = Z.land x 255.
Proof. intros x. unfold u8. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. reflexivity. Qed.

(** A drain of a byte-aligned writer only moves queued bytes. *)
Lemma flush_pending_cat : forall s, bw_valid (ts_bw (d_ts s)) = 0 ->
  zs_out (d_strm (flush_pending s)) ++ bw_out (ts_bw (d_ts (flush_pending s)))
    = zs_out (d_strm s) ++ bw_out (ts_bw (d_ts s))
  /\ bw_valid (ts_bw (d_ts (flush_pending s))) = 0.
Proof.
  intros s Hv. unfold flush_pending, tr_flush_bits. cbv zeta.
  rewrite (bw_flush_valid0 _ Hv).
  destruct (Z.eqb _ 0).
  - cbn [d_strm d_ts setD_ts set_bw ts_bw]. split; [reflexivity | exact Hv].
  - cbn [d_strm d_ts setD_ts setD_strm set_bw ts_bw bw_out bw_valid zs_out setZ_out setZ_availout setZ_totalout].
    split; [rewrite <- app_assoc, firstn_skipn; reflexivity | exact Hv].
Qed.

Lemma bw_out_nil_of_zlen : forall (l : list Z), negb (Z.eqb (zlen l) 0) = false -> l = [].
Proof.
  intros l H. destruct l as [|x l]; [reflexivity|].
  exfalso. revert H. unfold zlen. cbn [length]. rewrite Nat2Z.inj_succ.
  destruct (Z.eqb_spec (Z.succ (Z.of_nat (length l))) 0); [intros _; lia | intros H; discriminate H].
Qed.

(** ** 1. The two trailers, at any room and any queue *)

Lemma trailer_z : forall s c t2,
  bw_valid (ts_bw (d_ts s)) = 0 -> d_wrap s = 1 -> deflate_trailer s = DfRet c t2 ->
  (c = Z_STREAM_END -> bw_out (ts_bw (d_ts t2)) = [])
  /\ zs_out (d_strm t2) ++ bw_out (ts_bw (d_ts t2))
     = zs_out (d_strm s) ++ bw_out (ts_bw (d_ts s)) ++ be32 (zs_adler (d_strm s))
  /\ bw_valid (ts_bw (d_ts t2)) = 0 /\ d_wrap t2 = -1 /\ d_status t2 = d_status s /\ d_ls t2 = d_ls s
  /\ zs_in (d_strm t2) = zs_in (d_strm s) /\ zs_done (d_strm t2) = zs_done (d_strm s) /\ d_cfg t2 = d_cfg s.
Proof.
  intros s c t2 Hv Hw H. unfold deflate_trailer in H. cbv zeta in H.
  rewrite Hw in H. change (Z.eqb 1 2) with false in H. cbv iota in H.
  set (sc := setD_ts _ s) in H.
  destruct (flush_pending_frame sc) as (Fls & Fcfg & Fwrap & Fstat & Fin & Fdone & _).
  assert (Ewsc : d_wrap (flush_pending sc) = 1) by (rewrite Fwrap; exact Hw).
  rewrite Ewsc in H. change (Z.ltb 0 1) with true in H. cbv iota in H.
  injection H as Ec Et2. subst t2.
  assert (Hvsc : bw_valid (ts_bw (d_ts sc)) = 0) by exact Hv.
  destruct (flush_pending_cat sc Hvsc) as (Ecat & Hv1).
  split.
  { intros E. rewrite <- Ec in E. cbn [d_ts setD_wrap] in E |- *. revert E.
    destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending sc))))) 0)) eqn:Z; intros E.
    - discriminate E.
    - exact (bw_out_nil_of_zlen _ Z). }
  split.
  { transitivity (zs_out (d_strm sc) ++ bw_out (ts_bw (d_ts sc))); [exact Ecat|].
    unfold sc. cbn [d_strm d_ts setD_ts putShortMSB set_bw ts_bw bw_put_byte bw_out].
    rewrite <- (trailer_bytes_be32 (zs_adler (d_strm s))). rewrite <- !app_assoc. reflexivity. }
  split; [exact Hv1|]. split; [reflexivity|].
  split; [change (d_status (flush_pending sc) = d_status s); rewrite Fstat; reflexivity|].
  split; [change (d_ls (flush_pending sc) = d_ls s); rewrite Fls; reflexivity|].
  split; [change (zs_in (d_strm (flush_pending sc)) = zs_in (d_strm s)); rewrite Fin; reflexivity|].
  split; [change (zs_done (d_strm (flush_pending sc)) = zs_done (d_strm s)); rewrite Fdone; reflexivity|].
  change (d_cfg (flush_pending sc) = d_cfg s); rewrite Fcfg; reflexivity.
Qed.

Lemma trailer_g : forall s c t2,
  bw_valid (ts_bw (d_ts s)) = 0 -> d_wrap s = 2 -> deflate_trailer s = DfRet c t2 ->
  (c = Z_STREAM_END -> bw_out (ts_bw (d_ts t2)) = [])
  /\ zs_out (d_strm t2) ++ bw_out (ts_bw (d_ts t2))
     = zs_out (d_strm s) ++ bw_out (ts_bw (d_ts s))
       ++ zr_le32 (zs_adler (d_strm s)) ++ zr_le32 (zs_totalin (d_strm s))
  /\ bw_valid (ts_bw (d_ts t2)) = 0 /\ d_wrap t2 = -2 /\ d_status t2 = d_status s /\ d_ls t2 = d_ls s
  /\ zs_in (d_strm t2) = zs_in (d_strm s) /\ zs_done (d_strm t2) = zs_done (d_strm s) /\ d_cfg t2 = d_cfg s.
Proof.
  intros s c t2 Hv Hw H. unfold deflate_trailer in H. cbv zeta in H.
  rewrite Hw in H. change (Z.eqb 2 2) with true in H. cbv iota in H.
  set (sc := setD_ts _ s) in H.
  destruct (flush_pending_frame sc) as (Fls & Fcfg & Fwrap & Fstat & Fin & Fdone & _).
  assert (Ewsc : d_wrap (flush_pending sc) = 2) by (rewrite Fwrap; exact Hw).
  rewrite Ewsc in H. change (Z.ltb 0 2) with true in H. cbv iota in H.
  injection H as Ec Et2. subst t2.
  assert (Hvsc : bw_valid (ts_bw (d_ts sc)) = 0) by exact Hv.
  destruct (flush_pending_cat sc Hvsc) as (Ecat & Hv1).
  split.
  { intros E. rewrite <- Ec in E. cbn [d_ts setD_wrap] in E |- *. revert E.
    destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending sc))))) 0)) eqn:Z; intros E.
    - discriminate E.
    - exact (bw_out_nil_of_zlen _ Z). }
  split.
  { transitivity (zs_out (d_strm sc) ++ bw_out (ts_bw (d_ts sc))); [exact Ecat|].
    unfold sc. cbn [d_strm d_ts setD_ts put_byte set_bw ts_bw bw_put_byte bw_out].
    unfold zr_le32. rewrite !u8_land. rewrite <- !app_assoc. reflexivity. }
  split; [exact Hv1|]. split; [reflexivity|].
  split; [change (d_status (flush_pending sc) = d_status s); rewrite Fstat; reflexivity|].
  split; [change (d_ls (flush_pending sc) = d_ls s); rewrite Fls; reflexivity|].
  split; [change (zs_in (d_strm (flush_pending sc)) = zs_in (d_strm s)); rewrite Fin; reflexivity|].
  split; [change (zs_done (d_strm (flush_pending sc)) = zs_done (d_strm s)); rewrite Fdone; reflexivity|].
  change (d_cfg (flush_pending sc) = d_cfg s); rewrite Fcfg; reflexivity.
Qed.
