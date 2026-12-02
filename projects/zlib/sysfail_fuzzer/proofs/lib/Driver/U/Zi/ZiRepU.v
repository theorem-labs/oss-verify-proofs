(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate ZiRepU to the zlib scripted driver library from projects/zlib/zlib_uncompress_fuzzer/proofs/lib/asan_halts_any_exit/zspec/zmodel/InflateInv.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateIeq.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require IS6.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR.    
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

 
Definition IS_SIZE : Z := ISLayout.isl_SIZE.

 
Definition isk_blocks_hz (hdr : Z) (L : N -> option block) (s : inflate_state) (S W : Z) : Prop :=
  grant_at_hz hdr L (is_self_blk s) S IS_SIZE /\ ogrant_at_hz hdr L (is_window_blk s) W (arr_len (is_window s)).
Definition isk_blocks_h (hk : hook_kind) := isk_blocks_hz (hk_hdr hk).
Definition isk_blocks (L : N -> option block) (s : inflate_state) (S W : Z) : Prop := isk_blocks_hz HookHdrU.HOOK_HDR L s S W.



Definition isk_ranges (s : inflate_state) : Prop :=
  HEAD <= is_mode s <= SYNC
  /\ -2^31 <= is_last s < 2^31 /\ -2^31 <= is_wrap s < 2^31 /\ -2^31 <= is_havedict s < 2^31
  /\ -2^31 <= is_flags s < 2^31 /\ 0 <= is_dmax s < 2^32 /\ 0 <= is_check s < 2^64 /\ 0 <= is_total s < 2^64
  /\ 0 <= is_wbits s < 2^32 /\ 0 <= is_wsize s < 2^32 /\ 0 <= is_whave s < 2^32 /\ 0 <= is_wnext s < 2^32
  /\ 0 <= is_hold s < 2^64 /\ 0 <= is_bits s < 2^32
  /\ 0 <= is_length s < 2^32 /\ 0 <= is_offset s < 2^32 /\ 0 <= is_extra s < 2^32
  /\ match is_lencode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ match is_distcode s with CDyn ofs => 0 <= ofs < 1444 | _ => True end
  /\ 0 <= is_lenbits s < 2^32 /\ 0 <= is_distbits s < 2^32
  /\ 0 <= is_ncode s < 2^32 /\ 0 <= is_nlen s < 2^32 /\ 0 <= is_ndist s < 2^32 /\ 0 <= is_have s < 2^32
  /\ 0 <= is_next s <= 1444
  /\ -2^31 <= is_sane s < 2^31 /\ -2^31 <= is_back s < 2^31 /\ 0 <= is_was s < 2^32
  /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 2^16)
  /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 2^16)
  /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2^32)
  /\ (forall i, 0 <= i < arr_len (is_window s) -> 0 <= arr_get (is_window s) i < 256)
  /\ is_bits s < 64 /\ is_hold s < 2 ^ is_bits s.



Definition isk_wr (m : mem) (s : inflate_state) (S W pv : Z) : Prop :=
  wr_at psegsUS m S IS_SIZE /\ (W <> 0 -> wr_at psegsUS m W (arr_len (is_window s)))
  

  /\ wr_at psegsUS m pv 112.



Lemma wr_at_strm_parts : forall (m : mem) pv,
  wr_at psegsUS m pv 8 -> wr_at psegsUS m (pv + 8) 4 -> wr_at psegsUS m (pv + 12) 4 -> wr_at psegsUS m (pv + 16) 8 ->
  wr_at psegsUS m (pv + 24) 8 -> wr_at psegsUS m (pv + 32) 4 -> wr_at psegsUS m (pv + 36) 4 -> wr_at psegsUS m (pv + 40) 8 ->
  wr_at psegsUS m (pv + 48) 8 -> wr_at psegsUS m (pv + 56) 8 -> wr_at psegsUS m (pv + 64) 8 -> wr_at psegsUS m (pv + 72) 8 ->
  wr_at psegsUS m (pv + 80) 8 -> wr_at psegsUS m (pv + 88) 4 -> wr_at psegsUS m (pv + 92) 4 -> wr_at psegsUS m (pv + 96) 8 ->
  wr_at psegsUS m (pv + 104) 8 ->
  wr_at psegsUS m pv 112.
Proof.
  intros m pv W0 W8 W12 W16 W24 W32 W36 W40 W48 W56 W64 W72 W80 W88 W92 W96 W104.
  assert (P : forall o n, wr_at psegsUS m (pv + o) n -> forall i, 0 <= i - o < n ->
            wr_at psegsUS m (pv + i) 1).
  { intros o n (A0 & A1 & H) i Hi. split; [lia|]. split; [lia|]. intros j Hj.
    replace (pv + i + j) with (pv + o + (i - o)) by lia. apply H. exact Hi. }
  pose proof W0 as (B0 & _ & _). pose proof W104 as (_ & B1 & _).
  split; [exact B0|]. split; [lia|]. intros i Hi.
  assert (G : wr_at psegsUS m (pv + i) 1).
  { rewrite <- (Z.add_0_r pv) in W0.
    destruct (Z_lt_dec i 8); [apply (P 0 8 W0); lia|].
    destruct (Z_lt_dec i 12); [apply (P 8 4 W8); lia|].
    destruct (Z_lt_dec i 16); [apply (P 12 4 W12); lia|].
    destruct (Z_lt_dec i 24); [apply (P 16 8 W16); lia|].
    destruct (Z_lt_dec i 32); [apply (P 24 8 W24); lia|].
    destruct (Z_lt_dec i 36); [apply (P 32 4 W32); lia|].
    destruct (Z_lt_dec i 40); [apply (P 36 4 W36); lia|].
    destruct (Z_lt_dec i 48); [apply (P 40 8 W40); lia|].
    destruct (Z_lt_dec i 56); [apply (P 48 8 W48); lia|].
    destruct (Z_lt_dec i 64); [apply (P 56 8 W56); lia|].
    destruct (Z_lt_dec i 72); [apply (P 64 8 W64); lia|].
    destruct (Z_lt_dec i 80); [apply (P 72 8 W72); lia|].
    destruct (Z_lt_dec i 88); [apply (P 80 8 W80); lia|].
    destruct (Z_lt_dec i 92); [apply (P 88 4 W88); lia|].
    destruct (Z_lt_dec i 96); [apply (P 92 4 W92); lia|].
    destruct (Z_lt_dec i 104); [apply (P 96 8 W96); lia|].
    apply (P 104 8 W104); lia. }
  destruct G as (_ & _ & G). specialize (G 0 ltac:(lia)). rewrite Z.add_0_r in G. exact G.
Qed.



Definition isk_apart (pv S W : Z) (s : inflate_state) : Prop :=
  (pv + 112 <= S \/ S + IS_SIZE <= pv)
  /\ (W <> 0 -> (pv + 112 <= W \/ W + arr_len (is_window s) <= pv) /\ (S + IS_SIZE <= W \/ W + arr_len (is_window s) <= S)).

 
Definition isk_inv (s : inflate_state) (S W : Z) : Prop :=
  S mod 8 = 0 /\ (0 < S /\ (S + IS_SIZE <= AddrUS.img_lo \/ AddrUS.img_hi <= S)) /\ S + IS_SIZE <= 2^47
  /\ (W = 0 <-> is_window_blk s = None)
  /\ (W <> 0 -> 0 <= is_wbits s <= 23 /\ arr_len (is_window s) = 2 ^ is_wbits s
                /\ (0 < W /\ (W + arr_len (is_window s) <= AddrUS.img_lo \/ AddrUS.img_hi <= W))
                /\ W + arr_len (is_window s) <= 2^47)
  /\ (is_wsize s = 0 \/ (W <> 0 /\ is_wsize s = arr_len (is_window s)))
  /\ (is_wsize s <> 0 -> is_wnext s <= is_wsize s /\ is_whave s <= is_wsize s)
  /\ (is_wsize s <> 0 -> is_whave s < is_wsize s -> is_wnext s = is_whave s).



Definition srep_inf_at_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state)
    (S W h : Z) : Prop :=
  zsrep_hz za zf m pv S z
  /\ gzh_addr HA (is_head s) h
  /\ IS6.is6_scalars m S (ISLayout.ISP pv W) (iset_head s h)
  /\ IS6.is6_arrays m S s
  /\ (W <> 0 -> MemRel.cells Segs6u.s6u_segs m W 1 1 (arr_len (is_window s)) (arr_get (is_window s)))
  /\ isk_ranges s /\ isk_blocks_hz hdr L s S W /\ isk_wr m s S W pv /\ isk_apart pv S W s /\ isk_inv s S W.
Definition srep_inf_at_h (hk : hook_kind) := srep_inf_at_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_inf_at (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state)
    (S W h : Z) : Prop := srep_inf_at_hz AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook HookHdrU.HOOK_HDR m L HA pv z s S W h.
 
Definition srep_inf_x_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop :=
  exists (S W h : Z), srep_inf_at_hz za zf hdr m L HA pv z s S W h.
Definition srep_inf_x_h (hk : hook_kind) := srep_inf_x_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_inf_x (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop := srep_inf_x_hz AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook HookHdrU.HOOK_HDR m L HA pv z s.


Definition srep_inf_hz (za zf hdr : Z) (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop :=
  exists s' : inflate_state, ZiSeqR.SEQr s s' /\ srep_inf_x_hz za zf hdr m L HA pv z s'.
Definition srep_inf_h (hk : hook_kind) := srep_inf_hz (hk_za hk) (hk_zf hk) (hk_hdr hk).
Definition srep_inf (m : mem) (L : N -> option block) (HA : Z -> option Z) (pv : Z) (z : zstrm) (s : inflate_state) : Prop := srep_inf_hz AddrUS.f_fa_zalloc_hook AddrUS.f_fa_zfree_hook HookHdrU.HOOK_HDR m L HA pv z s.

 
Lemma srep_inf_hz_wr : forall za zf hdr m L HA pv z s, srep_inf_hz za zf hdr m L HA pv z s -> wr_at psegsUS m pv 112.
Proof.
   
  intros za zf hdr m L HA pv z s H.
  unfold srep_inf_hz in H. destruct H as (s' & _ & X).
  unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
  unfold srep_inf_at_hz in SAt. destruct SAt as (_ & _ & _ & _ & _ & _ & _ & IW & _).
  unfold isk_wr in IW. destruct IW as (_ & _ & WZ). exact WZ.
Qed.
Lemma srep_inf_h_wr : forall hk m L HA pv z s, srep_inf_h hk m L HA pv z s -> wr_at psegsUS m pv 112.
Proof. intros hk. exact (srep_inf_hz_wr (hk_za hk) (hk_zf hk) (hk_hdr hk)). Qed.
