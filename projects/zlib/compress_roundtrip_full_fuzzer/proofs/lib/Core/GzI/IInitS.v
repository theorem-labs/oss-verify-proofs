(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IInitS — inflateInit2(strm, 31)'s model state, for H1d's D2 (       ; image-free)

    GzI/IRealS.init31: the oracle's fresh state with no window, wrap 6 / wbits 15, then inflateReset.
    - [init31_eq]: it is GzI/IResetM's reset of [init31_pre j] (the stream's totals, msg and adler by [zrk]);
    - [ui_init31] / [wcl_init31]: the call invariants inflate's post needs (zri's model part): the junk fields are in
      range because the oracle reads them as unsigned (DeflInitLib's init_u*_range), the rest is the reset's;
    - [init31_facts]: wrap 6, no window, wbits 15, the array lengths (what IInitM.seq_init asks). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.Inflate
  ubsan_halts.ZlibSpec.zmodel.HarnessFacts.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateIeq
  ubsan_halts.ZlibSpec.zmodel.InflateInv Core.ZlibSpec.zmodel.InflateInvCall ubsan_halts.ZlibSpec.zmodel.InflateInvW
  Core.ZlibSpec.zmodel.InflateInvApi ubsan_halts.ZlibSpec.zmodel.DeflInitLib.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzI.IRepS Core.GzI.IResetM
  Core.GzI.IRealS.
Local Open Scope Z_scope.

Lemma init31_eq : forall j, init31 j = (rk_upd (rw_upd (init31_pre j)), zrk (init31_pre j) iz0).
Proof.
  intros j. unfold init31. rewrite (r_model ivar_ref (init31_pre j) iz0 eq_refl (init31_pre_check j)). reflexivity.
Qed.

Lemma init31_facts : forall j,
  is_wrap (init31_pre j) = 6 /\ is_window_blk (init31_pre j) = None /\ arr_len (is_window (init31_pre j)) = 0
  /\ is_wbits (init31_pre j) = 15 /\ arr_len (is_lens (init31_pre j)) = 320 /\ arr_len (is_work (init31_pre j)) = 288
  /\ arr_len (is_codes (init31_pre j)) = 1444.
Proof. intros j. repeat split; reflexivity. Qed.

Ltac i31p := unfold init31_pre, iinit_pre, is_of_oracle; cbn [iset_wbits iset_wrap iset_mode iset_window iset_window_blk
  is_mode is_last is_wrap is_havedict is_flags is_dmax is_check is_total is_head is_wbits is_wsize is_whave is_wnext
  is_window is_window_blk is_hold is_bits is_length is_offset is_extra is_lencode is_distcode is_lenbits is_distbits
  is_ncode is_nlen is_ndist is_have is_next is_lens is_work is_codes is_sane is_back is_was is_self_blk].

Lemma arr16_range : forall g off n i, 0 <= i < n -> 0 <= arr_get (iarr_u16_of g off n) i < 2 ^ 16.
Proof.
  intros g off n i _. unfold iarr_u16_of. rewrite arr_get_init. pose proof (DeflInitLib.init_u16_range g off i).
  change (2 ^ 16) with 65536. lia.
Qed.

Lemma arr32_range : forall g off n i, 0 <= i < n -> 0 <= arr_get (iarr_u32_of g off n) i < 2 ^ 32.
Proof.
  intros g off n i _. unfold iarr_u32_of. rewrite arr_get_init. exact (DeflInitLib.init_u32_range g off i).
Qed.

(** UI and WCL of a reset from what the reset keeps. Stated over a variable state: the kernel's conversion explodes
    when a cast compares two different nested record updates (here the reset's chain and init31_pre's), so the
    instance below only discharges field facts, each against a single chain. *)
Ltac rngv := first [ assumption
                   | (intros i Hi; lia)
                   | (intros H; exfalso; apply H; reflexivity)
                   | lia
                   | (vm_compute; reflexivity) ].
Ltac srngv := lazymatch goal with
  | |- _ <= _ < _ => rngv
  | |- _ <= _ <= _ => rngv
  | |- _ /\ _ => split; srngv
  | _ => rngv
  end.

Lemma ui_rr : forall s1, inflateStateCheck s1 = false ->
  0 <= is_wrap s1 < 16 -> is_wbits s1 = 15 -> 0 <= is_check s1 < 2 ^ 64 ->
  0 <= is_length s1 < 2 ^ 32 -> 0 <= is_offset s1 < 2 ^ 32 -> 0 <= is_extra s1 < 2 ^ 32 ->
  0 <= is_lenbits s1 < 2 ^ 32 -> 0 <= is_distbits s1 < 2 ^ 32 -> 0 <= is_ncode s1 < 2 ^ 32 ->
  0 <= is_nlen s1 < 2 ^ 32 -> 0 <= is_ndist s1 < 2 ^ 32 -> 0 <= is_have s1 < 2 ^ 32 -> 0 <= is_was s1 < 2 ^ 32 ->
  InflateInv.ARRB (is_lens s1) (is_work s1) (is_codes s1) ->
  arr_len (is_lens s1) = 320 -> arr_len (is_work s1) = 288 -> arr_len (is_codes s1) = 1444 ->
  is_window_blk s1 = None -> arr_len (is_window s1) = 0 ->
  InflateInvCall.UI (rk_upd (rw_upd s1)).
Proof.
  intros s1 CK0 HW HB HC HL HO HE HLB HDB HNC HNL HND HHV HWS AB A1 A2 A3 WB WL.
  destruct (InflateInvApi.reset_ok ivar_ref s1 iz0 _ _ _ (r_model ivar_ref s1 iz0 eq_refl CK0) eq_refl A1 A2 A3)
    as (SI & BS & CK).
  split; [| exact (conj SI (conj BS CK))].
  unfold InflateInvCall.UR. split; [| split].
  - unfold InflateInv.SRNGq. rkp. rwp. rewrite HB. try rewrite WB. try rewrite WL. unfold HEAD, SYNC. srngv.
  - rkp. cbn. lia.
  - rkp. rwp. rewrite WB. split; [exact WL| reflexivity].
Qed.

Lemma wcl_rr : forall s1, is_wbits s1 = 15 -> InflateInvW.WCL (rk_upd (rw_upd s1)).
Proof. intros s1 HB. unfold InflateInvW.WCL. rkp. rwp. rewrite HB. intros H. discriminate H. Qed.

Lemma arrb_init31 : forall j, InflateInv.ARRB (is_lens (init31_pre j)) (is_work (init31_pre j)) (is_codes (init31_pre j)).
Proof.
  intros j. split; [| split].
  - intros i Hi. exact (arr16_range (fun _ => 0) 152 320 i Hi).
  - intros i Hi. exact (arr16_range (fun _ => 0) 792 288 i Hi).
  - intros i Hi. exact (arr32_range (fun _ => 0) 1368 1444 i Hi).
Qed.

Lemma ui_init31 : forall j, InflateInvCall.UI (rk_upd (rw_upd (init31_pre j))).
Proof.
  intros j. pose proof (init31_facts j) as (W6 & WB & WL & B15 & A1 & A2 & A3).
  apply (ui_rr (init31_pre j) (init31_pre_check j) ltac:(rewrite W6; lia) B15
           (DeflInitLib.init_u64_range (fun _ => 0) 32 0)
           (DeflInitLib.init_u32_range (fun _ => 0) 92 0) (DeflInitLib.init_u32_range (fun _ => 0) 96 0)
           (DeflInitLib.init_u32_range (fun _ => 0) 100 0) (DeflInitLib.init_u32_range (fun _ => 0) 120 0)
           (DeflInitLib.init_u32_range (fun _ => 0) 124 0) (DeflInitLib.init_u32_range (fun _ => 0) 128 0)
           (DeflInitLib.init_u32_range (fun _ => 0) 132 0) (DeflInitLib.init_u32_range (fun _ => 0) 136 0)
           (DeflInitLib.init_u32_range (fun _ => 0) 140 0) (DeflInitLib.init_u32_range (fun _ => 0) 7152 0)
           (arrb_init31 j) A1 A2 A3 WB WL).
Qed.

Lemma wcl_init31 : forall j, InflateInvW.WCL (rk_upd (rw_upd (init31_pre j))).
Proof. intros j. pose proof (init31_facts j) as (_ & _ & _ & B15 & _). exact (wcl_rr (init31_pre j) B15). Qed.

(** IRepS.isk_rangesS of a reset, from the fields the reset keeps (a variable state: see ui_rr). *)
Lemma rng_reset : forall X,
  -2^31 <= is_wrap X < 2^31 -> 0 <= is_wbits X < 2^32 -> 0 <= is_check X < 2^64 ->
  0 <= is_length X < 2^32 -> 0 <= is_offset X < 2^32 -> 0 <= is_extra X < 2^32 ->
  0 <= is_lenbits X < 2^32 -> 0 <= is_distbits X < 2^32 -> 0 <= is_ncode X < 2^32 ->
  0 <= is_nlen X < 2^32 -> 0 <= is_ndist X < 2^32 -> 0 <= is_have X < 2^32 -> 0 <= is_was X < 2^32 ->
  (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens X) i < 2^16) ->
  (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work X) i < 2^16) ->
  (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes X) i < 2^32) ->
  (forall i, 0 <= i < arr_len (is_window X) -> 0 <= arr_get (is_window X) i < 256) ->
  isk_rangesS (rk_upd (rw_upd X)).
Proof.
  intros X HW HB HC HL HO HE HLB HDB HNC HNL HND HHV HWS AL AW AC AWN.
  unfold isk_rangesS. rkp. rwp. unfold HEAD, SYNC. srngv.
Qed.
