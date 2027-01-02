(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*              D6 sample (                     , deflate() at -0x1870) of live GzW/DeflGzHdr.v md5                                  onto rt292; Crc32Null is ZL2C's (rt292,        ); kit paths moved to W5R by                   *)
(** * GzW.DeflGzHdr: deflate()'s GZIP_STATE arm on gzio_fuzzer's image (gzhead = Z_NULL)
(* reloc_lits: moved to the unpatched link (inv3) *)

    From deflate's status dispatch at         with status 57: strm->adler = crc32(0, Z_NULL, 0), the ten
    header bytes 1f 8b 08 00 00 00 00 00 xfl 03, status = BUSY_STATE, flush_pending, and then either the early
    return (pending <> 0) or the blocks (       ), as Deflate.deflate_gzip_header says.  The shape follows
    submission 5's zlib-header arm (P.Zg_defl_hdr.defl_hdrg). *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_defl_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_slow_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_slow_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_arms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_flushpend.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.SendModel ubsan_halts.Z.FillWinModel ubsan_halts.Z.DeflateSafe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZL2C.Crc32Null.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the XFL header byte *)
Definition gz_xfl (s : deflate_state) : Z :=
  if ds_level s =? 9 then 2
  else if (Z_HUFFMAN_ONLY <=? ds_strategy s) || (ds_level s <? 2) then 4 else 0.

(** the state after the header bytes, before flush_pending, as the model computes it ... *)
Definition gzhdr_chain (s : deflate_state) : deflate_state :=
  let s := set_strm s (cset_adler (ds_strm s) crc32_init) in
  let s := put_byte s 31 in
  let s := put_byte s 139 in
  let s := put_byte s 8 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s 0 in
  let s := put_byte s (gz_xfl s) in
  let s := put_byte s OS_CODE in
  set_status s BUSY_STATE.

(** ... and flat: four field updates.  (Reducing the chain's projections after unfolding put_byte copies each
    state three times, 3^10 in all; the flat form is what the machine proof works with.) *)
Definition gzhdr_pb (s : deflate_state) : arr :=
  arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (arr_set (ds_pending_buf s)
    (ds_pending s) (wrap8 31))
    (ds_pending s + 1) (wrap8 139))
    (ds_pending s + 1 + 1) (wrap8 8))
    (ds_pending s + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl s)))
    (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 OS_CODE).

Definition gzhdr_st (s : deflate_state) : deflate_state :=
  set_status (set_pending (set_pending_buf (set_strm s (cset_adler (ds_strm s) crc32_init)) (gzhdr_pb s))
                          (ds_pending s + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1))
             BUSY_STATE.

Lemma gzhdr_chain_st : forall s, gzhdr_chain s = gzhdr_st s.
Proof. intros s. destruct s. reflexivity. Qed.

Lemma gzip_header_eq : forall s,
  deflate_gzip_header s =
  (let s5 := flush_pending (gzhdr_st s) in
   if negb (ds_pending s5 =? 0) then (set_last_flush s5 (-1), Some Z_OK) else (s5, None)).
Proof.
  intros s. rewrite <- gzhdr_chain_st.
  unfold deflate_gzip_header, gzhdr_chain, gz_xfl. cbv zeta. reflexivity.
Qed.

(** deflate at the status dispatch's GZIP_STATE test (       ), a3 = status *)
Definition DKG (L : dlay) (flush : Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem)
    (Q : machine_state -> Prop) (X : deflate_state) : Prop :=
  forall (y1 y5 y6 y7 y12 y14 y15 y16 y17 y18 y19 y21 y22 y28 y29 y30 y31 : word) (m' : mem),
    DINV L rest0 lo r me X m' ->
    evt psegs Q (MS (deflR L flush r y1 y5 y6 y7 (wz (dl_S L)) (wz flush) y12 (wz (ds_status X)) y14 y15 y16 y17 y18 y19
                       y21 y22 y28 y29 y30 y31)
                    F (wz (symaddr (Symbols.Plain.s_deflate + 0x334)%Z)) fc None m' (seg_rom psegs)).

(** the machine's XFL computation at level <> 9: ((level < 2) | (strategy >= 2)) << 2 *)
Lemma xfl_byte_ne9 : forall X, 0 <= ds_level X <= 9 -> ds_level X <> 9 -> 0 <= ds_strategy X <= 4 ->
  bv_unsigned (wz (Z.shiftl (Z.lor (Z.b2z (Z.lxor (ds_level X) 9223372036854775808 <? 9223372036854775810))
                               (Z.lxor (Z.b2z (Z.lxor (ds_strategy X) 9223372036854775808 <? 9223372036854775810)) 1))
                       2)) mod 2^8
  = wrap8 (gz_xfl X) mod 2^8.
Proof.
  intros X HL HN HS. unfold gz_xfl.
  remember (ds_level X) as lv eqn:Elv. remember (ds_strategy X) as st eqn:Est. clear Elv Est X.
  assert (Cl : lv = 0 \/ lv = 1 \/ lv = 2 \/ lv = 3 \/ lv = 4 \/ lv = 5 \/ lv = 6 \/ lv = 7 \/ lv = 8) by lia.
  assert (Cs : st = 0 \/ st = 1 \/ st = 2 \/ st = 3 \/ st = 4) by lia.
  destruct Cl as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]];
    destruct Cs as [->|[->|[->|[->| ->]]]]; vm_compute; reflexivity.
Qed.

Ltac pbs ARR A idx v RNG := lazymatch type of ARR with u8arr _ _ _ (av8 ?a ?n) => pb_store ARR a n A idx v RNG end.

Section GZHDR.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).
Hypothesis CTX : defl_ctx L inp rest0 lo r me.
Hypothesis HTFB : tr_flush_bits_stmt.

Lemma defl_gzhdr : forall (Q : machine_state -> Prop) (X : deflate_state),
  ds_status X = 57 -> ds_gzhead X = 0 -> 0 <= ds_level X <= 9 -> 0 <= ds_strategy X <= 4 ->
  0 <= ds_pending X -> ds_pending X + 10 <= 65536 -> ds_lit_bufsize X = 16384 ->
  0 <= cs_avail_out (ds_strm X) < 2^31 ->
  fp_ok (gzhdr_st X) -> ds_status (flush_pending (gzhdr_st X)) = 113 -> 0 <= ds_pending (flush_pending (gzhdr_st X)) < 2^64 ->
  Box (length (cs_out_rev (ds_strm (flush_pending (gzhdr_st X)))) <= length rest0)%nat ->
  (ds_pending (flush_pending (gzhdr_st X)) <> 0 -> DKL L flush rest0 lo r F fc me Q (flush_pending (gzhdr_st X))) ->
  (ds_pending (flush_pending (gzhdr_st X)) = 0 -> DK L flush rest0 lo r F fc me Q (symaddr (Symbols.Plain.s_deflate + 0xcc4)%Z) (flush_pending (gzhdr_st X))) ->
  DKG L flush rest0 lo r F fc me Q X.
Proof.
  intros Q X EST GZH LV SG RP0 RP10 LBS RAO FPOK STF RPF ROOMF KL K90.
  unfold DKG. intros until m'. intros (DR & DOUT & ROOM & FR & STK & MU & WM & MI).
  destruct CTX as [LOsp SP16 LAY BEL IO RELRO DIN]. unfold Z_DEFLATE_IN_STACK, Z_SLOW_STACK in LOsp. apply box in SP16.
  destruct DR as [ZS ST]. destruct ST as [GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend LENS LAY1].
  open_zs ZS. open_A GA. rewrite GZH in GA. open_pend Gpend. pose proof (ln_pend _ LENS) as Lpend.
  lay_open LAY. below_open BEL. pose proof IO as I0. io_open I0.
  unfold deflR. unfold defl_frame in FR. unfold defl_W in MU.
  pose proof (munch_refl [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + 212); (dl_Ab L, dl_Ab L + 65536)] m') as MUf.
  pose proof (wmono_refl psegs m') as WMf.
  assert (RLV : - 2^31 <= ds_level X < 2^31) by lia. assert (RSG : - 2^31 <= ds_strategy X < 2^31) by lia.
  rewrite EST.
  (* status = 57: crc32(0L, Z_NULL, 0) *)
  zs. zstep. closed_br.
  zs. zs. zs. zs.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?m _) => eapply evt_cut; [eapply crc32_null_spec; eassumption| ] end.
  post_call psegs m'.
  (* strm->adler = 0, then the bytes 1f 8b 08 *)
  do 9 zs.
  pbs Gpend (dl_Ab L) (ds_pending X) (wrap8 31) ltac:(vm_compute; reflexivity).
  do 6 zs. pbs Gpend (dl_Ab L) (ds_pending X + 1) (wrap8 139) ltac:(vm_compute; reflexivity).
  do 6 zs. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1) (wrap8 8) ltac:(vm_compute; reflexivity).
  (* gzhead == Z_NULL: four zero MTIME bytes and a zero FLG byte, then XFL and OS *)
  zs. zstep. closed_br.
  do 5 zs. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  do 5 zs. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  do 5 zs. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  do 5 zs. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  do 5 zs. pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 0) ltac:(vm_compute; reflexivity).
  zs. zs. zstep.
  if_cases KL9; zify_cond KL9; rewrite ?unsigned_lit in KL9 by lia; [do 6 zs| do 2 zs].
  all: do 5 zs.
  1: pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl X)) ltac:(exact (xfl_byte_ne9 X LV KL9 SG)).
  2: pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 (gz_xfl X))
       ltac:(unfold gz_xfl; rewrite KL9; vm_compute; reflexivity).
  all: do 7 zs.
  all: pbs Gpend (dl_Ab L) (ds_pending X + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (wrap8 OS_CODE) ltac:(vm_compute; reflexivity).
  all: zs. all: zs.
  all: name_mem mC.
  (* both level cases from here on: the header is in place, status = BUSY_STATE, a0 = strm *)
  all: tr_groups MUf WMf.
  all: assert (ESP : bv_unsigned (wz (bv_unsigned (r_sp r) + -64)) = bv_unsigned (r_sp r) + -64) by (apply unsigned_lit; lia).
  all: assert (DRH : DREP mC L (gzhdr_st X))
         by (split;
             [ unfold gzhdr_st, crc32_init; dsred; do 4 eexists; unfold zs_call_cells, zs_priv_cells; cbn [app]; dsred;
               close_cells ZS
             | unfold gzhdr_st;
               constructor; [do 5 eexists; unfold dsA_cells, BUSY_STATE; dsred; close_cells GA| exact GB| exact GC| exact GD
                            | exact Glt| exact Gdt| exact Gbt| exact Gblc| exact Gheap| exact Gdep| exact Gwin| exact Gprev
                            | exact Ghead| unfold dpend; dsred; exact Gpend| unfold gzhdr_pb; close_lens_set LENS| exact LAY1] ]).
  all: assert (DOH : dout mC L rest0 (ds_strm (gzhdr_st X)))
         by (unfold gzhdr_st; dsred; apply (dout_munch _ m' mC L rest0 _ DOUT ROOM MUf WMf); cbn [disjoint_from]; slia).
  all: clear ZS GA GB GC GD Glt Gdt Gbt Gblc Gheap Gdep Gwin Gprev Ghead Gpend MUf WMf.
  all: eapply evt_cut;
    [ eapply (flush_pending_spec HTFB L (gzhdr_st X) rest0 (zlength inp) lo);
      [ exact DRH| exact DOH| eassumption| rewrite ESP; exact STK| rewrite ESP; lia| rewrite ESP; unfold dlay_below; lia
      | exact IO| exact FPOK| unfold gzhdr_st; dsred; rewrite LBS; reflexivity| unfold gzhdr_st; dsred; exact RAO
      | exact (unbox _ ROOMF)| reflexivity ]
    | post_call psegs mC ].
  all: name_mem mD.
  (* post_call's names for flush_pending_post's stk, DREP and dout *)
  all: rename PC into STKF, PC0 into DRF, POST into DOF.
  all: rewrite ESP in STKF.
  all: assert (DIF : DINV L rest0 lo r me (flush_pending (gzhdr_st X)) mD)
         by (split; [exact DRF|]; split; [exact DOF|]; split; [exact ROOMF|]; split; [exact FR|]; split; [exact STKF|];
             split; [exact MU|]; split; [exact WM| eassumption]).
  all: destruct DRF as [_ STF']; destruct STF' as [GA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]; open_A GA.
  all: assert (RSTF : - 2^31 <= ds_status (flush_pending (gzhdr_st X)) < 2^31) by lia.
  all: zs. all: zstep. all: if_cases KP; zify_cond KP; rewrite ?unsigned_lit in KP by lia.
  (* pending <> 0: return Z_OK with last_flush = -1 *)
  1,3: unfold DKL, deflR in KL; eapply (KL ltac:(lia)); exact DIF.
  (* pending = 0: status 113 falls through the EXTRA/NAME/COMMENT/HCRC tests to the blocks *)
  all: zs; rewrite STF; zs; zs.
  all: zs; zstep; closed_br; zs; zstep; closed_br; zs; zstep; closed_br; zs.
  all: unfold DK, deflR in K90; eapply (K90 ltac:(lia)); exact DIF.
Qed.
End GZHDR.
