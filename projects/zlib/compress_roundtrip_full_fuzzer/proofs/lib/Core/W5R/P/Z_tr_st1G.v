(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_st1G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_st1.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 0b0c9479e9161bb2e7c9b8675b070801 *)
                                               
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5R.P.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition stRG (L : dlay) (T mc1 n nextlen : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) :=
  mkR ra sp gp tp (wz (dl_As L + 2748)) (wz 16) (wz 4) s0 s1 (wz (dl_As L)) (wz T) (wz mc1) (wz (dl_As L + 2047)) (wz nextlen) (wz n) (wz (dl_As L + 5936)) (wz 65535)
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 9) (wz 14) (wz 10) (wz 15).

Definition st_rep_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc1 n nextlen curlen k : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s3 s5 s6 s7 s8 wbb pcx m',
    ms' = MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz (k - 1)) s3 (wz BV) s5 s6 s7 s8 s9 s10 s11) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Plain.s_send_tree + 0x12c)%Z) /\ k - 1 <> 0) \/ (pcx = (symaddr (Symbols.Plain.s_send_tree + 0x15c)%Z) /\ k - 1 = 0)).

Lemma st_rep_iterG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc1 n nextlen curlen k V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s3 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc curlen -> l = arr_get bdl curlen ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 -> 0 <= curlen < 39 ->
  0 <= V < 65536 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) -> 1 <= k < 2^31 ->
  evt psegs (st_rep_postG L WS HS LB s T mc1 n nextlen curlen k (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) ra sp gp tp s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz k) s3 (wz BV) s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x12c)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB Rcl RV Rl RBV RPD ROOM Rk. unfold stRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDB m (munch_refl _ _) (wmono_refl _ _) MI curlen Rcl) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  replace (dl_As L + 2748 + 4 * curlen) with (dl_As L + 2748 + curlen * 4) in RDc, RDl by lia.
  clear EV El.
  zs2. rewrite (zx16_small l) by lia. zs2. rewrite (zx16_small V) by lia.
  zs2. zs2. zs2. zs2.
  sb_or w LO BB (rewrite lo16_sx16; exact HBB).
  zs2. zstep. br_cases K.
  -
    sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
    zs2. zs2. zs2. zs2. rewrite srlw_val16 by lia.
    zs2. zs2. zs2. zs2. reg_as (l + BV + -16) (BV + l - 16). reg_as (k + -1) (k - 1).
    zstep. br_cases K2.
    + apply evt_done. unfold st_rep_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|]. right. split; [reflexivity| lia].
    + apply evt_done. unfold st_rep_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|]. left. split; [reflexivity| lia].
  -
    zs2. zs2. zs2. reg_as (k + -1) (k - 1).
    zstep. br_cases K2.
    + apply evt_done. unfold st_rep_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [exact LO|]. left. split; [reflexivity| lia].
    + apply evt_done. unfold st_rep_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [exact LO|]. right. split; [reflexivity| lia].
Qed.
