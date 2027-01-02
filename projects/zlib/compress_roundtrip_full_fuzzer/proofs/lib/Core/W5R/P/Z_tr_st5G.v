(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_st5G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_st5.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 7935c070b81494bce1ffccde2aa37d59 *)
                                               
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_cb3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st4G.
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

Definition st_tail_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc1 n nextlen curlen : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s1 s4 s5 s6 s7 wbb pcx m',
    ms' = MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) s1 (wz 0) (wz BV) s4 s5 s6 s7 s8 s9 s10 s11) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Plain.s_send_tree + 0x164)%Z) /\ nextlen <> 0) \/ (pcx = (symaddr (Symbols.Plain.s_send_tree + 0x538)%Z) /\ nextlen = 0)).

Lemma st_x36_keepG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc1 n nextlen curlen V V' : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra sp gp tp s1 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  V' mod 2^16 = V mod 2^16 -> 0 <= BV <= 14 -> 0 <= PD -> 0 <= nextlen < 65536 ->
  evt psegs (st_tail_postG L WS HS LB s T mc1 n nextlen curlen (sbF_PB PB PD BB BV V 2) (sbF_PD PD BV 2) (sbF_BB BB BV V 2) (sbF_BV BV 2) ra sp gp tp s8 s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) s1 w (wz BV) (wz (bv_swrap 32 (Z.shiftl V' (BV mod 32)))) s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x3b4)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY EQV RBV RPD Rnl. unfold stRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV V V' EQV) in LO.
  zs2. zs2. zs2. zs2. zstep. br_cases K.
  - apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [exact LO|].
    left. split; [reflexivity| lia].
  - zstep.
    apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [exact LO|].
    right. split; [reflexivity| lia].
Qed.

Lemma st_x36_flushG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc1 n nextlen curlen V V' : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra sp gp tp s3 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  V' mod 2^16 = V mod 2^16 -> 0 <= V' < 2^32 -> 15 <= BV <= 16 -> 0 <= PD -> PD + 2 <= 4 * LB -> 0 <= nextlen < 65536 ->
  evt psegs (st_tail_postG L WS HS LB s T mc1 n nextlen curlen (sbF_PB PB PD BB BV V 2) (sbF_PD PD BV 2) (sbF_BB BB BV V 2) (sbF_BV BV 2) ra sp gp tp s8 s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) (wz V') w s3 (wz (bv_swrap 32 (Z.shiftl V' (BV mod 32)))) s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x3e8)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH HW MI LAY EQV RV' RBV RPD ROOM Rnl. unfold stRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. sb_or w1 LO BB (exact HW). rewrite (nbv_eqmG BB BV V V' EQV) in LO.
  sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
  sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
  zs2. zs2. zs2. zs2. rewrite srlw_val by lia. rewrite (wrap16_eqm16G V V' EQV).
  zs2. zs2. zs2. zs2. reg_as (BV + -14) (BV + 2 - 16).
  zstep. br_cases K.
  - apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|].
    left. split; [reflexivity| lia].
  - zstep.
    apply evt_done. unfold st_tail_postG, stRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt _ _)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|].
    right. split; [reflexivity| lia].
Qed.
