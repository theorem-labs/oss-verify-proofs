(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_st2G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_st2G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_st2G.v, source md5                                  *)
(* reloc-w5rtu 5b4e4356f03fa4500573cf3d1bee3e71 *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_ukit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ust_siteB_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc n nextlen curlen : Z) (PB : arr) (PD BB BV : Z)
    (x1 x24 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x8 x9 x18 x19 x26 x27 wbb m',
    ms' = MS (ustRG L T mc n nextlen x1 x8 x9 x18 x19 (wz curlen) x24 (wz BV) x26 x27 sp gp tp) F (wz (symaddr (Symbols.Ubsan.s_send_tree + 0x698)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

Lemma st_siteBG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc n nextlen curlen V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (x1 x8 x9 x18 x19 x24 x25 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc curlen -> l = arr_get bdl curlen ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 -> 0 <= curlen < 39 ->
  0 <= V < 32768 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (ust_siteB_postG L WS HS LB s T mc n nextlen curlen (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) x1 x24 sp gp tp F fc m)
      (MS (ustRG L T mc n nextlen x1 x8 x9 x18 x19 (wz curlen) x24 x25 x26 x27 sp gp tp) F (wz (symaddr (Symbols.Ubsan.s_send_tree + 0x3ec)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB Rcl RV Rl RBV RPD ROOM. unfold ustRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDB m (munch_refl _ _) (wmono_refl _ _) MI curlen Rcl) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  replace (dl_As L + 2748 + 4 * curlen) with (dl_As L + 2748 + curlen * 4) in RDc, RDl by lia.
  clear EV El.
  ustep ST_TRAPG. ustep ST_TRAPG. zs2. shl_norm. zs2. ustep ST_TRAPG.
  zs. rewrite (zx16_small l) by lia. zs2. zs2.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep ST_TRAPG. ustep ST_TRAPG. zs. rewrite (zx16_small V) by lia. zs2. zs2. shl_g0. ustep ST_TRAPG.
    zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs2. zstep.
    apply evt_done. unfold ust_siteB_postG, ustRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend| exact LO].
  - (* [comment removed for export] *)
    ustep ST_TRAPG. ustep ST_TRAPG. zs. rewrite (zx16_small V) by lia. zs2. zs2. shl_g0. ustep ST_TRAPG.
    zs. zs. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x464)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x464)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x498)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x498)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x4b4)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x4b4)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs2. zs2. zstep.
    zstep. br_true.
    reg_as (l + BV + -16) (BV + l - 16). zstep.
    apply evt_done. unfold ust_siteB_postG, ustRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.
