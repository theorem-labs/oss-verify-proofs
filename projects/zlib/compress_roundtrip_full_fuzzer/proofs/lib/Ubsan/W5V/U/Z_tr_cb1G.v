(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_cb1G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_cb1G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_cb1G.v, source md5                                  *)
(* kreplay: replayed numerals moved to the unpatched link *)
(* reloc-w5rtu 3684c42fd5a117e1722922c2587f207f *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.TreesTab ubsan_halts.Z.SendModel
  ubsan_halts.Z.BitsModel ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel
  ubsan_halts.Z.CompressModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition CB_TRAPG : Z := (symaddr (Symbols.Ubsan.s_compress_block + 0x840)%Z).
Definition ucbRG (L : dlay) (LT DT sx : Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) :=
  mkR ra sp gp tp (wz (-20)) (wz 256) (wz 4) s0 s1 (wz (dl_As L)) (wz LT) (wz DT) (wz (dl_As L + 5888)) (wz sx) (wz 1) (wz 16) (wz 31)
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (wz 65535) (wz (symaddr Symbols.Ubsan.s__length_code)) (wz 18446744073709478775) (wz 32768).

(* [comment removed for export] *)
Definition ucb_postG (EXIT : Z) (L : dlay) (WS HS LB : Z) (s : deflate_state) (LT DT sx : Z) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 wbb m',
    ms' = MS (ucbRG L LT DT sx ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz EXIT) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

(* [comment removed for export] *)
Lemma cb_S1G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl : arr) (LT DT sx lc : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s0 s1 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m LT lfc ldl 286 -> 0 <= lc < 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  0 <= arr_get lfc lc < 32768 -> 0 <= arr_get ldl lc <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - arr_get ldl lc < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (ucb_postG (symaddr (Symbols.Ubsan.s_compress_block + 0xa0)%Z) L WS HS LB s LT DT sx (sbF_PB PB PD BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_PD PD BV (arr_get ldl lc))
                          (sbF_BB BB BV (arr_get lfc lc) (arr_get ldl lc)) (sbF_BV BV (arr_get ldl lc)) ra sp gp tp s11 F fc m)
      (MS (ucbRG L LT DT sx ra sp gp tp s0 s1 (wz lc) s3 s4 s5 s6 s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Ubsan.s_compress_block + 0x218)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HBB MI LAY RDL Rlc RLT1 RLT2 ALT RV Rl RBV RPD ROOM. unfold ucbRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI lc Rlc) as [RDc RDl].
  ustep CB_TRAPG. shl_norm. uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x23c)%Z) CB_TRAPG.
  zs. rewrite (zx16_small (arr_get ldl lc)) by lia. zs2. zs. rewrite (zx16_small (arr_get lfc lc)) by lia.
  set (V := arr_get lfc lc) in *. set (l := arr_get ldl lc) in *. clearbody V l.
  do 4 zs2.
  shl_g0. zs2. zs2. shl_g1.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep CB_TRAPG. zs.
      zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs2. zstep.
      reg_as (BV + l) (BV + l).
    apply evt_done. unfold ucb_postG, ucbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 13 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| exact LO].
  - (* [comment removed for export] *)
    ustep CB_TRAPG. zs. zs. zs. zs. zs.
      sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
      uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x2a4)%Z) CB_TRAPG.
      pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x2d8)%Z) CB_TRAPG.
      pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x2f4)%Z) CB_TRAPG.
      zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs2. zs2. zstep.
      zstep. br_true. zstep.
      reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold ucb_postG, ucbRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 13 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.

(* [comment removed for export] *)
Definition cb_S6_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp t1 t2 a3 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 s0 s1 a0 a1 a2 a4 a5 a6 a7 wbb m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s_compress_block + 0x80c)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16.

(* [comment removed for export] *)
Lemma cb_S6G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (lfc ldl : arr) (LT V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get lfc 256 -> l = arr_get ldl 256 ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m LT lfc ldl 286 -> 0 < LT -> LT + 4 * 286 < 2^63 -> LT mod 2 = 0 ->
  0 <= V < 32768 -> 0 <= l <= 16 ->
  0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (cb_S6_postG L WS HS LB s (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l)
                ra sp gp tp t1 t2 (wz (dl_As L + 5888)) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (dl_As L)) (wz LT) a2 (wz (dl_As L + 5888)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s_compress_block + 0x6ec)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDL RLT1 RLT2 ALT RV Rl RBV RPD ROOM.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDL m (munch_refl _ _) (wmono_refl _ _) MI 256 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x710)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x710)%Z).
  zs. rewrite (zx16_small l) by lia. zs2. zs. rewrite (zx16_small V) by lia.
  clear EV El.
  do 5 zs2. shl_g0. zs2. zs2. shl_g1.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep CB_TRAPG. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs2. zstep.
    apply evt_done. unfold cb_S6_postG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| exact LO].
  - (* [comment removed for export] *)
    ustep CB_TRAPG. zs. zs. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x77c)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x77c)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x7b0)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x7b0)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s_compress_block + 0x7d4)%Z) CB_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_compress_block + 0x7d4)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs2. zs2. zstep.
    zstep. br_true. zstep.
    reg_as (l + BV + -16) (BV + l - 16).
    apply evt_done. unfold cb_S6_postG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
    split; [close_EMG GA GD Gpend| apply lo16_unsigned_wz].
Qed.
