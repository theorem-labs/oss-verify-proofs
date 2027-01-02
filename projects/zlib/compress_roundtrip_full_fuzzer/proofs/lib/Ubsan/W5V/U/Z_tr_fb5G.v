(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_fb5G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_fb5G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_fb5G.v, source md5                                  *)
(* reloc-w5rtu 01db405ba4a49ec6da8677228c532e0c *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st4.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_trees_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_defl_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_kitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_tr_emitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_cb5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition tfb_d3_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a7 w pcx m',
    ms' = MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) w (wz (mb + -3)) (wz 13) (wz BV) a7
                (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x898)%Z) /\ BV <= 12) \/ (pcx = (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x77c)%Z) /\ 13 <= BV)).

Lemma tfb_d3kG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a3 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 11 -> 0 <= PD -> 0 <= mb <= 18 ->
  evt usegs (tfb_d3_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) a3 w (wz 12) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x86c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD Rmb. unfold utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs. zs. sb_or w1 LO BB (exact HW).
  zstep. zs2. zstep. zs2. zs2.
  zstep. br_cases K2.
  - dsite_finG tfb_d3_postG ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia) ltac:(exact LO) ltac:(right).
  - dsite_finG tfb_d3_postG ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia) ltac:(exact LO) ltac:(left).
Qed.

Lemma tfb_d3fG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a3 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 12 <= BV <= 16 -> 0 <= PD -> PD + 2 <= 4 * LB -> 0 <= mb <= 18 ->
  evt usegs (tfb_d3_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (ds_d_max_code s) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_d_max_code s) 5) (sbF_BV BV 5)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) a3 w (wz 12) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x6b0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD ROOM Rmb. unfold utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs2. rewrite (land16_small (ds_d_max_code s)) by lia.
  zs2. zs2. shl_g0. ustep TF_TRAPG.
  zs. zs. zs. zs. sb_or w1 LO BB (exact HW).
  zs. zs. zstep. zs.
  uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x704)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x704)%Z).
  pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (ds_d_max_code s)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
  zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
  uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x738)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x738)%Z).
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (ds_d_max_code s)) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (ds_d_max_code s))) 8)) ltac:(apply hi8_lo16; exact LO).
  uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x75c)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x75c)%Z).
  zs2. rewrite srlw_val16 by lia.
  pose proof (shiftr_wrap16_range (ds_d_max_code s) (16 - BV) ltac:(lia)) as RSH.
  zs2. zstep. ustep TF_TRAPG. zstep. zs2. zs2. reg_as (BV + -11) (BV + 5 - 16).
  zstep. br_cases K2.
  - dsite_finG tfb_d3_postG ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(left).
  - dsite_finG tfb_d3_postG ltac:(do 6 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(right).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition tfb_d4_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a2 a3 a4 a5 a6 a7 w m',
    ms' = MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp w (wz BV) t2 (wz (mb + 1)) (wz (ds_l_max_code s + 1)) a2 a3 a4 a5 a6 a7
                (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x8b8)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma tfb_d4kG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 12 -> 0 <= PD -> 3 <= mb <= 18 ->
  evt usegs (tfb_d4_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) (sbF_BV BV 4)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) w (wz (mb + -3)) (wz 13) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x898)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD Rmb. unfold utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH. replace (mb + -3) with (mb - 3) by lia.
  zs2. ustep TF_TRAPG. zs. zs. sb_or w1 LO BB (exact HW).
  zstep. zs2. zs2. zstep.
  dsite_finG tfb_d4_postG ltac:(do 8 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 4) BV)) by lia) ltac:(exact LO) ltac:(idtac).
Qed.

Lemma tfb_d4fG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t0 t1 t2 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 13 <= BV <= 16 -> 0 <= PD -> PD + 2 <= 4 * LB -> 3 <= mb <= 18 ->
  evt usegs (tfb_d4_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (mb - 3) 4) (sbF_PD PD BV 4) (sbF_BB BB BV (mb - 3) 4) (sbF_BV BV 4)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) w (wz (mb + -3)) (wz 13) (wz BV) a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x77c)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY Rlm Rdm RBV RPD ROOM Rmb. unfold utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH. replace (mb + -3) with (mb - 3) by lia.
  zs2. ustep TF_TRAPG. zs2. rewrite (land16_small (mb - 3)) by lia.
  zs2. zs2. shl_g0. ustep TF_TRAPG.
  zs. zs. zs. zs. sb_or w1 LO BB (exact HW).
  zs. zs. zstep. zs.
  uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x7cc)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x7cc)%Z).
  pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (mb - 3)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
  zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
  uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x800)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x800)%Z).
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (mb - 3)) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (mb - 3))) 8)) ltac:(apply hi8_lo16; exact LO).
  uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x824)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x824)%Z).
  zs2. rewrite srlw_val16 by lia.
  pose proof (shiftr_wrap16_range (mb - 3) (16 - BV) ltac:(lia)) as RSH.
  zs2. zstep. zstep. br_true. zs2. zstep. reg_as (BV + -12) (BV + 4 - 16).
  dsite_finG tfb_d4_postG ltac:(do 8 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 4) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(idtac).
Qed.
