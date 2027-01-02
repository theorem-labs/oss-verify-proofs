(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_fb4G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_fb4G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_fb4G.v, source md5                                  *)
(* reloc-w5rtu 2a9e1a1efd408683cce56895c23fd0a2 *)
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

Ltac dsite_finG POSTNAME EX MU WM GA GD Gpend DEC LOW SIDE :=
  apply evt_done; unfold POSTNAME, utfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV; DEC; EX;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [close_EMG GA GD Gpend|];
  first [ split; [LOW|]; SIDE; split; [reflexivity| lia] | LOW ].

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition tfb_d1_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp mb : Z) (PB : arr) (PD BB BV0 BV : Z)
    (ra gp tp t0 t1 t2 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a3 a4 a7 w m',
    ms' = MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) (wz BV0) (wz 65535) a3 a4 w (wz BV) a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x5ac)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV0) /\ bv_unsigned w mod 2^16 = BB mod 2^16.

Lemma tfb_d1G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp mb : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= last <= 1 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * LB) -> 0 <= mb <= 18 ->
  evt usegs (tfb_d1_postG L WS HS LB s sp last len bufp mb (sbF_PB PB PD BB BV (4 + last) 3) (sbF_PD PD BV 3) (sbF_BB BB BV (4 + last) 3) BV (sbF_BV BV 3)
                ra gp tp t0 t1 t2 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) (wz BV) a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x464)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HBB MI LAY Rl RBV RPD ROOM Rmb. unfold utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  zs2. zs2. zs2. zs2. zs2. rewrite slt_lxor by lia. replace (last + 4 <? last) with false by (symmetry; apply Z.ltb_ge; lia). reg_as (last + 4) (4 + last).
 
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs. zs. zs. sb_or w LO BB (rewrite lo16_sx16; exact HBB).
    zstep. zs2.
    dsite_finG tfb_d1_postG ltac:(do 5 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia) ltac:(exact LO) ltac:(idtac).
  - (* [comment removed for export] *)
    ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs2. rewrite (land16_small (4 + last)) by lia. zs2. zs2. shl_g0. ustep TF_TRAPG.
    zs. zs. zs. zs. zs. sb_or w LO BB (rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x4d4)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x4d4)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (4 + last)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x508)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x508)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (4 + last)) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (4 + last))) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x52c)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x52c)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (4 + last) (16 - BV) ltac:(lia)) as RSH.
    zs2. zstep. zstep. br_true. reg_as (BV + -13) (BV + 3 - 16).
    dsite_finG tfb_d1_postG ltac:(do 5 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(idtac).
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition tfb_d2_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 a3 a7 w pcx m',
    ms' = MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz mb) (wz (ds_l_max_code s + 1)) (wz 65535) a3 w (wz 12) (wz BV) a7
                (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x86c)%Z) /\ BV <= 11) \/ (pcx = (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x6b0)%Z) /\ 12 <= BV)).

Lemma tfb_d2G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last len bufp mb : Z) (PB : arr) (PD BB BV0 BV : Z) (w : word) (hB1 hB2 hB3 : list byte)
    (ra gp tp t0 t1 t2 a3 a4 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD w (wz BV0) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  rw_cells usegs m (dl_As L + 2904) (dsB_cells L s hB1 hB2 hB3) ->
  256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 0 <= BV <= 16 -> 0 <= PD -> (11 < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (tfb_d2_postG L WS HS LB s sp last bufp mb (sbF_PB PB PD BB BV (ds_l_max_code s - 256) 5) (sbF_PD PD BV 5) (sbF_BB BB BV (ds_l_max_code s - 256) 5) (sbF_BV BV 5)
                ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) (wz BV0) (wz 65535) a3 a4 w (wz BV) a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x5ac)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY GB Rlm Rdm RBV RPD ROOM. unfold utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH. unfold dsB_cells in GB.
  zs2. zs2. zstep. ustep TF_TRAPG. zs2. zs2. ustep TF_TRAPG. clear GB. zs2. zs2. rewrite slt_lxor by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. zs2. zs2.
  change (Z.lxor (Z.b2z true) 1) with 0. replace (ds_l_max_code s + -256) with (ds_l_max_code s - 256) by lia.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs. zs. sb_or w1 LO BB (exact HW).
    zstep. zs2. zstep. zs2. zs2. rewrite slt_lxor by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. zs2. zs2. change (Z.lxor (Z.b2z true) 1) with 0.
    reg_as (ds_d_max_code s + 1 + -1) (ds_d_max_code s).
    zstep. br_cases K2.
    + dsite_finG tfb_d2_postG ltac:(do 7 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia) ltac:(exact LO) ltac:(right).
    + dsite_finG tfb_d2_postG ltac:(do 7 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 5) BV)) by lia) ltac:(exact LO) ltac:(left).
  - (* [comment removed for export] *)
    ustep TF_TRAPG. zs2. ustep TF_TRAPG. zs2. rewrite (land16_small (ds_l_max_code s - 256)) by lia.
    zs2. zs2. shl_g0. ustep TF_TRAPG.
    zs. zs. zs. zs. sb_or w1 LO BB (exact HW).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x630)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x630)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (ds_l_max_code s - 256)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x664)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x664)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (ds_l_max_code s - 256)) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (ds_l_max_code s - 256))) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x688)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x688)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range (ds_l_max_code s - 256) (16 - BV) ltac:(lia)) as RSH.
    zs2. zstep. ustep TF_TRAPG. zstep. zs2. zs2. rewrite slt_lxor by lia. rewrite (proj2 (Z.ltb_lt _ _)) by lia. zs2. zs2. change (Z.lxor (Z.b2z true) 1) with 0.
    reg_as (ds_d_max_code s + 1 + -1) (ds_d_max_code s). reg_as (BV + -11) (BV + 5 - 16).
    zstep. br_cases K2.
    + dsite_finG tfb_d2_postG ltac:(do 7 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(left).
    + dsite_finG tfb_d2_postG ltac:(do 7 eexists) MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 5) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(right).
Qed.
