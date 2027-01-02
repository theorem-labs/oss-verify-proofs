(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_windupG — U G copy of                     at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_windupG.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_windupG.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                      md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_windupG.v, source md5                                  *)
(* reloc-w5rtu 1b8d1c6bef804017cf8dcfad91146cf7 *)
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

Definition Z_BI_WINDUP : Z := (symaddr Symbols.Ubsan.s_bi_windup).
Definition wuF_PBG (PB : arr) (PD BB BV : Z) : arr :=
  if 8 <? BV then arr_set (arr_set PB PD (wrap8 (Z.land BB 255))) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8))
  else if 0 <? BV then arr_set PB PD (wrap8 BB) else PB.
Definition wuF_PDG (PD BV : Z) : Z := if 8 <? BV then PD + 1 + 1 else if 0 <? BV then PD + 1 else PD.
Lemma bi_windup_wuFG : forall s PB PD BB BV, bi_windup (upd4 s PB PD BB BV) = upd4 s (wuF_PBG PB PD BB BV) (wuF_PDG PD BV) 0 0.
Proof.
  intros. unfold wuF_PBG, wuF_PDG. destruct (Z.ltb_spec 8 BV) as [C|C].
  - rewrite bi_windup_eq2 by (rewrite upd4_bi_valid; exact C). rewrite !upd4_pending_buf, !upd4_pending, !upd4_bi_buf. apply upd4_upd4.
  - destruct (Z.ltb_spec 0 BV) as [C0|C0].
    + rewrite bi_windup_eq1 by (rewrite upd4_bi_valid; lia). rewrite !upd4_pending_buf, !upd4_pending, !upd4_bi_buf. apply upd4_upd4.
    + rewrite bi_windup_eq0 by (rewrite upd4_bi_valid; lia). rewrite !upd4_pending_buf, !upd4_pending. apply upd4_upd4.
Qed.
Definition bi_windup_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (PB : arr) (PD : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 a4 a5 a6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD (wz 0) (wz 0).
Lemma bi_windup_specG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> mem_inv usegs m -> dlayR L WS HS LB ->
  bv_unsigned wbb mod 2^16 = BB mod 2^16 ->
  0 <= BV <= 16 -> 0 <= PD -> wuF_PDG PD BV <= 4 * LB ->
  a0 = wz (dl_As L) ->
  evt usegs (bi_windup_postG L WS HS LB s (wuF_PBG PB PD BB BV) (wuF_PDG PD BV)
                ra sp gp tp t0 t1 t2 s0 s1 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz Z_BI_WINDUP) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH MI LAY LO RBV RPD ROOM ->. unfold Z_BI_WINDUP.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH. unfold wuF_PDG in ROOM.
  pose proof (lgo_s _ _ _ _ (proj1 LAY)) as BK. unfold blk_ok in BK.
  zs2. al8 (dl_As L). gF.
  do 3 zstep. zs2. zstep.
  zstep. br_cases K.
  -
    zstep. br_cases K0.
    +
      zs2. zs2. gF. zs2. zs2. zs2. zs2. zs2. zstep.
      apply evt_done. unfold bi_windup_postG, wuF_PBG, wuF_PDG. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMG GA GD Gpend.
    +
      rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) in ROOM by lia.
      do 6 zstep.
          gF. zs2. zs2. zs2. gX. gF.
      pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 BB) ltac:(apply lo8_wrap8; rewrite lo16_zx16; exact LO).
      zs2. zs2. gF. zs2. zs2. zs2. zs2. zs2. zstep.
      apply evt_done. unfold bi_windup_postG, wuF_PBG, wuF_PDG. rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) by lia. do 8 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMG GA GD Gpend.
  -
    rewrite (proj2 (Z.ltb_lt 8 BV)) in ROOM by lia.
    do 6 zstep.
      gF. zs2. zs2. zs2. gX. gF.
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land BB 255)) ltac:(apply lo8_wrap8_land; rewrite lo16_zx16; exact LO).
    zstep. zstep. rd_c2 GD 55%nat 1. zsb. zs2. zs2. zstep.
      gF. zs2. zs2. zs2. rewrite xor_guard by lia. gT.
    gF.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land BB 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8)) ltac:(apply hi8_lo16; exact LO).
    zs2. zs2. gF. zs2. zs2. zs2. zs2. zs2. zstep.
    apply evt_done. unfold bi_windup_postG, wuF_PBG, wuF_PDG. rewrite (proj2 (Z.ltb_lt 8 BV)) by lia. do 8 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMG GA GD Gpend.
Qed.
