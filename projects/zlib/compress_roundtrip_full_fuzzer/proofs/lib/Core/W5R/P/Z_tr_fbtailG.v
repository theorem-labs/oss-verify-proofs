(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_fbtailG — generated G copy of rtws1                     at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                     md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_fbtail.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt cb417366853e3b0cb398cb9399973d87 *)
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

Definition tfb_windup_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (PB : arr) (PD : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists a0 a1 a2 a3 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x94c)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD (wz 0) (wz 0).

Lemma tfb_windupG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (PB : arr) (PD BB BV : Z)
    (ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD (wz BB) (wz BV) -> mem_inv psegs m -> dlayR L WS HS LB ->
  0 <= BV <= 16 -> 0 <= BB < 2^16 -> 0 <= PD -> wuF_PDG PD BV <= 4 * LB ->
  evt psegs (tfb_windup_postG L WS HS LB s (wuF_PBG PB PD BB BV) (wuF_PDG PD BV)
                ra sp gp tp t0 t1 t2 (wz (dl_As L)) s1 a4 a5 a6 a7 s2 s3 s4 (wz (dl_As L + 5912)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (mkR ra sp gp tp t0 t1 t2 (wz (dl_As L)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (dl_As L + 5912)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x8d8)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EMH MI LAY RBV RBB RPD ROOM.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  lay_openR LAY. open_EMG EMH. unfold wuF_PDG in ROOM.
  zs2. zs2. zstep. br_cases K.
  -
    zstep. br_cases K0.
    +
      zs2. zs2. zs2. zs2. zs2. zs2. zs2. (* 1.4 bi_windup: lw, sh, add, and, add, sw, sw bi_used *)
      apply evt_done. unfold tfb_windup_postG, wuF_PBG, wuF_PDG. rewrite !(proj2 (Z.ltb_ge _ _)) by lia. do 5 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMG GA GD Gpend.
    +
      rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) in ROOM by lia.
      zs2. zs2. rd_c2 GD 55%nat 0. zsb. zs2. zs2. zs2.
      pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 BB) ltac:(apply b0_val_w; lia).
      zs2. zs2. zs2. zs2. zs2. zs2. zs2. (* 1.4 bi_windup: lw, sh, add, and, add, sw, sw bi_used *)
      apply evt_done. unfold tfb_windup_postG, wuF_PBG, wuF_PDG. rewrite (proj2 (Z.ltb_ge 8 BV)), (proj2 (Z.ltb_lt 0 BV)) by lia. do 5 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMG GA GD Gpend.
  -
    rewrite (proj2 (Z.ltb_lt 8 BV)) in ROOM by lia.
    zs2. zs2. rd_c2 GD 55%nat 0. zsb. zs2. zs2. zs2.
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land BB 255)) ltac:(apply b0_val_land; lia).
    zs2. zs2. rd_c2 GD 55%nat 1. zsb. zs2. zs2. zs2. zs2.
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land BB 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 BB) 8)) ltac:(apply b1_val; lia).
    zs2. zs2. zs2. zs2. zs2. zs2. zs2. (* 1.4 bi_windup: lw, sh, add, and, add, sw, sw bi_used *)
    apply evt_done. unfold tfb_windup_postG, wuF_PBG, wuF_PDG. rewrite (proj2 (Z.ltb_lt 8 BV)) by lia. do 5 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. close_EMG GA GD Gpend.
Qed.
