(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_st6G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_st6G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_st6G.v, source md5                                  *)
(* reloc-w5rtu 524367a9cfc7751f815718437132741c *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st3G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st5G.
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

Lemma cnt138_eqmG : forall cnt, (65535 + cnt + -9) mod 2^16 = (cnt - 10) mod 2^16.
Proof. intros. replace (65535 + cnt + -9) with (cnt - 10 + 1 * 2^16) by lia. apply Z.mod_add. lia. Qed.
Lemma land16_c138G : forall cnt, 10 <= cnt < 65546 -> Z.land (65535 + cnt + -9) 65535 = cnt - 10.
Proof. intros cnt H. replace (65535 + cnt + -9) with (65535 + (cnt - 10 + 3) + -2) by lia. apply land16_xG. lia. Qed.

Definition ust_c138_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc n nextlen curlen cnt : Z) (PB : arr) (PD BB BV : Z)
    (x1 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists w x9 x18 x19 x27 pcx m',
    ms' = MS (ustRG L T mc n nextlen x1 (wz BV) x9 x18 x19 (wz curlen) (wz cnt) (wz BV) w x27 sp gp tp) F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Ubsan.s_send_tree + 0x918)%Z) /\ BV <= 9) \/ (pcx = (symaddr (Symbols.Ubsan.s_send_tree + 0x5b8)%Z) /\ 10 <= BV)).

Ltac c138_finG MU WM GA GD Gpend DEC LO side EXT :=
  apply evt_done; unfold ust_c138_postG, ustRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV; DEC; do 7 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|];
  split; [close_EMG GA GD Gpend|]; split; [LO|]; side; (split; [reflexivity| EXT]).

Lemma st_c138G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc n nextlen curlen cnt V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (x1 x8 x9 x18 x19 x25 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc 18 -> l = arr_get bdl 18 ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 32768 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (ust_c138_postG L WS HS LB s T mc n nextlen curlen cnt (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) x1 sp gp tp F fc m)
      (MS (ustRG L T mc n nextlen x1 x8 x9 x18 x19 (wz curlen) (wz cnt) x25 x26 x27 sp gp tp) F (wz (symaddr (Symbols.Ubsan.s_send_tree + 0x4d0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB RV Rl RBV RPD ROOM. unfold ustRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDB m (munch_refl _ _) (wmono_refl _ _) MI 18 ltac:(lia)) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  clear EV El.
  ustep ST_TRAPG. zs2. ustep ST_TRAPG.
  zs. rewrite (zx16_small l) by lia. zs2. zs. rewrite (zx16_small V) by lia.
  do 4 zs2. shl_g0. zs2. zs2. shl_g1.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep ST_TRAPG. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs2. zs2. zstep.
    zstep. br_cases K2.
    + c138_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia) ltac:(exact LO) ltac:(right) ltac:(lia).
    + c138_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia) ltac:(exact LO) ltac:(left) ltac:(lia).
  - (* [comment removed for export] *)
    ustep ST_TRAPG. zs. zs. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x544)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x544)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x578)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x578)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x594)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x594)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs2. zs2. zstep. ustep ST_TRAPG. zs2. zstep. reg_as (l + BV + -16) (BV + l - 16).
    zstep. br_cases K2.
    + c138_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(lia).
    + c138_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(lia).
Qed.

(* [comment removed for export] *)
Lemma st_x138_keepG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc n nextlen curlen cnt : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (x1 x9 x18 x19 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  0 <= BV <= 9 -> 0 <= PD -> 0 <= nextlen < 65536 -> 0 <= cnt < 2^31 ->
  evt usegs (ust_tail_postG L WS HS LB s T mc n nextlen curlen (sbF_PB PB PD BB BV (cnt - 10) 7) (sbF_PD PD BV 7) (sbF_BB BB BV (cnt - 10) 7) (sbF_BV BV 7) sp gp tp F fc m)
      (MS (ustRG L T mc n nextlen x1 (wz BV) x9 x18 x19 (wz curlen) (wz cnt) (wz BV) w x27 sp gp tp) F (wz (symaddr (Symbols.Ubsan.s_send_tree + 0x918)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY RBV RPD Rnl Rcnt. unfold ustRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  ustep ST_TRAPG. zs2. zs2. zs2. zs2.
  sb_or w1 LO BB (exact HW). rewrite (nbv_eqm BB BV (cnt - 10) (65535 + cnt + -9) (cnt138_eqmG cnt)) in LO.
  zstep. zs2. zstep. zs2.
  zstep. br_cases K.
  - x_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 7) BV)) by lia) ltac:(exact LO).
  - zstep. x_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 7) BV)) by lia) ltac:(exact LO).
Qed.

(* [comment removed for export] *)
Lemma st_x138_flushG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc n nextlen curlen cnt : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (x1 x9 x18 x19 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  10 <= BV <= 16 -> 0 <= PD -> PD + 2 <= 4 * LB -> 0 <= nextlen < 65536 -> 10 <= cnt < 32768 ->
  evt usegs (ust_tail_postG L WS HS LB s T mc n nextlen curlen (sbF_PB PB PD BB BV (cnt - 10) 7) (sbF_PD PD BV 7) (sbF_BB BB BV (cnt - 10) 7) (sbF_BV BV 7) sp gp tp F fc m)
      (MS (ustRG L T mc n nextlen x1 (wz BV) x9 x18 x19 (wz curlen) (wz cnt) (wz BV) w x27 sp gp tp) F (wz (symaddr (Symbols.Ubsan.s_send_tree + 0x5b8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EMH HW MI LAY RBV RPD ROOM Rnl Rcnt. unfold ustRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  ustep ST_TRAPG. zs2. zs2. zs2. rewrite land16_c138G by lia.
  zs2. zs2. shl_g0. ustep ST_TRAPG.
  zs. zs. zs. zs.
  sb_or w1 LO BB (exact HW). rewrite (nbv_eqm BB BV (cnt - 10) (65535 + cnt + -9) (cnt138_eqmG cnt)) in LO.
  zs. zs. zstep. zs.
  uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x60c)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x60c)%Z).
  pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV (cnt - 10)) 255)) ltac:(apply lo8_wrap8_land; exact LO).
  zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
  uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x640)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x640)%Z).
  pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV (cnt - 10)) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV (cnt - 10))) 8)) ltac:(apply hi8_lo16; exact LO).
  uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x65c)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x65c)%Z).
  zs2. rewrite srlw_val16 by lia.
  pose proof (shiftr_wrap16_range (cnt - 10) (16 - BV) ltac:(lia)) as RSH.
  zs2. zstep. zstep. zstep. br_true. zstep. zs2. reg_as (BV + -9) (BV + 7 - 16).
  zstep. br_cases K.
  - x_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 7) BV)) by lia) ltac:(apply lo16_unsigned_wz).
  - x_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 7) BV)) by lia) ltac:(apply lo16_unsigned_wz).
Qed.

(* [comment removed for export] *)
Lemma st_repz138G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc n nextlen curlen cnt V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (x1 x8 x9 x18 x19 x25 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc 18 -> l = arr_get bdl 18 ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 32768 -> 0 <= BV <= 16 -> 0 <= PD -> 10 <= cnt < 32768 -> 0 <= nextlen < 65536 ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) [(V, l); (cnt - 10, 7)] ->
  evt usegs (ust_tail_postG L WS HS LB s T mc n nextlen curlen
               (sbF_PB (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) (cnt - 10) 7) (sbF_PD (sbF_PD PD BV l) (sbF_BV BV l) 7)
               (sbF_BB (sbF_BB BB BV V l) (sbF_BV BV l) (cnt - 10) 7) (sbF_BV (sbF_BV BV l) 7) sp gp tp F fc m)
      (MS (ustRG L T mc n nextlen x1 x8 x9 x18 x19 (wz curlen) (wz cnt) x25 x26 x27 sp gp tp) F (wz (symaddr (Symbols.Ubsan.s_send_tree + 0x4d0)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB RV RBV RPD Rcnt Rnl HSB.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (Rl & ROOM & HSB2). apply sbs_ok_cons_flatG in HSB2. destruct HSB2 as (_ & ROOM2 & _).
  pose proof (sbF_BV_rangeG BV l RBV Rl) as RBV1. pose proof (sbF_PD_rangeG PD BV l RPD) as RPD1.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  call (st_c138G L WS HS LB s bfc bdl T mc n nextlen curlen cnt V l PB PD BB BV wbb).
  1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ exact RDB. } 1:{ exact RV. } 1:{ exact Rl. }
  1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end.
  - eapply evt_mono; [eapply (st_x138_keepG L WS HS LB s T mc n nextlen curlen cnt); try eassumption; lia|].
    intros ms' (r1 & r8 & r9 & r18 & r19 & r24 & r26 & r27 & wb & pcx & m' & E & MU' & WM' & MI' & EM' & HB' & X').
    unfold ust_tail_postG. exists r1, r8, r9, r18, r19, r24, r26, r27, wb, pcx, m'.
    split; [exact E|]. split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HB'| exact X'].
  - eapply evt_mono; [eapply (st_x138_flushG L WS HS LB s T mc n nextlen curlen cnt); try eassumption; lia|].
    intros ms' (r1 & r8 & r9 & r18 & r19 & r24 & r26 & r27 & wb & pcx & m' & E & MU' & WM' & MI' & EM' & HB' & X').
    unfold ust_tail_postG. exists r1, r8, r9, r18, r19, r24, r26, r27, wb, pcx, m'.
    split; [exact E|]. split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HB'| exact X'].
Qed.
