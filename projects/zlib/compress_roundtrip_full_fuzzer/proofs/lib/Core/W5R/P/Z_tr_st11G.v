(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_st11G — generated G copy of rtws1                   at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                   md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_st11.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 4a549c41abf4195b8b21b09d6d613e8d *)
                                               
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st7G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st8G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st9G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st10G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma st_repz10G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc1 n nextlen curlen count V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s1 s4 s5 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc 17 -> l = arr_get bdl 17 ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 65536 -> 0 <= BV <= 16 -> 0 <= PD -> 0 <= count < 2^31 - 1 -> 0 <= nextlen < 65536 ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) [(V, l); (count + 1 - 3, 3)] ->
  evt psegs (st_tail_postG L WS HS LB s T mc1 n nextlen curlen
               (sbF_PB (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) (count + 1 - 3) 3) (sbF_PD (sbF_PD PD BV l) (sbF_BV BV l) 3)
               (sbF_BB (sbF_BB BB BV V l) (sbF_BV BV l) (count + 1 - 3) 3) (sbF_BV (sbF_BV BV l) 3) ra sp gp tp s8 s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) s1 (wz (65535 + count)) (wz BV) s4 s5 (zx16 wbb) s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x198)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB RV RBV RPD Rcnt Rnl HSB.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (Rl & ROOM & HSB2). apply sbs_ok_cons_flatG in HSB2. destruct HSB2 as (_ & ROOM2 & _).
  pose proof (sbF_BV_rangeG BV l RBV Rl) as RBV1. pose proof (sbF_PD_rangeG PD BV l RPD) as RPD1.
  assert (EQV : (65535 + count - 1) mod 2^16 = (count + 1 - 3) mod 2^16)
    by (replace (65535 + count - 1) with (count + 65535 - 1) by lia; replace (count + 1 - 3) with (count - (1 + 1)) by lia; apply cnt_eqmG).
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  call (st_c10G L WS HS LB s bfc bdl T mc1 n nextlen curlen count V l PB PD BB BV wbb).
  1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ exact RDB. } 1:{ exact RV. } 1:{ exact Rl. }
  1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. } 1:{ lia. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end.
  - eapply evt_mono; [eapply (st_x10_keepG L WS HS LB s T mc1 n nextlen curlen (count + 1 - 3) (65535 + count - 1)); try eassumption; lia|].
    intros ms' (r1 & r4 & r5 & r6 & r7 & wb & pcx & m' & E & MU' & WM' & MI' & EM' & HB' & X').
    unfold st_tail_postG. exists r1, r4, r5, r6, r7, wb, pcx, m'.
    split; [exact E|]. split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HB'| exact X'].
  - eapply evt_mono; [eapply (st_x10_flushG L WS HS LB s T mc1 n nextlen curlen (count + 1 - 3) (65535 + count - 1)); try eassumption; lia|].
    intros ms' (r1 & r4 & r5 & r6 & r7 & wb & pcx & m' & E & MU' & WM' & MI' & EM' & HB' & X').
    unfold st_tail_postG. exists r1, r4, r5, r6, r7, wb, pcx, m'.
    split; [exact E|]. split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HB'| exact X'].
Qed.

Lemma st_repz138G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc1 n nextlen curlen count V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (ra sp gp tp s1 s4 s5 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc 18 -> l = arr_get bdl 18 ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 ->
  0 <= V < 65536 -> 0 <= BV <= 16 -> 0 <= PD -> 0 <= count < 2^31 - 1 -> 0 <= nextlen < 65536 ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) [(V, l); (count + 1 - 11, 7)] ->
  evt psegs (st_tail_postG L WS HS LB s T mc1 n nextlen curlen
               (sbF_PB (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) (count + 1 - 11) 7) (sbF_PD (sbF_PD PD BV l) (sbF_BV BV l) 7)
               (sbF_BB (sbF_BB BB BV V l) (sbF_BV BV l) (count + 1 - 11) 7) (sbF_BV (sbF_BV BV l) 7) ra sp gp tp s8 s9 s10 s11 F fc m)
      (MS (stRG L T mc1 n nextlen ra sp gp tp (wz curlen) s1 (wz (65535 + count)) (wz BV) s4 s5 (zx16 wbb) s7 s8 s9 s10 s11) F (wz (symaddr (Symbols.Plain.s_send_tree + 0x2a0)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB RV RBV RPD Rcnt Rnl HSB.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (Rl & ROOM & HSB2). apply sbs_ok_cons_flatG in HSB2. destruct HSB2 as (_ & ROOM2 & _).
  pose proof (sbF_BV_rangeG BV l RBV Rl) as RBV1. pose proof (sbF_PD_rangeG PD BV l RPD) as RPD1.
  assert (EQV : (65535 + count - 9) mod 2^16 = (count + 1 - 11) mod 2^16)
    by (replace (65535 + count - 9) with (count + 65535 - 9) by lia; replace (count + 1 - 11) with (count - (9 + 1)) by lia; apply cnt_eqmG).
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  call (st_c138G L WS HS LB s bfc bdl T mc1 n nextlen curlen count V l PB PD BB BV wbb).
  1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ exact RDB. } 1:{ exact RV. } 1:{ exact Rl. }
  1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. } 1:{ lia. }
  match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end.
  - eapply evt_mono; [eapply (st_x138_keepG L WS HS LB s T mc1 n nextlen curlen (count + 1 - 11) (65535 + count - 9)); try eassumption; lia|].
    intros ms' (r1 & r4 & r5 & r6 & r7 & wb & pcx & m' & E & MU' & WM' & MI' & EM' & HB' & X').
    unfold st_tail_postG. exists r1, r4, r5, r6, r7, wb, pcx, m'.
    split; [exact E|]. split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HB'| exact X'].
  - eapply evt_mono; [eapply (st_x138_flushG L WS HS LB s T mc1 n nextlen curlen (count + 1 - 11) (65535 + count - 9)); try eassumption; lia|].
    intros ms' (r1 & r4 & r5 & r6 & r7 & wb & pcx & m' & E & MU' & WM' & MI' & EM' & HB' & X').
    unfold st_tail_postG. exists r1, r4, r5, r6, r7, wb, pcx, m'.
    split; [exact E|]. split; [eapply munch_trans; eassumption|]. split; [eapply wmono_trans; eassumption|]. split; [exact MI'|]. split; [exact EM'|]. split; [exact HB'| exact X'].
Qed.
