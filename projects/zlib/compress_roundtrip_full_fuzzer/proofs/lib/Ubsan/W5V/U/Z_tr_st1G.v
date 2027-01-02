(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_st1G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_st1G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_st1G.v, source md5                                  *)
(* reloc-w5rtu 4c642e00aed3e2fff3837125e4280688 *)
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

Definition ST_TRAPG : Z := (symaddr (Symbols.Ubsan.s_send_tree + 0x980)%Z).
Definition ST_BODYG : Z := (symaddr (Symbols.Ubsan.s_send_tree + 0xc0)%Z).
Definition ST_LATCHG : Z := (symaddr (Symbols.Ubsan.s_send_tree + 0xb4)%Z).
Definition ST_EXITG : Z := (symaddr (Symbols.Ubsan.s_send_tree + 0x944)%Z).
Definition ST_REPG : Z := (symaddr (Symbols.Ubsan.s_send_tree + 0x11c)%Z).
Definition ST_TAILG : Z := (symaddr (Symbols.Ubsan.s_send_tree + 0x224)%Z).
Definition ST_T138G : Z := (symaddr (Symbols.Ubsan.s_send_tree + 0x8e8)%Z).

Definition ustRG (L : dlay) (T mc n nextlen : Z) (x1 x8 x9 x18 x19 x23 x24 x25 x26 x27 : word) (sp gp tp : word) :=
  mkR x1 sp gp tp (wz 0) (wz (dl_As L + 2748)) (wz 38) x8 x9 (wz (dl_As L)) (wz T) (wz mc) (wz (dl_As L + 2047)) (wz n) (wz nextlen) (wz (dl_As L + 5936)) (wz 65535)
      x18 x19 (wz 10) (wz (-65)) (wz 15) x23 x24 x25 x26 x27 (wz 16) (wz 31) (wz 4) (wz 9).

(* [comment removed for export] *)
Definition ust_tail_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc n nextlen curlen : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x1 x8 x9 x18 x19 x24 x26 x27 wbb pcx m',
    ms' = MS (ustRG L T mc n nextlen x1 x8 x9 x18 x19 (wz curlen) x24 (wz 0) x26 x27 sp gp tp) F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ ((pcx = ST_TAILG /\ nextlen <> 0) \/ (pcx = ST_T138G /\ nextlen = 0)).

(* [comment removed for export] *)
(* [comment removed for export] *)
Definition ust_rep_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc n nextlen curlen k : Z) (PB : arr) (PD BB BV : Z)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists x8 x9 x18 x19 x26 x27 wbb pcx m',
    ms' = MS (ustRG L T mc n nextlen (wz BV) x8 x9 x18 x19 (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz (k - 1)) x26 x27 sp gp tp) F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD wbb (wz BV) /\ bv_unsigned wbb mod 2^16 = BB mod 2^16
    /\ ((pcx = ST_REPG /\ k - 1 <> 0) \/ (pcx = (symaddr (Symbols.Ubsan.s_send_tree + 0x21c)%Z) /\ k - 1 = 0)).

Lemma st_rep_iterG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc n nextlen curlen k V l : Z) (PB : arr) (PD BB BV : Z) (wbb : word)
    (x8 x9 x18 x19 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc curlen -> l = arr_get bdl curlen ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 -> 0 <= curlen < 39 ->
  0 <= V < 32768 -> 0 <= l <= 16 -> 0 <= BV <= 16 -> 0 <= PD -> (16 - l < BV -> PD + 2 <= 4 * LB) -> 1 <= k < 2^31 ->
  evt usegs (ust_rep_postG L WS HS LB s T mc n nextlen curlen k (sbF_PB PB PD BB BV V l) (sbF_PD PD BV l) (sbF_BB BB BV V l) (sbF_BV BV l) sp gp tp F fc m)
      (MS (ustRG L T mc n nextlen (wz BV) x8 x9 x18 x19 (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz k) x26 x27 sp gp tp) F (wz ST_REPG) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EV El EMH HBB MI LAY RDB Rcl RV Rl RBV RPD ROOM Rk. unfold ustRG, ST_REPG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  lay_openR LAY. open_EMG EMH.
  destruct (RDB m (munch_refl _ _) (wmono_refl _ _) MI curlen Rcl) as [RDc RDl]. rewrite <- EV in RDc. rewrite <- El in RDl.
  replace (dl_As L + 2748 + 4 * curlen) with (dl_As L + 2748 + curlen * 4) in RDc, RDl by lia.
  clear EV El.
  zs. rewrite (zx16_small V) by lia. zs. rewrite (zx16_small l) by lia.
  do 5 zs2. shl_g0. zs2. zs2. shl_g1.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep ST_TRAPG. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zstep. zs2.
    zs2. reg_as (k + -1) (k - 1). zstep. ustep ST_TRAPG. zs2.
    zstep. br_cases_s K2.
    + apply evt_done. unfold ust_rep_postG, ustRG, ST_REPG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [exact LO|]. left. split; [reflexivity| lia].
    + apply evt_done. unfold ust_rep_postG, ustRG, ST_REPG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_ge (16 - l) BV)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [exact LO|]. right. split; [reflexivity| lia].
  - (* [comment removed for export] *)
    ustep ST_TRAPG. zs. zs. zs. zs. zs.
    sb_or w LO BB ltac:(rewrite lo16_sx16; exact HBB).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x184)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x184)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x1b8)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x1b8)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s_send_tree + 0x1d4)%Z) ST_TRAPG. at_pc (symaddr (Symbols.Ubsan.s_send_tree + 0x1d4)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zs2. zs2. zstep.
    zstep. br_true.
    reg_as (l + BV + -16) (BV + l - 16).
    zs2. reg_as (k + -1) (k - 1). zstep. ustep ST_TRAPG. zs2.
    zstep. br_cases_s K2.
    + apply evt_done. unfold ust_rep_postG, ustRG, ST_REPG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|]. left. split; [reflexivity| lia].
    + apply evt_done. unfold ust_rep_postG, ustRG, ST_REPG, sbF_PB, sbF_PD, sbF_BB, sbF_BV. rewrite !(proj2 (Z.ltb_lt (16 - l) BV)) by lia. do 9 eexists.
      split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|].
      split; [close_EMG GA GD Gpend|]. split; [apply lo16_unsigned_wz|]. right. split; [reflexivity| lia].
Qed.

(* [comment removed for export] *)
Definition ust_rep_loop_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (T mc n nextlen curlen : Z) (R : deflate_state)
    (sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists x8 x9 x18 x19 x26 x27 wbb PB' PD' BB' BV' m',
    ms' = MS (ustRG L T mc n nextlen (wz BV') x8 x9 x18 x19 (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz 0) x26 x27 sp gp tp) F (wz (symaddr (Symbols.Ubsan.s_send_tree + 0x21c)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB' PD' wbb (wz BV') /\ bv_unsigned wbb mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV' /\ 0 <= BV' <= 16 /\ 0 <= PD'.

Lemma st_repG : forall (k : nat) (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (T mc n nextlen curlen V l : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb : word)
    (x8 x9 x18 x19 x26 x27 sp gp tp : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bfc curlen -> l = arr_get bdl curlen ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  munch (WemG L LB) m0 m -> wmono usegs m0 m ->
  ct_readable (WemG L LB) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= curlen < 39 ->
  0 <= V < 32768 -> 0 <= BV <= 16 -> 0 <= PD -> Z.of_nat (S k) < 2^31 ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (repeat (V, l) (S k)) ->
  R = sbs_run (upd4 s PB PD BB BV) (repeat (V, l) (S k)) ->
  evt usegs (ust_rep_loop_postG L WS HS LB s T mc n nextlen curlen R sp gp tp F fc m0)
      (MS (ustRG L T mc n nextlen (wz BV) x8 x9 x18 x19 (wz curlen) (wz (dl_As L + 2748 + curlen * 4)) (wz (Z.of_nat (S k))) x26 x27 sp gp tp) F (wz ST_REPG) fc None m (seg_rom usegs)).
Proof.
  induction k as [|k IH]; intros until m; intros EV El EMH HBB MI LAY MU WM RDB Rcl RV RBV RPD Rk HSB ER.
  all: cbn [repeat] in HSB, ER; apply sbs_ok_cons_flatG in HSB; destruct HSB as (Rl & ROOM & HSB2); rewrite sbs_run_cons_flatG in ER.
  - call (st_rep_iterG L WS HS LB s bfc bdl T mc n nextlen curlen (Z.of_nat 1) V l PB PD BB BV wbb).
    1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact LAY. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| apply sub_fp_reflG]. }
    1:{ exact Rcl. } 1:{ exact RV. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. } 1:{ lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    cbn [repeat sbs_run] in ER. change (Z.of_nat 1 - 1) with 0.
    apply evt_done. unfold ust_rep_loop_postG. do 12 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact ER|]. split; [apply sbF_BV_rangeG; assumption| pose proof (sbF_PD_rangeG PD BV l RPD); lia].
  - call (st_rep_iterG L WS HS LB s bfc bdl T mc n nextlen curlen (Z.of_nat (S (S k))) V l PB PD BB BV wbb).
    1:{ exact EV. } 1:{ exact El. } 1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact LAY. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| apply sub_fp_reflG]. }
    1:{ exact Rcl. } 1:{ exact RV. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ exact ROOM. } 1:{ lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    replace (Z.of_nat (S (S k)) - 1) with (Z.of_nat (S k)) by lia.
    eapply (IH L WS HS LB s bfc bdl T mc n nextlen curlen V l R m0); try eassumption; try lia.
    + apply sbF_BV_rangeG; assumption.
    + pose proof (sbF_PD_rangeG PD BV l RPD). lia.
Qed.
