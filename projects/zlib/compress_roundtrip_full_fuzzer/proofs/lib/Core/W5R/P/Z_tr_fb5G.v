(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5R.P.Z_tr_fb5G — generated G copy of rtws1                  at every deflateInit2 geometry (mmap-port           ,                       ; geometry pin, the trees family).  NEW. *)
(* W5R at 1.4 (                       ,                         after unit-d's               ): copy of                  md5                                 ; module paths of W5P's Z_drep / Z_irep dependents moved to W5R; Z_ZCALLOC / Z_ZCFREE are the harness's 1.4 rt_zalloc         / rt_zfree        . *)
(* w5-carry r2 (unit-d): P/Z_tr_fb5.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt f04d77c8b8f4e13d72dee44f90587440 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_st4G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_tr_fb1G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TreesTab.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImage.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition blRG (L : dlay) (sp : word) (last bufp mb r BV : Z) (s : deflate_state) (w : word)
    (ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  tfRG L sp last (ds_d_max_code s) bufp ra gp tp t0 t1 t2 (wz (dl_As L + 2750)) w (wz (ds_l_max_code s)) (wz 14) (wz (Z_BL_ORDER + r)) (wz (Z_BL_ORDER + (mb + 1)))
      (wz 16) (wz BV) s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition tfb_blo_iter_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb r : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 w pcx m',
    ms' = MS (blRG L sp last bufp mb (r + 1) BV s w ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x824)%Z) /\ r + 1 <> mb + 1) \/ (pcx = (symaddr (Symbols.Plain.s__tr_flush_block + 0x898)%Z) /\ r + 1 = mb + 1)).

Ltac blo_finG MU WM GA GD Gpend LOW SIDE RW :=
  apply evt_done; unfold tfb_blo_iter_postG, blRG, tfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV, Z_BL_ORDER; RW; do 6 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [close_EMG GA GD Gpend|]; split; [LOW|];
  SIDE; split; [reflexivity| lia].

Lemma tfb_blo_iterG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last bufp mb r V : Z) (PB : arr) (PD BB BV : Z) (wcell w : word)
    (ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bdl (arr_get bl_order_a r) ->
  EMG LB m L s PB PD wcell (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 -> 0 <= r <= mb -> mb <= 18 ->
  0 <= V < 65536 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * LB) ->
  evt psegs (tfb_blo_iter_postG L WS HS LB s sp last bufp mb r (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3)
                ra gp tp s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m)
      (MS (blRG L sp last bufp mb r BV s w ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x824)%Z)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros EV EMH HW MI LAY RDB Rr Rmb RV RBV RPD ROOM. unfold blRG, tfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl psegs m) as WM.
  pose proof (bl_order_bound r) as Ro.
  lay_openR LAY. open_EMG EMH.
  destruct (RDB m (munch_refl _ _) (wmono_refl _ _) MI (arr_get bl_order_a r) ltac:(lia)) as [_ RDl]. rewrite <- EV in RDl.
  pose proof (u8ro_read psegs m Z_BL_ORDER (av8 bl_order_a 19) r _ (wa (Z_BL_ORDER + r)) (rod_bl_order m MI)
                (av8_nth bl_order_a 19 r ltac:(lia)) ltac:(lia) eq_refl) as RDo.
  unfold Z_BL_ORDER in *.
  replace (dl_As L + 2748 + 4 * arr_get bl_order_a r + 2) with (dl_As L + 2750 + arr_get bl_order_a r * 4) in RDl by lia.
  zsb. rewrite (bv8_small (arr_get bl_order_a r)) by lia.
  zs2. shl_norm. zs2. zs2. rewrite (zx16_small V) by lia. clear EV.
  zs2. zs2. sb_or w1 LO BB (exact HW).
  zs2. zstep. br_cases K.
  -
    zs2. zs2. zs2. replace ((symaddr Symbols.Plain.s_bl_order) + r + 1) with ((symaddr Symbols.Plain.s_bl_order) + (r + 1)) by lia.
    zstep. br_cases K2.
    + blo_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
    + blo_finG MU WM GA GD Gpend ltac:(exact LO) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_ge _ _)) by lia).
  -
    sbf_b0G L LB Gpend PB PD (nbv BB BV V) LO.
    sbf_b1G L LB Gpend GD PB PD (nbv BB BV V) LO.
    zs2. zs2. zs2. rewrite srlw_val16 by lia.
    zs2. zs2. zs2. zs2. reg_as (BV + -13) (BV + 3 - 16). replace ((symaddr Symbols.Plain.s_bl_order) + r + 1) with ((symaddr Symbols.Plain.s_bl_order) + (r + 1)) by lia.
    zstep. br_cases K2.
    + blo_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(left) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
    + blo_finG MU WM GA GD Gpend ltac:(apply lo16_unsigned_wz) ltac:(right) ltac:(rewrite !(proj2 (Z.ltb_lt _ _)) by lia).
Qed.

Lemma bl_calls_SG : forall s r k, bl_calls s r (S k) = (arr_get (ds_bl_tree_dl s) (arr_get bl_order_a r), 3) :: bl_calls s (r + 1) k.
Proof. reflexivity. Qed.

Definition tfb_blo_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (R : deflate_state)
    (ra gp tp s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 w PB' PD' BB' BV' m',
    ms' = MS (blRG L sp last bufp mb (mb + 1) BV' s w ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x898)%Z)) fc None m' (seg_rom psegs)
    /\ munch (WemG L LB) m0 m' /\ wmono psegs m0 m' /\ mem_inv psegs m'
    /\ EMG LB m' L s PB' PD' w (wz BV') /\ bv_unsigned w mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV' /\ 0 <= BV' <= 16 /\ 0 <= PD'.

Lemma tfb_blo_loopG : forall (k : nat) (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last bufp mb r : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wcell w : word)
    (ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EMG LB m L s PB PD wcell (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv psegs m -> dlayR L WS HS LB ->
  munch (WemG L LB) m0 m -> wmono psegs m0 m ->
  ct_readable (WemG L LB) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r -> Z.of_nat (S k) = mb + 1 - r -> mb <= 18 ->
  (forall i, 0 <= i < 39 -> 0 <= arr_get bdl i < 65536) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  R = sbs_run (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  evt psegs (tfb_blo_postG L WS HS LB s sp last bufp mb R ra gp tp s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m0)
      (MS (blRG L sp last bufp mb r BV s w ra gp tp t0 t1 t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Plain.s__tr_flush_block + 0x824)%Z)) fc None m (seg_rom psegs)).
Proof.
  induction k as [|k IH]; intros until m; intros Ebdl EMH HW MI LAY MU WM RDB Rr Ek Rmb RBd RBV RPD HSB ER.
  all: pose proof (bl_order_bound r) as Ro.
  all: rewrite bl_calls_SG in HSB, ER; rewrite <- Ebdl in HSB, ER.
  all: apply sbs_ok_cons_flatG in HSB; destruct HSB as (_ & ROOM & HSB2); rewrite sbs_run_cons_flatG in ER.
  - call (tfb_blo_iterG L WS HS LB s bfc bdl sp last bufp mb r (arr_get bdl (arr_get bl_order_a r)) PB PD BB BV wcell w).
    1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HW. } 1:{ exact MI. } 1:{ exact LAY. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| apply sub_fp_reflG]. }
    1:{ lia. } 1:{ exact Rmb. } 1:{ apply RBd. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ intros; apply ROOM; lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    cbn [bl_calls sbs_run] in ER. replace (r + 1) with (mb + 1) by lia.
    apply evt_done. unfold tfb_blo_postG. do 9 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact ER|]. split; [apply sbF_BV_rangeG; [exact RBV| lia]| pose proof (sbF_PD_rangeG PD BV 3 RPD); lia].
  - call (tfb_blo_iterG L WS HS LB s bfc bdl sp last bufp mb r (arr_get bdl (arr_get bl_order_a r)) PB PD BB BV wcell w).
    1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HW. } 1:{ exact MI. } 1:{ exact LAY. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| apply sub_fp_reflG]. }
    1:{ lia. } 1:{ exact Rmb. } 1:{ apply RBd. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ intros; apply ROOM; lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    match goal with H : EMG LB ?mm _ _ _ _ ?wc _, HB : bv_unsigned ?wc mod _ = _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH L WS HS LB s bfc bdl sp last bufp mb (r + 1) R m0); [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| lia| lia| exact Rmb| exact RBd
        | apply sbF_BV_rangeG; [exact RBV| lia]| pose proof (sbF_PD_rangeG PD BV 3 RPD); lia| exact HSB2| exact ER] end.
Qed.
