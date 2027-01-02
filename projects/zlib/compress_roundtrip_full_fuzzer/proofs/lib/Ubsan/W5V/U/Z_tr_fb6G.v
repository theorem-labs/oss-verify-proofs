(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_tr_fb6G — U G copy of                  at every deflateInit2 geometry (                  ,                   = mmap-port's           ,                       ; geometry pin, the trees family).  NEW. *)

(*                    GRAFT of        's zlib 1.4 UBSan tactic text zl14lu/v3 U/Z_tr_fb6G.v (example_large's image)
   onto this text's prologue and round-trip addresses (                  ) *)
(* W5V (                  , the UBSan bridge): copy of                   md5                                 ; module paths of W5U's Z_drep / Z_irep dependents moved to W5V; in W5V, Z_ZCALLOC / Z_ZCFREE are the stream's allocator words, the harness's rt_zalloc         / rt_zfree         (             , after unit-d's                     ). *)
(* kreplay_r: registers renamed (v14-ubsan-dry) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5u-carry (       ): U/Z_tr_fb6G.v, source md5                                  *)
(* reloc-w5rtu c973dd77b9750cef653b179c6a866614 *)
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_fb5G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Ubsan.W5V.U.Z_tr_st7G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.SendModel ubsan_halts.Z.BitsModel
  ubsan_halts.Z.BitsModel2 ubsan_halts.Z.FillWinModel ubsan_halts.Z.TrSmallModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.TreesTab ubsan_halts.Z.RefFlushBlk12.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Lib.WalkFast.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Lemma sx16_smallG : forall v, 0 <= v < 32768 -> sx16 (wz v) = wz v.
Proof.
  intros v Hv. unfold sx16. f_equal. rewrite Z_to_bv_small by (unfold bv_modulus; cbn; lia).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn -[Z.add Z.sub Z.modulo]. rewrite Z.mod_small by lia. lia.
Qed.

Definition ublRG (L : dlay) (sp : word) (last bufp mb k r BV : Z) (s : deflate_state) (w : word)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) :=
  utfRG L sp last (ds_d_max_code s) bufp ra gp tp w (wz BV) t2 (wz k) (wz (ds_l_max_code s + 1)) (wz (dl_As L + 2748)) (wz 14) (wz 31)
       (wz (18446744073709551615 - (dl_As L + 2748))) (wz (Z_BL_ORDER + r)) (wz 16) (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6.

Definition tfb_blo_iter_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb k r : Z) (PB : arr) (PD BB BV : Z)
    (ra gp tp s7 s8 s9 s10 s11 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t2 t3 t4 t5 w pcx m',
    ms' = MS (ublRG L sp last bufp mb (k - 1) (r + 1) BV s w ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz pcx) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m m' /\ wmono usegs m m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB PD w (wz BV) /\ bv_unsigned w mod 2^16 = BB mod 2^16
    /\ ((pcx = (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x8e8)%Z) /\ k - 1 <> 0) \/ (pcx = (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x9d0)%Z) /\ k - 1 = 0)).

Ltac blo_finG MU WM GA GD Gpend DEC LOW SIDE :=
  apply evt_done; unfold tfb_blo_iter_postG, ublRG, utfRG, sbF_PB, sbF_PD, sbF_BB, sbF_BV, Z_BL_ORDER; DEC; do 7 eexists;
  split; [reflexivity|]; split; [exact MU|]; split; [exact WM|]; split; [eassumption|]; split; [close_EMG GA GD Gpend|]; split; [LOW|];
  SIDE; split; [reflexivity| lia].

Lemma tfb_blo_iterG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last bufp mb k r V : Z) (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  V = arr_get bdl (arr_get bl_order_a r) ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 -> 0 <= r <= mb -> mb <= 18 -> 1 <= k < 2^31 ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 ->
  0 <= V < 16 -> 0 <= BV <= 16 -> 0 <= PD -> (13 < BV -> PD + 2 <= 4 * LB) ->
  evt usegs (tfb_blo_iter_postG L WS HS LB s sp last bufp mb k r (sbF_PB PB PD BB BV V 3) (sbF_PD PD BV 3) (sbF_BB BB BV V 3) (sbF_BV BV 3)
                ra gp tp s7 s8 s9 s10 s11 t6 F fc m)
      (MS (ublRG L sp last bufp mb k r BV s w ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x8e8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros EV EMH HW MI LAY RDB Rr Rmb Rk Rlm Rdm RV RBV RPD ROOM. unfold ublRG, utfRG.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (bl_order_bound r) as Ro.
  lay_openR LAY. open_EMG EMH.
  destruct (RDB m (munch_refl _ _) (wmono_refl _ _) MI (arr_get bl_order_a r) ltac:(lia)) as [_ RDl]. rewrite <- EV in RDl.
  pose proof (u8ro_read usegs m Z_BL_ORDER (av8 bl_order_a 19) r _ (wa (Z_BL_ORDER + r)) (rod_bl_order m MI)
                (av8_nth bl_order_a 19 r ltac:(lia)) ltac:(lia) eq_refl) as RDo.
  unfold Z_BL_ORDER in *.
  zsb. rewrite (bv8_small (arr_get bl_order_a r)) by lia.
  zs2. shl_norm.
  replace (dl_As L + 2748 + 4 * arr_get bl_order_a r + 2) with (dl_As L + 2748 + arr_get bl_order_a r * 4 + 2) in RDl by lia.
  zstep. br_cases K.
  - (* [comment removed for export] *)
    ustep TF_TRAPG. ustep TF_TRAPG. zs2. zs. rewrite (sx16_smallG V) by lia.
    zs. zs. sb_or w1 LO BB (exact HW).
    zstep. zs2. zstep. zstep. zs2. zs2. replace ((symaddr Symbols.Ubsan.s_bl_order) + r + 1) with ((symaddr Symbols.Ubsan.s_bl_order) + (r + 1)) by lia. reg_as (k + -1) (k - 1).
    zstep. br_cases_s K2.
    + blo_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia) ltac:(exact LO) ltac:(right).
    + blo_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_ge (16 - 3) BV)) by lia) ltac:(exact LO) ltac:(left).
  - (* [comment removed for export] *)
    ustep TF_TRAPG. ustep TF_TRAPG. zs2. zs. rewrite (zx16_small V) by lia. zs2. zs2. shl_g0. ustep TF_TRAPG.
    zs. zs. zs. zs. sb_or w1 LO BB (exact HW).
    zs. zs. zstep. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x948)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x948)%Z).
    pb_store Gpend PB (4 * LB) (dl_Ab L) PD (wrap8 (Z.land (nbv BB BV V) 255)) ltac:(apply lo8_wrap8_land; exact LO).
    zs. zs. rd_c2 GD 55%nat 1. zsb. zs. zs. zs.
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x97c)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x97c)%Z).
    pb_store Gpend (arr_set PB PD (wrap8 (Z.land (nbv BB BV V) 255))) (4 * LB) (dl_Ab L) (PD + 1) (wrap8 (Z.shiftr (wrap16 (nbv BB BV V)) 8)) ltac:(apply hi8_lo16; exact LO).
    uwalk (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x998)%Z) TF_TRAPG. at_pc (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x998)%Z).
    zs2. rewrite srlw_val16 by lia.
    pose proof (shiftr_wrap16_range V (16 - BV) ltac:(lia)) as RSH.
    zs2. zstep. zstep. br_true. zstep. zs2. zs2. replace ((symaddr Symbols.Ubsan.s_bl_order) + r + 1) with ((symaddr Symbols.Ubsan.s_bl_order) + (r + 1)) by lia. reg_as (k + -1) (k - 1). reg_as (BV + -13) (BV + 3 - 16).
   
    zstep. br_cases_s K2.
    + blo_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(right).
    + blo_finG MU WM GA GD Gpend ltac:(rewrite !(proj2 (Z.ltb_lt (16 - 3) BV)) by lia) ltac:(apply lo16_unsigned_wz) ltac:(left).
Qed.

Lemma bl_calls_SG : forall s r k, bl_calls s r (S k) = (arr_get (ds_bl_tree_dl s) (arr_get bl_order_a r), 3) :: bl_calls s (r + 1) k.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Definition tfb_blo_postG (L : dlay) (WS HS LB : Z) (s : deflate_state) (sp : word) (last bufp mb : Z) (R : deflate_state)
    (ra gp tp s7 s8 s9 s10 s11 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m0 : mem) : machine_state -> Prop :=
  fun ms' => exists t2 t3 t4 t5 w PB' PD' BB' BV' m',
    ms' = MS (ublRG L sp last bufp mb 0 (mb + 1) BV' s w ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x9d0)%Z)) fc None m' (seg_rom usegs)
    /\ munch (WemG L LB) m0 m' /\ wmono usegs m0 m' /\ mem_inv usegs m'
    /\ EMG LB m' L s PB' PD' w (wz BV') /\ bv_unsigned w mod 2^16 = BB' mod 2^16
    /\ R = upd4 s PB' PD' BB' BV' /\ 0 <= BV' <= 16 /\ 0 <= PD'.

Lemma tfb_blo_loopG : forall (k : nat) (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last bufp mb r : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  munch (WemG L LB) m0 m -> wmono usegs m0 m ->
  ct_readable (WemG L LB) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= r -> Z.of_nat (S k) = mb + 1 - r -> mb <= 18 ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get bdl i < 16) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  R = sbs_run (upd4 s PB PD BB BV) (bl_calls s r (S k)) ->
  evt usegs (tfb_blo_postG L WS HS LB s sp last bufp mb R ra gp tp s7 s8 s9 s10 s11 t6 F fc m0)
      (MS (ublRG L sp last bufp mb (Z.of_nat (S k)) r BV s w ra gp tp t2 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x8e8)%Z)) fc None m (seg_rom usegs)).
Proof.
  induction k as [|k IH]; intros until m; intros Ebdl EMH HW MI LAY MU WM RDB Rr Ek Rmb Rlm Rdm RBd RBV RPD HSB ER.
  all: pose proof (bl_order_bound r) as Ro.
  all: rewrite bl_calls_SG in HSB, ER; rewrite <- Ebdl in HSB, ER.
  all: apply sbs_ok_cons_flatG in HSB; destruct HSB as (_ & ROOM & HSB2); rewrite sbs_run_cons_flatG in ER.
  - call (tfb_blo_iterG L WS HS LB s bfc bdl sp last bufp mb (Z.of_nat 1) r (arr_get bdl (arr_get bl_order_a r)) PB PD BB BV wbb w).
    1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HW. } 1:{ exact MI. } 1:{ exact LAY. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| apply sub_fp_reflG]. }
    1:{ lia. } 1:{ exact Rmb. } 1:{ lia. } 1:{ exact Rlm. } 1:{ exact Rdm. } 1:{ apply RBd. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ intros; apply ROOM; lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [exfalso; lia|].
    cbn [bl_calls sbs_run] in ER. replace (r + 1) with (mb + 1) by lia. change (Z.of_nat 1 - 1) with 0.
    apply evt_done. unfold tfb_blo_postG. do 10 eexists.
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
    split; [exact ER|]. split; [apply sbF_BV_rangeG; [exact RBV| lia]| pose proof (sbF_PD_rangeG PD BV 3 RPD); lia].
  - call (tfb_blo_iterG L WS HS LB s bfc bdl sp last bufp mb (Z.of_nat (S (S k))) r (arr_get bdl (arr_get bl_order_a r)) PB PD BB BV wbb w).
    1:{ reflexivity. } 1:{ exact EMH. } 1:{ exact HW. } 1:{ exact MI. } 1:{ exact LAY. }
    1:{ eapply ct_readable_rebase; [exact RDB| exact MU| exact WM| apply sub_fp_reflG]. }
    1:{ lia. } 1:{ exact Rmb. } 1:{ lia. } 1:{ exact Rlm. } 1:{ exact Rdm. } 1:{ apply RBd. lia. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ intros; apply ROOM; lia. }
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X]|[-> X]] end; [|exfalso; lia].
    replace (Z.of_nat (S (S k)) - 1) with (Z.of_nat (S k)) by lia.
    match goal with H : EMG LB ?mm _ _ _ _ ?wc _, HB : bv_unsigned ?wc mod _ = _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      eapply (IH L WS HS LB s bfc bdl sp last bufp mb (r + 1) R m0); [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| lia| lia| exact Rmb| exact Rlm| exact Rdm| exact RBd
        | apply sbF_BV_rangeG; [exact RBV| lia]| pose proof (sbF_PD_rangeG PD BV 3 RPD); lia| exact HSB2| exact ER] end.
Qed.

(* [comment removed for export] *)
Lemma tfb_dyn_hdr2G : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last bufp mb : Z) (R : deflate_state) (m0 : mem)
    (PB : arr) (PD BB BV : Z) (wbb w : word)
    (ra gp tp t2 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned w mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  munch (WemG L LB) m0 m -> wmono usegs m0 m ->
  ct_readable (WemG L LB) m0 (dl_As L + 2748) bfc bdl 39 -> 0 <= mb <= 18 ->
  0 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get bdl i < 16) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (bl_calls s 0 (Z.to_nat (mb + 1))) ->
  R = sbs_run (upd4 s PB PD BB BV) (bl_calls s 0 (Z.to_nat (mb + 1))) ->
  evt usegs (tfb_blo_postG L WS HS LB s sp last bufp mb R ra gp tp s7 s8 s9 s10 s11 t6 F fc m0)
      (MS (utfRG L sp last (ds_d_max_code s) bufp ra gp tp w (wz BV) t2 (wz (mb + 1)) (wz (ds_l_max_code s + 1)) a2 a3 a4 a5 a6 a7 (wz 0) s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x8b8)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Ebdl EMH HW MI LAY MU WM RDB Rmb Rlm Rdm RBd RBV RPD HSB ER. unfold utfRG.
  pose proof LAY as LAY'. lay_openR LAY'.
  zs2. reg_as (dl_As L + 2047 + 701) (dl_As L + 2748). do 3 zs2. zs2. rewrite zb_lxor_ones by lia. do 3 zs2.
  destruct (Z.to_nat (mb + 1)) as [|k] eqn:En; [lia|].
  replace (wz (symaddr Symbols.Ubsan.s_bl_order)) with (wz (Z_BL_ORDER + 0)) by reflexivity. reg_as (mb + 1) (Z.of_nat (S k)).
  eapply (tfb_blo_loopG k L WS HS LB s bfc bdl sp last bufp mb 0 R m0 PB PD BB BV wbb w);
    [exact Ebdl| exact EMH| exact HW| eassumption| exact LAY| exact MU| exact WM| exact RDB| lia| lia| lia| exact Rlm| exact Rdm| exact RBd| exact RBV| exact RPD| exact HSB| exact ER].
Qed.

(* [comment removed for export] *)
Lemma tfb_dyn_hdrG : forall (L : dlay) (WS HS LB : Z) (s : deflate_state) (bfc bdl : arr) (sp : word) (last len bufp mb : Z) (R : deflate_state)
    (PB : arr) (PD BB BV : Z) (wbb : word) (hB1 hB2 hB3 : list byte)
    (ra gp tp t0 t1 t2 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
  bdl = ds_bl_tree_dl s ->
  EMG LB m L s PB PD wbb (wz BV) -> bv_unsigned wbb mod 2^16 = BB mod 2^16 -> mem_inv usegs m -> dlayR L WS HS LB ->
  rw_cells usegs m (dl_As L + 2904) (dsB_cells L s hB1 hB2 hB3) ->
  ct_readable (WemG L LB) m (dl_As L + 2748) bfc bdl 39 ->
  0 <= last <= 1 -> 256 <= ds_l_max_code s < 573 -> 0 <= ds_d_max_code s < 61 -> 3 <= mb <= 18 ->
  (forall i, 0 <= i < 19 -> 0 <= arr_get bdl i < 16) ->
  0 <= BV <= 16 -> 0 <= PD ->
  sbs_ok (4 * LB) (upd4 s PB PD BB BV) (hd_calls last s mb) ->
  R = sbs_run (upd4 s PB PD BB BV) (hd_calls last s mb) ->
  evt usegs (tfb_blo_postG L WS HS LB s sp last bufp mb R ra gp tp s7 s8 s9 s10 s11 t6 F fc m)
      (MS (utfRG L sp last len bufp ra gp tp t0 t1 t2 (wz mb) (wz BV) a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) F (wz (symaddr (Symbols.Ubsan.s__tr_flush_block + 0x464)%Z)) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros Ebdl EMH HBB MI LAY GB RDB Rl Rlm Rdm Rmb RBd RBV RPD HSB ER.
  pose proof (munch_refl (WemG L LB) m) as MU. pose proof (wmono_refl usegs m) as WM.
  pose proof (lgo_sb _ _ _ _ (proj1 LAY)) as SEPsb. unfold apart in SEPsb. pose proof (dlay_rangesG _ _ _ _ (proj1 LAY)) as (Rs & _ & _ & _ & Rb & _).
  unfold dsB_cells in GB. unfold hd_calls in HSB, ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM1 & HSB). rewrite sbs_run_cons_flatG in ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM2 & HSB). rewrite sbs_run_cons_flatG in ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM3 & HSB). rewrite sbs_run_cons_flatG in ER.
  apply sbs_ok_cons_flatG in HSB. destruct HSB as (_ & ROOM4 & HSB). rewrite sbs_run_cons_flatG in ER.
  pose proof (sbF_BV_rangeG BV 3 RBV ltac:(lia)) as RBV1. pose proof (sbF_BV_rangeG _ 5 RBV1 ltac:(lia)) as RBV2.
  pose proof (sbF_BV_rangeG _ 5 RBV2 ltac:(lia)) as RBV3. pose proof (sbF_BV_rangeG _ 4 RBV3 ltac:(lia)) as RBV4.
  assert (RPD1 : 0 <= sbF_PD PD BV 3) by (apply sbF_PD_nonnegG; exact RPD).
  assert (RPD2 : 0 <= sbF_PD (sbF_PD PD BV 3) (sbF_BV BV 3) 5) by (apply sbF_PD_nonnegG; exact RPD1).
  assert (RPD3 : 0 <= sbF_PD (sbF_PD (sbF_PD PD BV 3) (sbF_BV BV 3) 5) (sbF_BV (sbF_BV BV 3) 5) 5) by (apply sbF_PD_nonnegG; exact RPD2).
  assert (RPD4 : 0 <= sbF_PD (sbF_PD (sbF_PD (sbF_PD PD BV 3) (sbF_BV BV 3) 5) (sbF_BV (sbF_BV BV 3) 5) 5) (sbF_BV (sbF_BV (sbF_BV BV 3) 5) 5) 4) by (apply sbF_PD_nonnegG; exact RPD3).
  call (tfb_d1G L WS HS LB s sp last len bufp mb PB PD BB BV wbb).
  1:{ exact EMH. } 1:{ exact HBB. } 1:{ exact MI. } 1:{ exact LAY. } 1:{ exact Rl. } 1:{ exact RBV. } 1:{ exact RPD. } 1:{ intros; apply ROOM1; lia. } 1:{ lia. }
  match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
    call (tfb_d2G L WS HS LB s sp last len bufp mb pb pd bb bv0 (sbF_BV BV 3) wc hB1 hB2 hB3);
    [exact H| exact HB| eassumption| exact LAY| exact GB| exact Rlm| exact Rdm| exact RBV1| lia| intros; apply ROOM2; lia|] end.
  match goal with H : _ \/ _ |- _ => destruct H as [[-> X2]|[-> X2]] end.
  - (* [comment removed for export] *)
    match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      call (tfb_d3kG L WS HS LB s sp last bufp mb pb pd bb bv wc wc);
      [exact H| exact HB| eassumption| exact LAY| lia| lia| lia| lia| lia|] end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X3]|[-> X3]] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4kG L WS HS LB s sp last bufp mb pb pd bb bv wc wc);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| lia| lia| lia|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 wc wc);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| lia| lia| lia| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4fG L WS HS LB s sp last bufp mb pb pd bb bv wc wc);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| lia| lia| apply ROOM4; lia| lia|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 wc wc);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| lia| lia| lia| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
  - (* [comment removed for export] *)
    match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
      call (tfb_d3fG L WS HS LB s sp last bufp mb pb pd bb bv wc wc);
      [exact H| exact HB| eassumption| exact LAY| lia| lia| lia| lia| apply ROOM3; lia| lia|] end.
    match goal with H : _ \/ _ |- _ => destruct H as [[-> X3]|[-> X3]] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4kG L WS HS LB s sp last bufp mb pb pd bb bv wc wc);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| lia| lia| lia|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 wc wc);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| lia| lia| lia| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
    + match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        call (tfb_d4fG L WS HS LB s sp last bufp mb pb pd bb bv wc wc);
        [exact H| exact HB| eassumption| exact LAY| lia| lia| lia| lia| apply ROOM4; lia| lia|] end.
      match goal with H : EMG LB ?mm _ _ ?pb ?pd ?wc (wz ?bv0), HB : bv_unsigned ?wc mod _ = ?bb mod _ |- evt _ _ (MS _ _ _ _ _ ?mm _) =>
        eapply (tfb_dyn_hdr2G L WS HS LB s bfc bdl sp last bufp mb R m pb pd bb bv0 wc wc);
        [exact Ebdl| exact H| exact HB| eassumption| exact LAY| exact MU| exact WM| exact RDB| lia| lia| lia| exact RBd| exact RBV4| exact RPD4| exact HSB| exact ER] end.
Qed.
