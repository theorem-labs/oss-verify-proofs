(** * GzR.RReadG — gz_read at zlib 1.4 on the plain image: the machine segments a file of any content adds to
    [GzR.RRead]'s, proved (      ,              s3, 2026-11-12; the 1.4 walk in place of the relocated 1.3.1 text)

    The statements are GzR/RReadGS's ([X_stmt], closed [Prop]s; its header has the map of gz_read's 1.4 code).  Each
    [X_ok] here walks the issued plain image (gz_read at 0x1e748 .. 0x1ea70): [zs] steps one instruction, [br_true] /
    [br_false] decide a branch.  The walks of the read loop follow GzR/RAvailG's 1.4 gz_avail ones (the same inlined
    gz_load: [again] in the head's padding, errno through its cell, the EAGAIN test). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import RLook RDecomp14 RFetch RRead RAvail RAvailG RReadGS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** The variables a spec is closed over, in RReadGS's order: all of them (the head and the stream), the head's
    alone, or [A] and [lo] alone; then the three placement premises. *)
Local Ltac ctx_all :=
  intros A lo mode fd path size want inp outp direct how start level strategy reset seek msg pad1 ni ti to zp1 zp2
         HA HAlo Hlo.
Local Ltac ctx_head :=
  intros A lo mode fd path size want inp outp direct how start level strategy reset seek msg pad1 HA HAlo Hlo.
Local Ltac ctx_min := intros A lo HA HAlo Hlo.

(* ------------------------------------------------------------------------- *)
(* The copy loop's empty-[out] branch                                        *)
(* ------------------------------------------------------------------------- *)

Theorem grmg_to_fetch_ok : grmg_to_fetch_stmt.
Proof.
  unfold grmg_to_fetch_stmt, grmg_to_fetch_spec. ctx_all.
  intros until m. intros GH ZP HE HW Her Hain Hhow Hsz HL.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MFETCH, GZ_FETCH.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - subst eof. br_true. do 2 zs.
    destruct (Z.eq_dec how 0) as [W0|W0].
    + subst how. br_true. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
    + assert (Hs : len < 2 * size) by (destruct HW as [E|E]; [contradiction| exact E]).
      br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia. br_false. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
  - destruct HE as [HE|HE]; [contradiction|].
    br_false. do 3 zs. br_false. zs.
    destruct (Z.eq_dec how 0) as [W0|W0].
    + subst how. br_false. zs. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
    + assert (Hs : len < 2 * size) by (destruct HW as [E|E]; [contradiction| exact E]).
      br_true. do 4 zs. rewrite ?grd_swrap_shl1 by lia. br_false. do 2 zs.
      apply evt_done. do 4 eexists. reflexivity.
Qed.

Theorem grmg_to_gzip_ok : grmg_to_gzip_stmt.
Proof.
  unfold grmg_to_gzip_stmt, grmg_to_gzip_spec. ctx_all.
  intros until m. intros GH ZP HE Hw0 Hw1 Her Hain Hw Hsz HL HB MI.
  pose proof (munch_refl [(A + 136, A + 184)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MAIN, PC_GRD_MDEC, GDC_DECOMP.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - subst eof. br_true. do 2 zs. br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_true. do 4 zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    split; [unfold gz_head; exact GH|].
    split; [unfold zs_head; rewrite ?(Z.mod_small len 4294967296) in ZP by lia; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - destruct HE as [HE|HE]; [contradiction|].
    br_false. do 3 zs. br_false. zs. br_true. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_true. do 4 zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    split; [unfold gz_head; exact GH|].
    split; [unfold zs_head; rewrite ?(Z.mod_small len 4294967296) in ZP by lia; exact ZP|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grmg_to_copy_ok : grmg_to_copy_stmt.
Proof.
  unfold grmg_to_copy_stmt, grmg_to_copy_spec. ctx_all.
  intros until m. intros GH ZP HE HW Her Hain Hsz HL ER TP1 TP2 TP3 MI.
  assert (L12 : (12 <= length p0)%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A, A + 136); (bv_unsigned tp + -164, bv_unsigned tp + -160)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo, TP3. subst how.
  unfold PC_GRD_MAIN, PC_GRC_LOOP.
  do 2 zs. br_true. do 2 zs. br_true. do 2 zs.
  destruct (Z.eq_dec eof 0) as [E0|E0].
  - subst eof. br_true. do 2 zs. br_false. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_false.
    (* again := 0; __errno_location; s4 := the cell, s9 := 0; errno := 0 *)
    zs. zs. do 3 zs. zs. zs. zs. rewrite ?Z.sub_0_r, ?Z.add_0_r.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [apply head_again_set; [exact L12| exact GH]|].
    split; [eassumption|]. split; [exact MU|]. split; [exact WM| eassumption].
  - destruct HE as [HE|HE]; [contradiction|].
    br_false. do 3 zs. br_false. zs. br_true. do 4 zs. rewrite ?grd_swrap_shl1 by lia.
    br_true. zs. br_false.
    zs. zs. do 3 zs. zs. zs. zs. rewrite ?Z.sub_0_r, ?Z.add_0_r.
    apply evt_done. do 4 eexists. split; [reflexivity|].
    split; [apply head_again_set; [exact L12| exact GH]|].
    split; [eassumption|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_load inlined: the read loop (COPY)                                     *)
(* ------------------------------------------------------------------------- *)

Theorem grc_read_ok : grc_read_stmt.
Proof.
  unfold grc_read_stmt, grc_read_spec. ctx_head.
  intros until m. intros GH HFD HH HL HB HB2.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRC_LOOP. do 3 zs.
  destruct (Z_lt_dec (len - h) 0x40000000) as [LT|GE].
  - br_true. do 5 zs. rewrite Z.min_l by lia. rewrite ?(Z.mod_small h 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
  - br_false. do 6 zs. rewrite Z.min_r by lia. rewrite ?(Z.mod_small h 4294967296) by lia.
    apply evt_done. do 12 eexists. reflexivity.
Qed.

Theorem grc_more_ok : grc_more_stmt.
Proof.
  unfold grc_more_stmt, grc_more_spec. ctx_min.
  intros until m. intros HH HR HHR HL.
  unfold PC_GRC_RET. do 2 zs. rewrite (lts0_pos r) by lia. cbn [negb]. do 2 zs. br_true.
  apply evt_done. eexists. reflexivity.
Qed.

Theorem grc_full_ok : grc_full_stmt.
Proof.
  unfold grc_full_stmt, grc_full_spec. ctx_min.
  intros until m. intros HH HR HHR HHR' HL.
  unfold PC_GRC_RET. do 2 zs. rewrite (lts0_pos r) by lia. cbn [negb]. do 2 zs. br_false. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

Theorem grc_eof_ok : grc_eof_stmt.
Proof.
  unfold grc_eof_stmt, grc_eof_spec. ctx_head.
  intros until m. intros GH HH HL MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRC_RET. do 2 zs. br_true. zs. br_false. do 3 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [unfold gz_head; exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grc_err_ok : grc_err_stmt.
Proof.
  unfold grc_err_stmt, grc_err_spec. ctx_head.
  intros until m. intros GH L12 C HP He HEG HH MI.
  assert (L12' : (12 <= length (pad0_ag 0 p0))%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo, HP.
  unfold PC_GRC_RET.
  do 2 zs. rewrite lts_0_m1. cbn [negb]. zs. rewrite ?lts_m1_0. cbn [negb].
  destruct (Z.eq_dec e 11) as [E11|N11].
  - destruct HEG as [HEG|G0]; [exfalso; exact (HEG E11)|]. subst h.
    zs. zs. br_false. zs. zs. br_false. zs. zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    rewrite (proj2 (Z.eqb_eq e 11) E11).
    split; [rewrite <- (pad0_ag_ag 1 0 p0 L12); apply head_again_set; [exact L12'| exact GH]|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - zs. zs. br_true. zs.
    apply evt_done. do 2 eexists. split; [reflexivity|].
    rewrite (proj2 (Z.eqb_neq e 11) N11).
    split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grc_err_again_ok : grc_err_again_stmt.
Proof.
  unfold grc_err_again_stmt, grc_err_again_spec. ctx_head.
  intros until m. intros GH L12 C HP HH MI.
  assert (L12' : (12 <= length (pad0_ag 0 p0))%nat) by (eapply gz_head_pad0_len; exact GH).
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo, HP.
  unfold PC_GRC_RET.
  do 2 zs. rewrite lts_0_m1. cbn [negb]. zs. rewrite ?lts_m1_0. cbn [negb].
  zs. zs. br_false. zs. zs. br_true. do 2 zs.
  apply evt_done. do 2 eexists. split; [reflexivity|].
  split; [rewrite <- (pad0_ag_ag 1 0 p0 L12); apply head_again_set; [exact L12'| exact GH]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grc_err_strerr_ok : grc_err_strerr_stmt.
Proof.
  unfold grc_err_strerr_stmt, grc_err_strerr_spec. ctx_min.
  intros until m. unfold PC_GRC_STRERR_RET, PC_GRC_GZERR_RET, GAV_GZERROR.
  do 4 zs. apply evt_done. reflexivity.
Qed.

Theorem grc_err_flag_ok : grc_err_flag_stmt.
Proof.
  unfold grc_err_flag_stmt, grc_err_flag_spec. ctx_min.
  intros until m. unfold PC_GRC_GZERR_RET, PC_GRP.
  do 2 zs. apply evt_done. reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* gz_decomp into the caller's buffer (GZIP), on the x.have word alone       *)
(* ------------------------------------------------------------------------- *)

Theorem grz_haveW_ok : grz_haveW_stmt.
Proof.
  unfold grz_haveW_stmt, grz_haveW_spec. ctx_min.
  intros until m. intros GH HK MI.
  pose proof (munch_refl [(A, A + 4)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_MDEC, PC_GRP. do 3 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact GH|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The progress update                                                       *)
(* ------------------------------------------------------------------------- *)

Theorem grp_more_ok : grp_more_stmt.
Proof.
  unfold grp_more_stmt, grp_more_spec. ctx_head.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRP, PC_GRD_MAIN. do 9 zs. br_false. zs. br_true.
  rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
  apply evt_done. unfold grd_main. do 21 eexists. split; [reflexivity|].
  split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

Theorem grp_exit_ok : grp_exit_stmt.
Proof.
  unfold grp_exit_stmt, grp_exit_spec. ctx_head.
  intros until m. intros [j FR] STK LO1 SP63 GH HK HL Hx Hf HP1 HP2 HB1 HB2 HG MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRP, PC_GRD_EXIT. do 9 zs.
  destruct (Z.eq_dec (len - k) 0) as [E0|N0].
  - br_true.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
  - assert (Hf0 : f <> 0) by (destruct Hx as [E|E]; [contradiction| exact E]).
    br_false. zs. br_false. zs.
    rewrite ?(Z.mod_small k 4294967296) in GH by lia. rewrite ?(Z.mod_small k 4294967296) by lia.
    apply evt_done. unfold grd_exit. do 25 eexists. split; [reflexivity|].
    split; [eexists; exact FR|]. split; [exact STK|]. split; [unfold gz_head; exact GH|].
    split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* The skip loop                                                             *)
(* ------------------------------------------------------------------------- *)

Theorem grsg_to_fetch_ok : grsg_to_fetch_stmt.
Proof.
  unfold grsg_to_fetch_stmt, grsg_to_fetch_spec. ctx_all.
  intros until m. intros GH ZP HE HAI Her Hain.
  unfold gz_head in GH. unfold zs_head in ZP. unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRD_SKIP, PC_GRD_SFETCH, GZ_FETCH.
  do 2 zs. br_true. do 2 zs. br_false. do 2 zs. br_false. do 2 zs.
  apply evt_done. eexists. reflexivity.
Qed.

(** The fifteen together. *)
Theorem gz_read_g_segments_ok : gz_read_g_segments.
Proof.
  unfold gz_read_g_segments.
  refine (conj grmg_to_fetch_ok (conj grmg_to_gzip_ok (conj grmg_to_copy_ok (conj grc_read_ok (conj grc_more_ok
          (conj grc_full_ok (conj grc_eof_ok (conj grc_err_ok (conj grc_err_again_ok (conj grc_err_strerr_ok
          (conj grc_err_flag_ok (conj grz_haveW_ok (conj grp_more_ok (conj grp_exit_ok grsg_to_fetch_ok)))))))))))))).
Qed.
