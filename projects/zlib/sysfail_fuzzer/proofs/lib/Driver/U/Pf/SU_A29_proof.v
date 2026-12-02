(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_convs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ArmD Require A26D.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof hgetN_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model PA_lib minvc_sysSU U_u8 H_stage H_take H_bounded H_u16 A26_sim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_fill A26_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ByteFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U_take_SU U_take_SU_proof U_u16_SU U_u16_SU_proof U_fill_SU U_fill_SU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require F_printf_core_common.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A29_walk SU_A29_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A29.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma SU29_ENTRY_arm : SU29_ENTRY = SU_ARM_ENTRY 29.
Proof. vm_compute. reflexivity. Qed.
Lemma SU29_EXIT_depi : SU29_EXIT = SU_DEPI.
Proof. reflexivity. Qed.

 
 
 
Definition FMT_fsetSU : list Z := str "file_set src=%u size=%lu h=%016llx" ++ [10; 0].
Definition fset_lineSU (src n h : Z) : list Z :=
  s"file_set src=" ++ udecZ src ++ s" size=" ++ udecZ n ++ s" h=" ++ hex16 h ++ [10].
Lemma x16_open29U : forall h, 0 <= h < 2^64 ->
  concat (if 16 <=? zlength (Printf_model.hex_digits 32 h) + (if h =? 0 then 1 else 0) then []
          else [zrepeat 48 (16 - (zlength (Printf_model.hex_digits 32 h) + (if h =? 0 then 1 else 0)))])
  ++ concat (if h =? 0 then [[48]] else []) ++ Printf_model.hex_digits 32 h = hex16 h.
Proof.
  intros h H. rewrite <- (Printf_convs.concat_x16_pieces h H). unfold Printf_convs.x16_pieces. cbv zeta.
  cbn [app concat]. rewrite !concat_app. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.
Lemma line_fsetSU : forall src n h, 0 <= src < 2^32 -> 0 <= n < 2^64 -> 0 <= h < 2^64 ->
  renders FMT_fsetSU [PA_u src; PA_lu n; PA_lu h] (fset_lineSU src n h).
Proof.
  intros src n h R1 R2 R3. unfold FMT_fsetSU, fset_lineSU. pp_line.
  rewrite (x16_open29U h R3). reflexivity.
Qed.
Lemma hex_aux_len29U : forall k v acc, length (DslBytes.hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [DslBytes.hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma fset_lineSU_len : forall src n h, 1 <= zlength (fset_lineSU src n h) <= 239.
Proof.
  intros src n h.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length src) as L1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.udecZ_length n) as L2.
  assert (L3 : length (hex16 h) = 16%nat) by (unfold hex16; rewrite hex_aux_len29U; reflexivity).
  unfold fset_lineSU, zlength. cbv delta [DslBytes.byte] in *.
  generalize dependent (udecZ src). generalize dependent (udecZ n). generalize dependent (hex16 h). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma fset_lineSU_bytes : forall src n h, Forall (fun ch => 0 <= ch < 256) (fset_lineSU src n h).
Proof.
  intros. unfold fset_lineSU.
  repeat first [apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.
Lemma arg_u_small29U : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_u u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. rewrite unsigned_lit by lia. apply Z.mod_small. lia. Qed.
Lemma arg_lu_ok29U : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply unsigned_lit. lia. Qed.
Lemma fnv1a_range29U : forall bs h, 0 <= h < 2^64 -> 0 <= SysState.fnv1a h bs < 2^64.
Proof.
  induction bs as [|b r IH]; intros h H; cbn [SysState.fnv1a]; [exact H|].
  apply IH. unfold SysState.m64. apply Z.mod_pos_bound. lia.
Qed.
Lemma digest_range29U : forall s, 0 <= SysState.sysm_file_digest s < 2^64.
Proof. intros s. unfold SysState.sysm_file_digest. apply fnv1a_range29U. unfold SysState.FNV_OFFSET. lia. Qed.

 
 
 
Lemma vm_rel_t29U : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_t29U : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_t29U : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma zt_errno_same29U : forall (t : DslZlibS.zt) s',
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t s') (DslZlibS.zt_errno t) = DslZlibS.zt_set_sys t s'.
Proof. intros t s'. destruct t. reflexivity. Qed.
Lemma to_bytes_unsigned29U : forall l, Forall (fun b => 0 <= b < 256) l -> map bv_unsigned (to_bytes l) = l.
Proof.
  induction l as [|x l IH]; intros H; [reflexivity|].
  apply Forall_cons_iff in H as [Hx Hl]. unfold to_bytes in *. cbn [map].
  rewrite IH by exact Hl. f_equal.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 8) with 256. apply Z.mod_small. exact Hx.
Qed.
Lemma cs_mapC8_29U : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.



Definition band29U (j0 : list byte) (a : word) (j2 : list byte) (b : word) (j4 : list byte) : list cell :=
  [CB 80 j0; C8 a; CB 40 j2; C8 b; CB 112 j4].
Lemma band29U_size : forall j0 a j2 b j4, cells_size (band29U j0 a j2 b j4) = 248%nat.
Proof. intros. reflexivity. Qed.
Lemma band29U_join : forall (m : mem) A j0 a j2 b j4 rest,
  rw_cells psegsUS m A [CB 80 j0] -> rw_cells psegsUS m (A + 80) [C8 a] -> rw_cells psegsUS m (A + 88) [CB 40 j2] ->
  rw_cells psegsUS m (A + 128) [C8 b] -> rw_cells psegsUS m (A + 136) (CB 112 j4 :: rest) ->
  rw_cells psegsUS m A (band29U j0 a j2 b j4 ++ rest).
Proof.
  intros m A j0 a j2 b j4 rest H0 H1 H2 H3 H4. unfold band29U.
  change ([CB 80 j0; C8 a; CB 40 j2; C8 b; CB 112 j4] ++ rest)
    with ([CB 80 j0] ++ ([C8 a] ++ ([CB 40 j2] ++ ([C8 b] ++ (CB 112 j4 :: rest))))).
  apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact H0|].
  apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact H1|].
  apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [replace (A + Z.of_nat (cells_size [CB 80 j0]) + Z.of_nat (cells_size [C8 a])) with (A + 88) by (cbn; lia); exact H2|].
  apply (proj2 (rw_cells_app psegsUS _ _ _ _)).
  split; [replace (A + Z.of_nat (cells_size [CB 80 j0]) + Z.of_nat (cells_size [C8 a]) + Z.of_nat (cells_size [CB 40 j2])) with (A + 128) by (cbn; lia); exact H3|].
  replace (A + Z.of_nat (cells_size [CB 80 j0]) + Z.of_nat (cells_size [C8 a]) + Z.of_nat (cells_size [CB 40 j2])
             + Z.of_nat (cells_size [C8 b])) with (A + 136) by (cbn; lia). exact H4.
Qed.
Lemma band29U_count : forall (m : mem) A j0 a j2 b j4 rest,
  rw_cells psegsUS m A (band29U j0 a j2 b j4 ++ rest) -> rw_cells psegsUS m (A + 128) [C8 b].
Proof.
  intros m A j0 a j2 b j4 rest H. unfold band29U in H.
  change ([CB 80 j0; C8 a; CB 40 j2; C8 b; CB 112 j4] ++ rest)
    with ([CB 80 j0; C8 a; CB 40 j2] ++ ([C8 b] ++ (CB 112 j4 :: rest))) in H.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in H. destruct H as [_ H].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in H. destruct H as [H _].
  replace (A + Z.of_nat (cells_size [CB 80 j0; C8 a; CB 40 j2])) with (A + 128) in H by (cbn; lia). exact H.
Qed.
Lemma band29U_post : forall (m : mem) A j0 a j2 b j4 sv,
  rw_cells psegsUS m A (band29U j0 a j2 b j4 ++ map C8 sv) ->
  (exists loc', rw_cells psegsUS m A [CB 248 loc']) /\ rw_cells psegsUS m (A + SU_DS_SAVES_OFF) (map C8 sv).
Proof.
  intros m A j0 a j2 b j4 sv H.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in H. destruct H as [HB HS].
  rewrite band29U_size in HS. split; [| exact HS].
  pose proof (rw_cells_merge psegsUS m A [] (band29U j0 a j2 b j4) [] (ltac:(rewrite app_nil_r; exact HB))) as X.
  cbn [app] in X. rewrite band29U_size in X. eexists. exact X.
Qed.

 
Lemma band29U_split : forall (m : mem) A j0 a j2 b j4 rest,
  rw_cells psegsUS m A (band29U j0 a j2 b j4 ++ rest) ->
  rw_cells psegsUS m A [CB 80 j0] /\ rw_cells psegsUS m (A + 80) [C8 a] /\ rw_cells psegsUS m (A + 88) [CB 40 j2]
  /\ rw_cells psegsUS m (A + 128) [C8 b] /\ rw_cells psegsUS m (A + 136) (CB 112 j4 :: rest).
Proof.
  intros m A j0 a j2 b j4 rest H. unfold band29U in H.
  change ([CB 80 j0; C8 a; CB 40 j2; C8 b; CB 112 j4] ++ rest)
    with ([CB 80 j0] ++ ([C8 a] ++ ([CB 40 j2] ++ ([C8 b] ++ (CB 112 j4 :: rest))))) in H.
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in H. destruct H as [H0 H].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in H. destruct H as [H1 H].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in H. destruct H as [H2 H].
  apply (proj1 (rw_cells_app psegsUS _ _ _ _)) in H. destruct H as [H3 H4].
  replace (A + Z.of_nat (cells_size [CB 80 j0])) with (A + 80) in H1 by (cbn; lia).
  replace (A + Z.of_nat (cells_size [CB 80 j0]) + Z.of_nat (cells_size [C8 a])) with (A + 88) in H2 by (cbn; lia).
  replace (A + Z.of_nat (cells_size [CB 80 j0]) + Z.of_nat (cells_size [C8 a]) + Z.of_nat (cells_size [CB 40 j2]))
    with (A + 128) in H3 by (cbn; lia).
  replace (A + Z.of_nat (cells_size [CB 80 j0]) + Z.of_nat (cells_size [C8 a]) + Z.of_nat (cells_size [CB 40 j2])
             + Z.of_nat (cells_size [C8 b])) with (A + 136) in H4 by (cbn; lia).
  tauto.
Qed.
Lemma band29U_move : forall (m m' : mem) W A j0 a j2 b j4 rest a' b',
  rw_cells psegsUS m A (band29U j0 a j2 b j4 ++ rest) -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W A 80 -> disjoint_from W (A + 88) 40 -> disjoint_from W (A + 136) (Z.of_nat (cells_size (CB 112 j4 :: rest))) ->
  rw_cells psegsUS m' (A + 80) [C8 a'] -> rw_cells psegsUS m' (A + 128) [C8 b'] ->
  rw_cells psegsUS m' A (band29U j0 a' j2 b' j4 ++ rest).
Proof.
  intros m m' W A j0 a j2 b j4 rest a' b' H MU WM D0 D2 D4 Ha Hb.
  destruct (band29U_split _ _ _ _ _ _ _ _ H) as (H0 & _ & H2 & _ & H4).
  apply band29U_join; [| exact Ha| | exact Hb| ].
  - eapply (rw_cells_transport psegsUS); [exact H0| exact MU| exact WM| exact D0].
  - eapply (rw_cells_transport psegsUS); [exact H2| exact MU| exact WM| exact D2].
  - eapply (rw_cells_transport psegsUS); [exact H4| exact MU| exact WM| exact D4].
Qed.
Lemma band29U_of : forall (m : mem) A j0 a j2 b j4 sv,
  rw_cells psegsUS m A [CB 80 j0; C8 a; CB 40 j2; C8 b; CB 112 j4] -> rw_cells psegsUS m (A + SU_DS_SAVES_OFF) (map C8 sv) ->
  rw_cells psegsUS m A (band29U j0 a j2 b j4 ++ map C8 sv).
Proof.
  intros m A j0 a j2 b j4 sv H1 H2. apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact H1|].
  rewrite band29U_size. exact H2.
Qed.

 
Lemma sd_pc_pc29U : forall (d : DS) x y, sd_pc (sd_pc d x) y = sd_pc d y.
Proof. intros d x y. destruct d. reflexivity. Qed.
Lemma d_pc_sd_pc29U : forall (d : DS) x, d_pc (sd_pc d x) = x.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma d_fe_sd_pc29U : forall (d : DS) x, d_fe (sd_pc d x) = d_fe d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma d_prog_sd_pc29U : forall (d : DS) x, d_prog (sd_pc d x) = d_prog d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma d_steps_sd_pc29U : forall (d : DS) x, d_steps (sd_pc d x) = d_steps d.
Proof. intros d x. destruct d. reflexivity. Qed.
Lemma u8D_shape29U : forall (d : DS), exists pc, snd (A26D.u8D d) = sd_pc d pc /\ d_pc d <= pc
  /\ (d_pc d <= d_fe d -> pc <= d_fe d).
Proof.
  intros d. unfold A26D.u8D. destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT]; cbn [snd].
  - exists (d_pc d). split; [destruct d; reflexivity| lia].
  - exists (d_pc d + 1). split; [reflexivity| lia].
Qed.
Lemma takeD_shape29U : forall cap (d : DS), exists pc w,
  A26D.takeD cap d = (zslice pc (pc + w) (d_prog d), sd_pc d (pc + w))
  /\ d_pc d <= pc /\ 0 <= w /\ (d_pc d <= d_fe d -> pc + w <= d_fe d).
Proof.
  intros cap d. unfold A26D.takeD, A26D.boundedD, A26D.u16D.
  destruct (u8D_shape29U d) as (p1 & E1 & B1).
  destruct (A26D.u8D d) as [a da]. cbn [snd] in E1. subst da.
  destruct (u8D_shape29U (sd_pc d p1)) as (p2 & E2 & B2).
  destruct (A26D.u8D (sd_pc d p1)) as [b db]. cbn [snd] in E2. subst db.
  rewrite d_pc_sd_pc29U, d_fe_sd_pc29U in B2.
  cbv zeta. rewrite !sd_pc_pc29U, !d_pc_sd_pc29U, !d_fe_sd_pc29U, !d_prog_sd_pc29U.
  lazymatch goal with |- context [zslice p2 (p2 + ?W) _] => exists p2, W end.
  split; [reflexivity|].
  repeat match goal with |- context [if ?x <? ?y then _ else _] => destruct (Z.ltb_spec x y) end; lia.
Qed.
Lemma mf_sd_pc29U : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d. constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma vm_wf_sd_pc29U : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma dinv_sd_pc29U : forall (d : DS) x, dinv d -> d_op_off d <= x <= d_fe d -> dinv (sd_pc d x).
Proof.
  intros d x DI R. pose proof (vm_wf_sd_pc29U d x (di_wf d DI) R) as W'.
  destruct d. destruct DI. constructor; cbn in *; assumption.
Qed.
Lemma Forall_zslice29U : forall (P : Z -> Prop) a b l, Forall P l -> Forall P (zslice a b l).
Proof.
  intros P a b l H. unfold zslice. apply Forall_forall. intros x Hx.
  apply (proj1 (Forall_forall _ _) H).
  lazymatch type of Hx with In x (firstn ?A (skipn ?B l)) =>
    assert (Hs : In x (skipn B l)) by (rewrite <- (firstn_skipn A (skipn B l)); apply in_or_app; left; exact Hx);
    rewrite <- (firstn_skipn B l); apply in_or_app; right; exact Hs end.
Qed.
 
Lemma stk_over_cells29U : forall (m m' : mem) lo hi A cs,
  stk psegsUS m lo hi -> lo <= A -> A + Z.of_nat (cells_size cs) <= hi ->
  munch [(A, A + Z.of_nat (cells_size cs))] m m' -> wmono psegsUS m m' -> rw_cells psegsUS m' A cs ->
  stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi A cs ST L H MU WM C.
  destruct (stk_split psegsUS m lo A hi ST ltac:(lia)) as [S1 S23].
  destruct (stk_split psegsUS m A (A + Z.of_nat (cells_size cs)) hi S23 ltac:(lia)) as [_ S3].
  assert (S1' : stk psegsUS m' lo A)
    by (eapply (stk_transport_disjoint psegsUS); [exact S1| exact MU| exact WM| cbn; split; [lia| exact I]]).
  assert (S3' : stk psegsUS m' (A + Z.of_nat (cells_size cs)) hi)
    by (eapply (stk_transport_disjoint psegsUS); [exact S3| exact MU| exact WM| cbn; split; [lia| exact I]]).
  pose proof (stk_of_rw_cells psegsUS m' A cs C) as S2.
  exact (stk_merge psegsUS m' lo A hi S1' (stk_merge psegsUS m' A _ hi S2 S3' ltac:(lia)) ltac:(lia)).
Qed.
 
Lemma take_sim29U : forall hp PAY CFG (cap : N) (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d -> (Z.of_N cap <= 65536) ->
    to_bytes (fst (A26D.takeD cap d)) = fst (H_stage.take_src c (to_bytes (d_prog d)) (Z.of_N cap))
    /\ vm_rel hp PAY CFG (snd (A26D.takeD cap d)) (snd (H_stage.take_src c (to_bytes (d_prog d)) (Z.of_N cap)))
    /\ vm_wf (snd (A26D.takeD cap d)).
Proof.
  intros hp PAY CFG cap d c R WF HC. unfold A26D.takeD, H_stage.take_src, H_take.take_vmc, H_take.take_w.
  pose proof (A26_sim.bounded_sim hp PAY CFG cap d c R WF) as (A & R1 & W1 & K1).
  destruct (A26D.boundedD cap d) as [want d1]. cbn [fst snd] in *.
  unfold H_bounded.bounded_val, H_bounded.cap_clamp, H_bounded.DSL_BUF_MAX in A.
  replace (65536 <? Z.of_N cap) with false in A by (symmetry; apply Z.ltb_ge; lia).
  pose proof R1 as ER. unfold vm_rel in ER. vmcbn_in ER.
  assert (EPC : d_pc d1 = H_u16.u16_pc c (to_bytes (d_prog d))) by (decompose [and] ER; congruence).
  assert (EFE : d_fe d1 = mv_frame_end c) by (decompose [and] ER; congruence).
  assert (EPG : d_prog d1 = d_prog d) by (destruct K1 as [? _]; assumption).
  pose proof (vw_cur _ W1) as CUR1.
  pose proof (Z.mod_pos_bound (H_u16.u16_val c (to_bytes (d_prog d))) (Z.of_N cap + 1) ltac:(lia)) as MB.
  set (pc1 := H_u16.u16_pc c (to_bytes (d_prog d))) in *. set (fe := mv_frame_end c) in *.
  set (w := if fe - pc1 <? Z.of_N want then fe - pc1 else Z.of_N want).
  assert (W0 : 0 <= w <= fe - pc1) by (subst w; destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia).
  rewrite EPC, EFE, EPG. fold w. replace (if w <? 0 then 0 else w) with w by (destruct (Z.ltb_spec w 0); lia).
  assert (TW : (if pc1 <? fe then Z.min (H_u16.u16_val c (to_bytes (d_prog d)) mod (Z.of_N cap + 1)) (fe - pc1) else 0) = w).
  { rewrite <- A. subst w. destruct (Z.ltb_spec pc1 fe); destruct (Z.ltb_spec (fe - pc1) (Z.of_N want)); lia. }
  rewrite TW.
  split. { unfold zslice, to_bytes. rewrite <- firstn_map, <- skipn_map. replace (pc1 + w - pc1) with w by lia. reflexivity. }
  split; [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.vm_rel_from R1|].
  destruct W1; constructor; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.dvcbn; try assumption. lia.
Qed.
 
Definition fill_r29U (cap : N) (dd : DS) : list Z * DS :=
  let '(n, d3) := A26D.boundedD cap dd in if (n =? 0)%N then ([], d3) else A26D.fillD n d3.
 
Definition hsrc29U (w : option (N * handle DslZlibS.zobj)) : option (list Z) :=
  match w with
  | Some (_, e) => match h_p e with Some o => Some (ltakeN (Z.to_N (h_n e)) (DslZlibS.zobj_bytes o)) | None => None end
  | None => None
  end.

 
Lemma fill_bytes_fb29U : forall k x acc,
  fill_bytes k x acc = (rev acc ++ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_list k x,
                        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last k x).
Proof.
  induction k as [|k IH]; intros x acc;
    cbn [fill_bytes OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last].
  - unfold rev'. rewrite <- rev_alt, app_nil_r. reflexivity.
  - rewrite IH. cbn [rev]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma fb_last_range29U : forall k x, 0 <= x < 2^64 -> 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last k x < 2^64.
Proof.
  induction k as [|k IH]; intros x Hx; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last]; [exact Hx|].
  apply IH. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.xorshift_next_range. exact Hx.
Qed.
Lemma fb_list_length29U : forall k x, length (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_list k x) = k.
Proof.
  induction k as [|k IH]; intros x; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_list length]; [reflexivity|].
  rewrite IH. reflexivity.
Qed.
 
Lemma fillD_sim29U : forall hp PAY CFG (n : N) (d : DS) c, vm_rel hp PAY CFG d c -> vm_wf d ->
    to_bytes (fst (A26D.fillD n d))
      = map (Z_to_bv 8) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_list (N.to_nat n) (mv_rng c))
    /\ Forall (fun b => 0 <= b < 256) (fst (A26D.fillD n d))
    /\ length (fst (A26D.fillD n d)) = N.to_nat n
    /\ vm_rel hp PAY CFG (snd (A26D.fillD n d))
         (VmCells.set_rng c (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last (N.to_nat n) (mv_rng c)))
    /\ vm_wf (snd (A26D.fillD n d)) /\ PA_model.dkeep d (snd (A26D.fillD n d)) /\ PA_model.prstep d (snd (A26D.fillD n d)).
Proof.
  intros hp PAY CFG n d c R WF.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ByteFacts.fill_bytes_ok (N.to_nat n) (d_rng d) [] (Forall_nil _)) as HB.
  unfold A26D.fillD in *. rewrite fill_bytes_fb29U in *. cbn [fst snd rev app] in *.
  pose proof R as ER. unfold vm_rel in ER. vmcbn_in ER.
  assert (ERNG : mv_rng c = d_rng d) by (decompose [and] ER; congruence).
  rewrite ERNG.
  split; [reflexivity|]. split; [exact HB|]. split; [apply fb_list_length29U|].
  split; [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.vm_rel_from R|].
  split.
  { destruct WF; constructor; OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_sim.dvcbn; try assumption.
    apply fb_last_range29U. assumption. }
  split; [repeat split; reflexivity|].
  exists (d_pc d), (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last (N.to_nat n) (d_rng d)).
  split; [destruct d; reflexivity|]. split; [lia| intros RR; apply fb_last_range29U; exact RR].
Qed.
 
Lemma prstep_steps29U : forall (d d' : DS), PA_model.prstep d d' -> d_steps d' = d_steps d.
Proof. intros d d' (p & r & -> & _ & _). destruct d. reflexivity. Qed.


Lemma sys_cells_far29U : forall (m m' : mem) W (z : SysState.sysS),
  TrampSysStmtSU.sys_cells m z -> munch W m m' -> wmono psegsUS m m' ->
  (forall A n, TrampSysStmt.PLAN_TAB AddrUS.d_fabsent <= A -> A + n <= TrampSysStmt.SYS_END AddrUS.d_fabsent ->
     disjoint_from W A n) ->
  TrampSysStmtSU.sys_cells m' z.
Proof.
  intros m m' W z SC MU WM DJ.
  unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
  pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. apply DJ; cbn; lia.
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. apply DJ; [lia|].
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity.
    apply DJ; lia.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity).
    apply DJ; lia.
  - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. apply DJ; lia.
  - exact WF.
Qed.
 
Lemma outside_sub29U : forall a b c e x, a <= c -> e <= b -> ~ (a <= x < b) -> ~ (c <= x < e).
Proof. intros a b c e x H1 H2 H3 H4. apply H3. lia. Qed.
 
Ltac sub_fp29U :=
  let x := fresh "x" in let Hx := fresh "Hx" in
  intros x Hx; try unfold sys_winFU29 in *; try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fillW in *;
  cbn [outside app] in Hx |- *;
  repeat match type of Hx with _ /\ _ => let h := fresh "O" in destruct Hx as [h Hx] end;
  repeat split; try exact I;
  match goal with
  | O : ~ (?a <= x < ?b) |- ~ (?c <= x < ?e) =>
      apply (outside_sub29U a b c e x);
        [ apply Z.le_refl
        | first [ apply Z.le_refl
                | (rewrite <- !Z.add_assoc; apply Z.le_refl)
                | (unfold SU_SC_FILE; apply Z.add_le_mono_l; assumption) ]
        | exact O ]
  end.
 
Lemma arena_chain_size29U : forall m head (ar : list (bptr * Z)) LA p A t,
  arena_chain psegsUS m head ar LA -> In (p, A, t) LA -> 16 <= t <= 16 + 65536.
Proof.
  intros m head ar. revert head.
  induction ar as [|[b t0] ar IH]; intros head [|[[b' A0] sz] LA] p A t Hc Hin; cbn in Hc, Hin; try tauto.
  destruct Hc as (E1 & E2 & E3 & HA & HT & next & _ & Hc'). destruct Hin as [Heq | Hin].
  - injection Heq as <- <- <-. lia.
  - exact (IH next LA p A t Hc' Hin).
Qed.
 
Lemma implM_bind_ret29U : forall {A B C : Type} (mm : MD PState bptr DslZlibS.zt DslZlibS.zobj A) (f : A -> B)
    (k : B -> MD PState bptr DslZlibS.zt DslZlibS.zobj C) (d : DS) st Q ms,
  implM psegsUS (mm d) st (fun r s' ms' => implM psegsUS (k (f (fst r)) (snd r)) s' Q ms') ms ->
  implM psegsUS (bindD (bindD mm (fun w => retD (f w))) k d) st Q ms.
Proof.
  intros A B C mm f k d st Q ms H.
  eapply implMD_bind with (Q1 := fun r s' ms' => implM psegsUS (k (fst r) (snd r)) s' Q ms').
  - eapply implMD_bind; [exact H|]. intros a d' s' ms' HH. apply implMD_ret. apply evt_done. exact HH.
  - intros b d' s' ms' HH. exact HH.
Qed.
Lemma ltakeN_zlen29U : forall (bs : list Z), ltakeN (Z.to_N (zlength bs)) bs = bs.
Proof.
  intros bs. pose proof (DslLemmas.ltakeN_app_exact bs []) as H. rewrite app_nil_r in H.
  rewrite DslLemmas.lengthN_length in H. unfold zlength.
  replace (Z.to_N (Z.of_nat (length bs))) with (N.of_nat (length bs)) by lia. exact H.
Qed.
Lemma zt_same29U : forall t : DslZlibS.zt,
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.

Section Pres29U.
  Context {rc : runConstT}.
  Lemma presSU_of_munch_out29U : forall F (Wn : Z -> Prop) W (m m' : mem), munch W m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F Wn a -> outside W a) -> presSU F Wn m m'.
  Proof using.
    intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
  Qed.
  Lemma presSU_mono29U : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|[H|H]];
      [left; split; [exact H1| intros X; apply H2, HW, X]| right; left; exact H| right; right; exact H].
  Qed.
End Pres29U.

Section Arm29SU.
  Context {rc : runConstT}.
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_BYTES : LR_BYTES_lawSU librep.
  Hypothesis LR_TSYS : LawTsysSU.LR_TSYS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis TFSET : TrampSysStmtSU.tramp_sysm_file_setSU_stmt.
  Hypothesis TFDIG : TrampSysStmtSU.tramp_sysm_file_digestSU_stmt.
  Hypothesis HGETN : hgetN_siteSU.hgetN_siteSU_stmt.
  Hypothesis Z29S : zstepS 29%N = SysArmsS.op_file_set ps_so set_so_ps.
  Hypothesis BK29S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 29%N.
  Hypothesis BKK29S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 29%N.

   
  Local Open Scope dmd_scope.
  Definition fset_tail29U (src : N) (po : option (list Z)) : MD PState bptr DslZlibS.zt DslZlibS.zobj Z :=
    match po with
    | None => ret DSL_SKIP
    | Some p =>
        t <- tget ;;
        let '(r, s') := SysState.sysm_file_set (zt_sys t) p (Z.of_nat (List.length p)) false in
        tput (zt_set_sys t s') ;;;
        if negb (r =? 0) then ret DSL_SKIP
        else (znote ps_so set_so_ps (s"file_set src=" ++ udecN src ++ s" size=" ++ udecZ (Z.of_nat (List.length p))
                    ++ s" h=" ++ hex16 (SysState.sysm_file_digest s') ++ [10]) ;;;
              ret DSL_OK)
    end.
  Local Close Scope dmd_scope.

  

  Lemma join29U : forall (F : actxSU) (d dJ : DS) (st : PState) (m mJ : mem) (cJ : vmc) (sv : list word)
      (j0 : list byte) (a80 : word) (j2 j4 : list byte)
      (FR : bvmap 5 word) (fc : bv 32) (src : N) (p : list Z) (P : Z)
      (ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUc librep hp F dJ st mJ cJ -> arm_room d -> mf 0 d dJ -> frm0 fc ->
    length sv = 13%nat ->
    rw_cells psegsUS mJ (ac_sp F - SU_DS_FRAME)
      (band29U j0 a80 j2 (Z_to_bv 64 (Z.of_nat (length p))) j4 ++ map C8 sv) ->
    presSU F (winArmSU F) m mJ ->
    (src < 4)%N -> Forall (fun b => 0 <= b < 256) p -> Z.of_nat (length p) <= 65536 -> 0 < P < 2^64 ->
    bytes_at psegsUS mJ P (to_bytes p) ->
    TrampSysStmt.buf_apart AddrUS.d_fabsent 32 P (Z.of_nat (length p)) (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 RATP) ->
    implM psegsUS (fset_tail29U src (Some p) dJ) st
      (arm_postSU librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (Z.of_N src)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (Z.of_nat (length p))) (Z_to_bv 64 P)
               x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SU29_JOIN) fc None mJ (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_TSYS LR_ZTINV NOTE TFSET TFDIG.
    intros F d dJ st m mJ cJ sv j0 a80 j2 j4 FR fc src p P ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 AOK MC ROOM MFJ FRM LSV FRMJ PRJ SRC BYP LENP PR BAT APART.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (subst SPD; unfold SU_DS_FRAME; lia).
    assert (ALS' : ac_lo F + 65536 <= SPD) by exact ALS.
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    set (frame := band29U j0 a80 j2 (Z_to_bv 64 (Z.of_nat (length p))) j4 ++ map C8 sv) in *.
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. rewrite cells_size_app, band29U_size, cs_mapC8_29U, LSV. reflexivity. }
     
    unfold fset_tail29U.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    set (n := Z.of_nat (length p)) in *.
    assert (NR : 0 <= n <= 65536) by (unfold n; lia).
    destruct (SysState.sysm_file_set (DslZlibS.zt_sys (d_t dJ)) p n false) as [r s'] eqn:FS.
    assert (R0 : r = 0).
    { pose proof FS as FS0. unfold SysState.sysm_file_set in FS0. rewrite Z.gtb_ltb in FS0.
      rewrite (proj2 (Z.ltb_ge SysState.FILE_MAX n) ltac:(unfold SysState.FILE_MAX; lia)) in FS0. cbn [orb andb] in FS0.
      injection FS0 as E1 E2. lia. }
    subst r.
    apply PA_fr_lib.implMD_modify_bind.
    set (d3 := sd_t dJ (DslZlibS.zt_set_sys (d_t dJ) s')).
    match goal with |- context [if negb (0 =? 0) then ?A else ?B] => change (if negb (0 =? 0) then A else B) with B end.
     
    destruct (proj1 (MemInvSUc_NL librep hp F dJ st mJ cJ) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; unfold SU_TR_FRAME in AAB; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    assert (PU : bv_unsigned (Z_to_bv 64 P) = P) by (apply unsigned_lit; lia).
    destruct (stk_split psegsUS mJ (ac_lo F) SPD (ac_sp F) ST ltac:(lia)) as [STL STH].
     
    apply PA_fr_lib.implM_prefix'. apply su29_join.
    eapply evt_cut.
    { pose proof TFSET as G.
      unfold TrampSysStmtSU.tramp_sysm_file_setSU_stmt, TrampSysStmt.tramp_sysm_file_set_stmt in G.
      specialize (G (Z_to_bv 64 SU29_RET_SET) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (Z.of_N src)) (Z_to_bv 64 P) (Z_to_bv 64 n)
                    x12 x13 x14 x15 x16 x17 (Z_to_bv 64 n) (Z_to_bv 64 P) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                    FR fc mJ (DslZlibS.zt_sys (d_t dJ)) n (ac_lo F) (to_bytes p)).
      rewrite PU, (to_bytes_unsigned29U p BYP) in G.
      replace (P =? 0) with false in G by (symmetry; apply Z.eqb_neq; lia).
      rewrite FS in G.
      apply G; clear G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS (conj STL (conj _ (conj MEMI (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - reflexivity.
      - lia.
      - intros _ _. split; [exact BAT|].
        split; [unfold to_bytes; rewrite length_map; unfold n; rewrite Nat2Z.id; reflexivity| exact APART]. }
    cbv beta. intros ms1 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m1
                          & -> & MU1 & WM1 & MI1 & STK1 & SYS1).
    rewrite (ret_pc_even SU29_RET_SET) by (unfold SU29_RET_SET; cbn; lia).
    rewrite SPDR in MU1, STK1.
     
    assert (FRM1 : rw_cells psegsUS m1 SPD frame).
    { eapply (rw_cells_transport psegsUS); [exact FRMJ| exact MU1| exact WM1|].
      rewrite FRS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_DS_FRAME.
      split; [lia| split; [lia| exact I]]. }
     
    eapply (su29_set_z _ SPD (Z_to_bv 64 n) m1 FR fc); [exact MI1| exact (band29U_count _ _ _ _ _ _ _ _ FRM1)|].
    eapply evt_cut.
    { pose proof TFDIG as G.
      unfold TrampSysStmtSU.tramp_sysm_file_digestSU_stmt, TrampSysStmt.tramp_sysm_file_digest_stmt,
             TrampSysStmt.sysm_getter_stmt in G.
      specialize (G (Z_to_bv 64 SU29_RET_DIG) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    y5 y6 y7 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (Z.of_N src)) (Z_to_bv 64 0)
                    y11 y12 y13 y14 y15 y16 y17
                    (Z_to_bv 64 n) (Z_to_bv 64 P) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 FR fc m1 s' (ac_lo F)).
      apply G.
      unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
      refine (conj SYS1 (conj STK1 (conj _ (conj MI1 (conj _ _))))).
      - lia.
      - unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - unfold RATP. lia. }
    cbv beta. intros ms2 (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & m2
                          & -> & MU2 & WM2 & MI2 & STK2 & SYS2).
    rewrite (ret_pc_even SU29_RET_DIG) by (unfold SU29_RET_DIG; cbn; lia).
    rewrite SPDR in MU2, STK2.
    pose proof (wmono_trans psegsUS _ _ _ WM1 WM2) as WM12.
     
    assert (OUTH : forall a, a < ATOP -> (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
              outside ([(SPD - 32, SPD)] ++ minvc_sysSU.sys_winSU) a).
    { intros a H1 H2. unfold minvc_sysSU.sys_winSU. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch ([(SPD - 32, SPD)] ++ minvc_sysSU.sys_winSU) mJ m2).
    { unfold minvc_sysSU.sys_winSU. cbn [app] in MU1, MU2 |- *.
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU1) (munch_weaken _ _ _ _ _ MU2)).
      - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| exact I]].
      - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [lia| split; [exact X2| exact I]]. }
    assert (ERR2 : rw_cells psegsUS m2 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t dJ)))]).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2|].
      - eapply (rw_cells_transport psegsUS); [exact ERR| exact MU1| exact WM1|].
        cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]].
      - cbn [disjoint_from app cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]]. }
    assert (STH2 : stk psegsUS m2 SPD (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STH| exact MUc| exact WM12|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsUS m2 (ac_lo F) SPD (ac_sp F) STK2 STH2 ltac:(lia)).
    assert (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) cJ).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MUc| exact WM12|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_V_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (FRM2 : rw_cells psegsUS m2 SPD frame).
    { eapply (rw_cells_transport psegsUS); [exact FRM1| exact MU2| exact WM2|].
      rewrite FRS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_DS_FRAME.
      split; [lia| split; [lia| exact I]]. }
    assert (LR2 : librep m2 d3 (pws cJ) LA LBL).
    { assert (ZER : - 2 ^ 31 <= DslZlibS.zt_errno (d_t dJ) < 2 ^ 31)
        by (destruct (LR_ZTINV _ _ _ _ _ LR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER); exact ZER).
      apply (LR_TSYS mJ m2 dJ d3 (pws cJ) LA LBL s' (DslZlibS.zt_errno (d_t dJ)) LR); try reflexivity; try exact ZER;
        try (unfold d3; cbn [d_t sd_t]; symmetry; apply zt_errno_same29U).
      intros a Ha. apply MUc.
      assert (AR : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
      { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
        - apply PA_fr_lib.In_lib_arena in Hb.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
      rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
      destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
      unfold minvc_sysSU.sys_winSU. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (EST3 : d_steps d3 = d_steps dJ) by reflexivity.
    assert (MC3 : MemInvSUc librep hp F d3 st m2 cJ).
    { eapply (minvc_sysSU.minvc_sysSU librep hp F dJ d3 st mJ m2 [(SPD - 32, SPD)] cJ cJ LA LBL s'
                (DslZlibS.zt_errno (d_t dJ)) AOK NL); try reflexivity.
      all: first [ exact EST3 | exact MUc | exact WM12 | exact MI2 | exact ST2 | exact SYS2 | exact ERR2 | exact V2 | exact LR2
                 | exact (vm_rel_t29U hp _ _ dJ cJ _ REL) | exact (vm_wf_t29U dJ _ WF)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
                 | (unfold d3; cbn [d_t sd_t]; symmetry; apply zt_errno_same29U)
                 | (match goal with |- ?G => idtac "U29_MC3_LEFT" G end; fail 1) ]. }
     
    apply su29_note.
    apply evt_done.
    set (h := SysState.sysm_file_digest s').
    pose proof (digest_range29U s') as HR. fold h in HR.
    replace (udecN src) with (udecZ (Z.of_N src)) by reflexivity.
    change (s"file_set src=" ++ udecZ (Z.of_N src) ++ s" size=" ++ udecZ n ++ s" h=" ++ hex16 h ++ [10])
      with (fset_lineSU (Z.of_N src) n h).
    assert (OB3 : d_out_bytes d3 = d_out_bytes dJ) by (unfold d3; destruct dJ; reflexivity).
    assert (PCJ : d_pc dJ <= d_fe dJ) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MFJ).
    assert (PC3 : d_pc d3 <= d_fe d3) by (unfold d3; destruct dJ; cbn in *; lia).
    pose proof (mf_out_bytes _ _ _ MFJ) as OBJ.
    eapply implMD_bind.
    { eapply (NOTE librep hp LR_FRAME LR_VM OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.towrite_proof_r2_proof.towrite_proof_r2
                F SPD d3 st m2 cJ FMT_fsetSU (fset_lineSU (Z.of_N src) n h)
                [PA_u (Z.of_N src); PA_lu n; PA_lu h] SU29_FMT [] frame);
        [ exact AOK
        | exact MC3
        | exact FRM2
        | rewrite FRS; lia
        | exact SPD16
        | lia
        | unfold SU_VNOTE_DEPTH; lia
        | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_TR_FRAME in AAB; lia
        | vm_compute; reflexivity
        | cbn [Pf_iface.args_static app];
          split; [apply arg_u_small29U; lia|]; split; [apply arg_lu_ok29U; lia|]; split; [apply arg_lu_ok29U; exact HR| exact I]
        | apply line_fsetSU; lia
        | vm_compute; reflexivity
        | apply fset_lineSU_len
        | apply fset_lineSU_bytes
        | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia
        | rewrite OB3; lia
        | exact FRM ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                     & MC6 & FRM6 & PR26 & MU6 & WM6).
    cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
    apply implMD_ret.
    rewrite (ret_pc_even SU29_RET_NOTE) by (unfold SU29_RET_NOTE; cbn; lia).
    eapply (su29_done _ m6 FR6 fc6).
    rewrite SU29_EXIT_depi.
    apply evt_done.
     
    destruct (band29U_post _ _ _ _ _ _ _ _ FRM6) as ((loc6 & LO6) & SV6).
    assert (PR2 : presSU F (winArmSU F) mJ m2).
    { apply (presSU_of_munch_out29U F _ _ mJ m2 MUc WM12). intros a Ha HC.
      unfold minvc_sysSU.sys_winSU. cbn [app].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. fold SPD in H1. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; lia.
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [lia|]. split.
        + intros X. apply H2. unfold plib_wSU. left.
          unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
        + split; [| exact I]. intros X. apply H2. unfold plib_wSU. right; left. unfold ralloc_static. right; left. exact X. }
    assert (PR6 : presSU F (winArmSU F) m m6).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PRJ|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR2|].
      eapply presSU_mono29U; [| exact PR26]. intros q X; left; exact X. }
    assert (Z0 : 0 <= 0) by reflexivity.
    assert (MF03 : mf (0 + 0) d d3) by exact (mf_trans 0 0 d dJ d3 MFJ (mf_t29U dJ _ PCJ) Z0 Z0).
    assert (MF6 : mf (0 + 0 + 1) d (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d true (fset_lineSU (Z.of_N src) n h) d3)).
    { pose proof (fset_lineSU_len (Z.of_N src) n h) as LL.
      eapply mf_trans; [exact MF03| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
    unfold arm_postSU. cbv beta iota.
    do 31 eexists. split; [reflexivity|].
    split; [exact FC6|].
    split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC6|].
    split; [exact SV6|].
    split; [exact LO6|].
    split; [exact PR6|].
    eapply mf_arm_frame; [exact MF6| first [ (vm_compute; discriminate) | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) ]].
  Qed.

   
  Lemma take29U : forall (F : actxSU) (d d1 : DS) (st : PState) (m m1 : mem) (c1 : vmc) (sv : list word)
      (j0 : list byte) (a80 : word) (j2 j4 : list byte) (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUc librep hp F d1 st m1 c1 -> arm_room d -> mf 0 d d1 -> frm0 fc -> length sv = 13%nat ->
    rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME) (band29U j0 a80 j2 (Z_to_bv 64 0) j4 ++ map C8 sv) ->
    presSU F (winArmSU F) m m1 ->
    implM psegsUS (fset_tail29U 0 (Some (fst (A26D.takeD SC_FILE d1))) (snd (A26D.takeD SC_FILE d1))) st
      (arm_postSU librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 0) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SU29_TAKE) fc None m1 (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_TSYS LR_ZTINV NOTE TFSET TFDIG.
    intros F d d1 st m m1 c1 sv j0 a80 j2 j4 FR fc ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 AOK MC1 ROOM MF1 FRM LSV FRM1 PR1.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_SU in ALS.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (subst SPD; unfold SU_DS_FRAME; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    change SC_FILE with 65536%N.
    destruct (proj1 (MemInvSUc_NL librep hp F d1 st m1 c1) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZB1).
    pose proof REL1 as (E1 & E2 & _).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR. pose proof BR as (R1 & R2 & R3 & R4 & R5).
    pose proof (PA_lib.u8_pre_ofA hp F d1 st m1 c1 LA1 LBL1 AOK V1 REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & U8P1 & PAYP & PAYT).
    pose proof (take_sim29U hp (ac_pay F) (ac_cfg F) 65536 d1 c1 REL1 WF1 ltac:(lia)) as (SBY & SR & SW).
    set (P := to_bytes (d_prog d1)) in *.
    unfold H_stage.take_src in SBY, SR. cbn [fst snd] in SBY, SR. change (Z.of_N 65536) with 65536 in SBY, SR.
    destruct (takeD_shape29U 65536 d1) as (tp1 & tw & TSH & TB1 & TB2 & TB3).
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF1).
    rewrite TSH in SBY, SR, SW |- *. cbn [fst snd] in SBY, SR, SW |- *.
    set (e := zslice tp1 (tp1 + tw) (d_prog d1)) in *. set (d2 := sd_pc d1 (tp1 + tw)) in *.
    assert (MF2 : mf 0 d1 d2) by (apply mf_sd_pc29U; lia).
    assert (FBI : Forall (fun b => 0 <= b < 256) e) by (apply Forall_zslice29U; exact (vw_prog _ WF1)).
     
    destruct (band29U_split _ _ _ _ _ _ _ _ FRM1) as (B0 & B1 & B2 & B3 & B4).
    apply PA_fr_lib.implM_prefix'.
    apply (su29_take0 _ SPD m1 FR fc).
    destruct (stk_split psegsUS m1 (ac_lo F) SPD (ac_sp F) ST1 ltac:(lia)) as [STL1 STH1].
    assert (PGE : mv_prog c1 = ac_pay F) by exact E1.
    assert (PLE : mv_prog_len c1 = zlength (d_prog d1)) by exact E2.
    assert (PAYU1 : u8ro psegsUS m1 (mv_prog c1) P) by (unfold u8ro; rewrite PGE; exact PAY1).
    eapply evt_cut.
    { eapply (U_take_SU_proof.U_dsl_take_SU_proof SPD (ac_sp F + SU_V_OFF) (SPD + 128) c1 P 65536 (ac_lo F)
                (Z_to_bv 64 0) m1 FR fc);
        [ exact V1 | exact PAYU1 | exact MEMI1 | exact U8P1 | lia | exact B3
        | (clear - SPD16; Z.div_mod_to_equations; lia)
        | (left; unfold SU_V_OFF; lia)
        | (right; lia)
        | (right; rewrite PGE, PLE; unfold zlength in *; lia)
        | exact STL1 | lia | (unfold SU_V_OFF; lia)
        | (rewrite PGE, PLE; unfold zlength in *; lia) ]. }
    cbv beta. intros ms' (z1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & STL2 & OC2).
    rewrite (ret_pc_even SU29_RET_TAKE) by (unfold SU29_RET_TAKE; cbn; lia).
    set (c2 := H_take.take_vmc c1 P 65536) in *.
    set (w := H_take.take_w c1 P 65536) in *.
     
    pose proof U8P1 as (WFc1 & ALc1 & VPc1 & VBc1 & PLc1 & PCFE1 & FEPL1 & PPc1 & SEPc1).
    pose proof (wf_pc c1 WFc1) as RPC1. unfold zu64 in RPC1.
    pose proof (H_u16.u16_bounds (mv_frame_end c1) P (mv_pc c1) PCFE1) as [U16R PC1R].
    change (snd (H_u16.u16_fun (mv_frame_end c1) P (mv_pc c1))) with (H_u16.u16_pc c1 P) in PC1R.
    assert (TWR : 0 <= w <= 65536 /\ (0 < w -> H_u16.u16_pc c1 P < mv_frame_end c1) /\ H_u16.u16_pc c1 P + w <= Z.max (H_u16.u16_pc c1 P) (mv_frame_end c1)).
    { unfold w, H_take.take_w. destruct (Z.ltb_spec (H_u16.u16_pc c1 P) (mv_frame_end c1)) as [LT|GE].
      - pose proof (Z.mod_pos_bound (H_u16.u16_val c1 P) (65536 + 1) ltac:(lia)) as MB830.
        first [ (clear - LT MB830; lia) | (idtac "SU29_SLOW_830"; lia) ].
      - lia. }
    destruct TWR as (TW0 & TW1 & TW2).
    assert (LENE : length (to_bytes e) = Z.to_nat w).
    { rewrite SBY, length_firstn, length_skipn. unfold P. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length.
      clear - TW0 TW1 TW2 FEPL1 PLc1 PC1R RPC1. unfold zlength, P in *.
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length in PLc1. lia. }
    rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length in LENE.
    assert (LW : Z.of_nat (length e) = w) by (rewrite LENE; lia).
    set (pt := U_take_SU.take_ptrSU c1 P) in *.
    assert (PTB : 0 < pt < 2^64 /\ (0 < w -> pt = mv_prog c1 + H_u16.u16_pc c1 P)).
    { unfold pt, U_take_SU.take_ptrSU. cbv zeta.
      destruct (Z.ltb_spec (H_u16.u16_pc c1 P) (mv_frame_end c1)) as [LT|GE].
      - split; [| intros _; reflexivity]. rewrite PGE. clear - PAYP PAYT PC1R RPC1 LT FEPL1 PLc1 PLE AH. unfold zlength in *. lia.
      - split; [unfold U_take_SU.SU_EMPTY_STR; lia|]. intros POS. exfalso. clear - POS GE TW1. lia. }
    assert (ENTS : bytes_at psegsUS m2 pt (to_bytes e)).
    { destruct (Z.eq_dec w 0) as [W0|WPOS].
      - rewrite (proj1 (length_zero_iff_nil e) ltac:(first [ (clear - LW W0; lia) | (idtac "SU29_SLOW_847"; lia) ])).
        cbn. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
      - rewrite (proj2 PTB ltac:(lia)), PGE, SBY. unfold u8ro in PB2. rewrite PGE in PB2.
        pose proof (H_stage.bytes_at_skipn m2 (ac_pay F) P (Z.to_nat (H_u16.u16_pc c1 P)) PB2) as SK1.
        replace (Z.of_nat (Nat.min (Z.to_nat (H_u16.u16_pc c1 P)) (length P))) with (H_u16.u16_pc c1 P) in SK1
          by (clear - PC1R RPC1 FEPL1 PLc1 TW1 PCFE1 WPOS TW0; unfold zlength in *; lia).
        apply H_stage.bytes_at_firstn. exact SK1. }
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; unfold SU_TR_FRAME in AAB; lia).
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO. reflexivity. }
    assert (APART : TrampSysStmt.buf_apart AddrUS.d_fabsent 32 pt w (Z_to_bv 64 SPD) (Z_to_bv 64 RATP)).
    { destruct (Z.eq_dec w 0) as [W0|WPOS]; [left; exact W0|]. right. rewrite SPDR, EA, (proj2 PTB ltac:(lia)), PGE.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - R1 R2 R3 R4 R5 IB11 IB21 IB31 PAYT TW1 TW2 FEPL1 PLc1 PLE PC1R RPC1 AL ALO ALS WPOS TW0. unfold zlength in *.
      repeat split; lia. }
     
    destruct (stk_split psegsUS m1 SPD (SPD + 128) (ac_sp F) STH1 ltac:(lia)) as [STa STbc].
    destruct (stk_split psegsUS m1 (SPD + 128) (SPD + 136) (ac_sp F) STbc ltac:(lia)) as [_ STc].
    assert (STa2 : stk psegsUS m2 SPD (SPD + 128)).
    { eapply (stk_transport_disjoint psegsUS); [exact STa| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (STc2 : stk psegsUS m2 (SPD + 136) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STc| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (STb2 : stk psegsUS m2 (SPD + 128) (SPD + 136)).
    { pose proof (stk_of_rw_cells psegsUS m2 _ _ OC2) as X. cbn [cells_size csize Nat.add] in X.
      replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) in X by lia. exact X. }
    assert (ST2F : stk psegsUS m2 (ac_lo F) (ac_sp F)).
    { refine (stk_merge psegsUS m2 (ac_lo F) SPD (ac_sp F) STL2
                (stk_merge psegsUS m2 SPD (SPD + 128) (ac_sp F) STa2
                   (stk_merge psegsUS m2 (SPD + 128) (SPD + 136) (ac_sp F) STb2 STc2 ltac:(lia)) ltac:(lia)) ltac:(lia)). }
    assert (MC2 : MemInvSUc librep hp F d2 st m2 c2).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d2 st m1 m2 _ c1 c2);
        first [ exact AOK | exact MC1 | exact MU2 | exact WM2 | exact MI2 | exact ST2F | exact V2 | exact SR | exact SW
              | reflexivity
              | (unfold d2; destruct d1; reflexivity)
              | (apply Z.eq_le_incl; symmetry; unfold d2; destruct d1; reflexivity)
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
              | (match goal with |- ?G => idtac "U29_TMC2_LEFT" G end; fail 1) ]. }
    assert (B1' : rw_cells psegsUS m2 (SPD + 80) [C8 a80]).
    { eapply (rw_cells_transport psegsUS); [exact B1| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize].
      unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (FRM2 : rw_cells psegsUS m2 SPD (band29U j0 a80 j2 (Z_to_bv 64 (Z.of_nat (length e))) j4 ++ map C8 sv)).
    { rewrite LW. eapply (band29U_move m1 m2 _ SPD j0 a80 j2 (Z_to_bv 64 0) j4 (map C8 sv)); [exact FRM1| exact MU2| exact WM2| | | | exact B1'| exact OC2].
      all: cbn [disjoint_from cells_size csize]; rewrite ?cs_mapC8_29U, ?LSV; unfold SU_V_OFF; repeat split; try exact I; lia. }
    assert (PR12 : presSU F (winArmSU F) m1 m2).
    { apply (presSU_of_munch_out29U F _ _ m1 m2 MU2 WM2). intros a Ha HC. cbn [outside].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - fold SPD in H1. clear - H1 H2 ESPD. unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ALS ESPD. unfold SU_V_OFF. repeat split; try exact I; lia.
      - clear - H1 AL ALO ALS ESPD. unfold PRELRO_LO, GLOBALS_TOP, SU_V_OFF in *. repeat split; try exact I; lia. }
     
    eapply (su29_take1 _ SPD (Z_to_bv 64 w) m2 FR fc); [exact MI2| exact OC2|].
    apply evt_done.
    rewrite <- LW.
    assert (Z0 : 0 <= 0) by reflexivity.
    eapply (join29U F d d2 st m m2 c2 sv j0 a80 j2 j4 FR fc 0%N e pt).
    all: first [ exact AOK | exact MC2 | exact ROOM | exact FRM | exact LSV | exact FRM2 | exact FBI | exact ENTS
               | exact (mf_trans 0 0 d d1 d2 MF1 MF2 Z0 Z0)
               | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans _ _ _ _ _ PR1 PR12)
               | (rewrite LW; clear - TW0; lia)
               | (clear - PTB; lia)
               | (rewrite LW; exact APART)
               | lia
               | (match goal with |- ?G => idtac "U29_TJ_LEFT" G end; fail 1) ].
  Qed.

   
  Local Open Scope dmd_scope.
  Definition hsrc_m29U (kind : Z) : MD PState bptr DslZlibS.zt DslZlibS.zobj (option (list Z)) :=
    w <- dsl_hget Lz kind ;; ret (hsrc29U w).
  Local Close Scope dmd_scope.

   
  Lemma fill29U : forall (F : actxSU) (d d1 : DS) (st : PState) (m m1 : mem) (c1 : vmc) (sv : list word)
      (j0 : list byte) (a80 : word) (j2 j4 : list byte) (FR : bvmap 5 word) (fc : bv 32)
      (ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    suactx_ok F -> MemInvSUc librep hp F d1 st m1 c1 -> arm_room d -> mf 0 d d1 -> frm0 fc -> length sv = 13%nat ->
    rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME) (band29U j0 a80 j2 (Z_to_bv 64 0) j4 ++ map C8 sv) ->
    presSU F (winArmSU F) m m1 ->
    implM psegsUS (fset_tail29U 1 (Some (fst (fill_r29U SC_FILE d1))) (snd (fill_r29U SC_FILE d1))) st
      (arm_postSU librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 1) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SU29_BND) fc None m1 (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_TSYS LR_ZTINV NOTE TFSET TFDIG.
    intros F d d1 st m m1 c1 sv j0 a80 j2 j4 FR fc ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
           x25 x26 x27 x28 x29 x30 x31 AOK MC1 ROOM MF1 FRM LSV FRM1 PR1.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_SU in ALS.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (subst SPD; unfold SU_DS_FRAME; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    assert (V8 : (ac_sp F + SU_V_OFF) mod 8 = 0) by (unfold SU_V_OFF; clear - A16; Z.div_mod_to_equations; lia).
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; unfold SU_TR_FRAME in AAB; lia).
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO. reflexivity. }
    assert (Z0 : 0 <= 0) by reflexivity.
    change SC_FILE with 65536%N. unfold fill_r29U.
    destruct (proj1 (MemInvSUc_NL librep hp F d1 st m1 c1) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZB1).
    pose proof REL1 as (E1 & E2 & _).
    pose proof (PA_lib.u8_pre_ofA hp F d1 st m1 c1 LA1 LBL1 AOK V1 REL1 WF1 CH1 HP1 IB11 IB21 IB31) as (WFC1 & U8P1 & PAYP & PAYT).
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF1).
     
    pose proof (A26_sim.bounded_sim hp (ac_pay F) (ac_cfg F) 65536 d1 c1 REL1 WF1) as (BA & BR1 & BW1 & BK1).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_model.boundedD_prstep 65536 d1) as BPS.
    destruct (A26D.boundedD 65536 d1) as [n d3] eqn:EBD. cbn [fst snd] in BA, BR1, BW1, BK1, BPS.
    cbv beta iota.
    set (P := to_bytes (d_prog d1)) in *.
    change (Z.of_N 65536) with 65536 in BA.
    assert (NB : Z.of_N n = H_u16.u16_val c1 P mod 65537).
    { rewrite BA. unfold H_bounded.bounded_val, H_bounded.cap_clamp, H_bounded.DSL_BUF_MAX. reflexivity. }
    pose proof (Z.mod_pos_bound (H_u16.u16_val c1 P) 65537 ltac:(lia)) as NMB.
    assert (NR : Z.of_N n <= 65536) by lia.
    assert (PGE : mv_prog c1 = ac_pay F) by exact E1.
    assert (PLE : mv_prog_len c1 = zlength (d_prog d1)) by exact E2.
    assert (PAYU1 : u8ro psegsUS m1 (mv_prog c1) P) by (unfold u8ro; rewrite PGE; exact PAY1).
    pose proof U8P1 as (WFc1 & ALc1 & VPc1 & VBc1 & PLc1 & PCFE1 & FEPL1 & PPc1 & SEPc1).
    set (c2 := set_pc c1 (H_u16.u16_pc c1 P)) in *.
    assert (WFc2 : vmc_wf c2) by exact (H_u16.u16_wf c1 P WFc1 PCFE1).
    pose proof BK1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (EST3 : d_steps d3 = d_steps d1) by exact (prstep_steps29U d1 d3 BPS).
     
    destruct (band29U_split _ _ _ _ _ _ _ _ FRM1) as (B0 & B1 & B2 & B3 & B4).
    destruct (stk_split psegsUS m1 (ac_lo F) SPD (ac_sp F) ST1 ltac:(lia)) as [STL1 STH1].
    apply PA_fr_lib.implM_prefix'.
    apply (su29_bnd0 _ SPD m1 FR fc).
    eapply evt_cut.
    { eapply (U_u16_SU_proof.U_dsl_bounded_SU_proof SPD (ac_sp F + SU_V_OFF) c1 P 65536 (ac_lo F) m1);
        [ exact V1 | exact PAYU1 | exact MEMI1 | exact U8P1 | lia | exact STL1 | lia | (unfold SU_V_OFF; lia)
        | (rewrite PGE, PLE; unfold zlength in *; lia) ]. }
    cbv beta. intros ms2 (z1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2 & STL2).
    rewrite (ret_pc_even SU29_RET_BND) by (unfold SU29_RET_BND; cbn; lia).
    rewrite <- BA.
    assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)).
    { refine (stk_merge psegsUS m2 (ac_lo F) SPD (ac_sp F) STL2 _ ltac:(lia)).
      eapply (stk_transport_disjoint psegsUS); [exact STH1| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (FRM2 : rw_cells psegsUS m2 SPD (band29U j0 a80 j2 (Z_to_bv 64 0) j4 ++ map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [exact FRM1| exact MU2| exact WM2|].
      rewrite cells_size_app, band29U_size, cs_mapC8_29U, LSV. cbn [disjoint_from]. unfold SU_V_OFF.
      repeat split; try exact I; lia. }
    destruct (band29U_split _ _ _ _ _ _ _ _ FRM2) as (_ & B1m2 & _ & B3m2 & _).
     
    assert (SCR : AddrUS.img_lo <= SU_SC_FILE /\ SU_SC_FILE + 65536 <= AddrUS.img_hi
                  /\ SU_SC_FILE + 65536 <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent
                  /\ (SU_SC_FILE + 65536 <= RERRNO \/ RERRNO + 4 <= SU_SC_FILE)
                  /\ (SU_SC_FILE + 65536 <= PDSL_STATICS \/ PDSL_STATICS + 88 <= SU_SC_FILE)
                  /\ PLIB_W_LO <= SU_SC_FILE /\ SU_SC_FILE + 65536 <= PLIB_W_HI)
      by (unfold SU_SC_FILE, TrampSysStmt.PLAN_TAB, RERRNO, PDSL_STATICS, PLIB_W_LO, PLIB_W_HI; lia).
    destruct (N.eqb_spec n 0) as [N0|NNZ].
    -  
      subst n. cbn [N.eqb fst snd].
      change (Z_to_bv 64 (Z.of_N 0)) with (Z_to_bv 64 0).
      eapply (su29_bnd_zero _ SPD (Z_to_bv 64 0) m2 FR fc); [exact MI2| exact B3m2|].
      intros m3 y10 C0 MU3 WM3 MI3.
      assert (B1m3 : rw_cells psegsUS m3 (SPD + 80) [C8 a80]).
      { eapply (rw_cells_transport psegsUS); [exact B1m2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        repeat split; try exact I; lia. }
      assert (FRM3 : rw_cells psegsUS m3 SPD (band29U j0 a80 j2 (Z_to_bv 64 0) j4 ++ map C8 sv)).
      { eapply (band29U_move m2 m3 _ SPD j0 a80 j2 (Z_to_bv 64 0) j4 (map C8 sv)); [exact FRM2| exact MU3| exact WM3| | | | exact B1m3| exact C0].
        all: cbn [disjoint_from cells_size csize]; rewrite ?cs_mapC8_29U, ?LSV; unfold SU_V_OFF; repeat split; try exact I; lia. }
      assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
      { eapply (stk_over_cells29U m2 m3 _ _ (SPD + 128) [C8 (Z_to_bv 64 0)]); [exact ST2| lia| cbn; lia| | exact WM3| exact C0].
        cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact MU3. }
      assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c2).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V2| exact MU3| exact WM3|].
        cbn [disjoint_from]. unfold SU_V_OFF. split; [lia| exact I]. }
      assert (WM13 : wmono psegsUS m1 m3) by exact (wmono_trans psegsUS _ _ _ WM2 WM3).
      assert (MU13 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD); (SPD + 128, SPD + 136)] m1 m3).
      { refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU2) (munch_weaken _ _ _ _ _ MU3)); sub_fp29U. }
      assert (MC3 : MemInvSUc librep hp F d3 st m3 c2).
      { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d3 st m1 m3 _ c1 c2);
          first [ exact AOK | exact MC1 | exact MU13 | exact WM13 | exact MI3 | exact ST3 | exact V3 | exact BR1 | exact BW1
                | reflexivity | exact KA | exact KH | exact KT | exact KB | exact KP | exact KC | exact KS | exact KN | exact EST3
                | exact (Z.eq_le_incl _ _ (eq_sym EST3))
                | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
                | (match goal with |- ?G => idtac "U29_F0_MC3_LEFT" G end; fail 1) ]. }
      assert (PR13 : presSU F (winArmSU F) m1 m3).
      { apply (presSU_of_munch_out29U F _ _ m1 m3 MU13 WM13). intros a Ha HC. cbn [outside].
        unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - fold SPD in H1. clear - H1 H2 ESPD. unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *.
          repeat split; try exact I; lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
          clear - Hr Q1 Q4 Q5 AL ALO ALS ESPD. unfold SU_V_OFF. repeat split; try exact I; lia.
        - clear - H1 AL ALO ALS ESPD. unfold PRELRO_LO, GLOBALS_TOP, SU_V_OFF in *. repeat split; try exact I; lia. }
      apply evt_done.
      eapply (join29U F d d3 st m m3 c2 sv j0 a80 j2 j4 FR fc 1%N [] AddrUS.d_sc_file).
      all: first [ exact AOK | exact MC3 | exact ROOM | exact FRM | exact LSV | exact FRM3
                 | exact (mf_trans 0 0 d d1 d3 MF1 (PA_model.prstep_mf _ _ BPS PC1) Z0 Z0)
                 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans _ _ _ _ _ PR1 PR13)
                 | apply Forall_nil
                 | (left; reflexivity)
                 | (unfold to_bytes; cbn [map]; apply bytes_at_nil; lia)
                 | (cbn [length Z.of_nat]; lia)
                 | lia
                 | (match goal with |- ?G => idtac "U29_F0_LEFT" G end; fail 1) ].
    -  
      cbv beta iota.
      pose proof (fillD_sim29U hp (ac_pay F) (ac_cfg F) n d3 c2 BR1 BW1) as (FB & FBY & FLEN & FRL & FW & FK & FPS).
      destruct (A26D.fillD n d3) as [p dJ] eqn:EFD. cbn [fst snd] in FB, FBY, FLEN, FRL, FW, FK, FPS |- *.
      set (k := N.to_nat n) in *.
      assert (ZK : Z.of_nat k = Z.of_N n) by (unfold k; lia).
      assert (NLE : (k <= 65536)%nat)
        by (apply Nat2Z.inj_le; rewrite ZK; change (Z.of_nat 65536) with 65536; exact NR).
      assert (ZTK : Z.to_nat (Z.of_N n) = k) by (rewrite <- ZK; apply Nat2Z.id).
      eapply (su29_bnd_fill _ SPD (Z.of_N n) _ m2 FR fc); [lia| exact MI2| exact B3m2|].
      intros m3 C3 MU3 WM3 MI3.
      assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F)).
      { eapply (stk_over_cells29U m2 m3 _ _ (SPD + 128) [C8 (Z_to_bv 64 (Z.of_N n))]); [exact ST2| lia| cbn; lia| | exact WM3| exact C3].
        cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact MU3. }
      assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c2).
      { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V2| exact MU3| exact WM3|].
        cbn [disjoint_from]. unfold SU_V_OFF. split; [lia| exact I]. }
      assert (B1m3 : rw_cells psegsUS m3 (SPD + 80) [C8 a80]).
      { eapply (rw_cells_transport psegsUS); [exact B1m2| exact MU3| exact WM3|]. cbn [disjoint_from cells_size csize].
        repeat split; try exact I; lia. }
      assert (FRM3 : rw_cells psegsUS m3 SPD (band29U j0 a80 j2 (Z_to_bv 64 (Z.of_N n)) j4 ++ map C8 sv)).
      { eapply (band29U_move m2 m3 _ SPD j0 a80 j2 (Z_to_bv 64 0) j4 (map C8 sv)); [exact FRM2| exact MU3| exact WM3| | | | exact B1m3| exact C3].
        all: cbn [disjoint_from cells_size csize]; rewrite ?cs_mapC8_29U, ?LSV; unfold SU_V_OFF; repeat split; try exact I; lia. }
      assert (WM13 : wmono psegsUS m1 m3) by exact (wmono_trans psegsUS _ _ _ WM2 WM3).
      assert (MU13 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD); (SPD + 128, SPD + 136)] m1 m3).
      { refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU2) (munch_weaken _ _ _ _ _ MU3)); sub_fp29U. }
       
      destruct SB1 as (SBio & (fb & SF1) & SBas & SBsw).
      pose proof (rw_cells_split_CB psegsUS m1 SU_SC_FILE [] 65536 fb [] [k; (65536 - k)%nat]
                    SF1 ltac:(cbn [sum_nat]; rewrite ?Nat.add_0_r, (Nat.add_comm k); apply Nat.sub_add; exact NLE)) as SFS.
      cbn [mk_CB_cells app] in SFS.
      lazymatch type of SFS with rw_cells _ _ _ (Cells.CB _ ?b0' :: Cells.CB _ ?b1' :: _) =>
        set (jL := b0') in SFS; set (jR := b1') in SFS end.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SFS) as [SFL SFR]. cbn [cells_size csize Nat.add] in SFR. clear SFS.
      rewrite Nat.add_0_r in SFR.
      assert (SFL3 : rw_cells psegsUS m3 SU_SC_FILE [Cells.CB k jL]).
      { eapply (rw_cells_transport psegsUS); [exact SFL| exact MU13| exact WM13|].
        cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, ZK. unfold SU_SC_FILE, SU_V_OFF in *.
        repeat split; try exact I; lia. }
      assert (SFR3 : rw_cells psegsUS m3 (SU_SC_FILE + Z.of_nat k) [Cells.CB (65536 - k) jR]).
      { eapply (rw_cells_transport psegsUS); [exact SFR| exact MU13| exact WM13|].
        cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_sub by exact NLE. rewrite ZK.
        change (Z.of_nat 65536) with 65536. unfold SU_SC_FILE, SU_V_OFF in *. repeat split; try exact I; lia. }
       
      eapply evt_cut.
      { eapply (U_fill_SU_proof.U_dsl_fill_SU_proof (ac_sp F + SU_V_OFF) c2 AddrUS.d_sc_file (Z.of_N n) jL m3 FR fc);
          [ exact V3 | exact WFc2 | exact V8 | (unfold SU_V_OFF; lia) | (unfold VSIZE, SU_V_OFF, SU_TR_FRAME in *; lia)
          | (rewrite ZTK; exact SFL3)
          | lia | lia | (left; unfold SU_V_OFF; lia) | exact MI3 ]. }
      cbv beta. intros ms4 (y5 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m4 & -> & MU4 & WM4 & MI4 & V4 & RW4).
      rewrite (ret_pc_even SU29_RET_FILL) by (unfold SU29_RET_FILL; cbn; lia).
      apply su29_fill_ret.
      apply evt_done.
      rewrite ZTK in V4, RW4. rewrite <- FB in RW4.
      set (cF := VmCells.set_rng c2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fb_last k (mv_rng c2))) in *.
      assert (WM14 : wmono psegsUS m1 m4) by exact (wmono_trans psegsUS _ _ _ WM13 WM4).
      assert (MUf : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD); (SPD + 128, SPD + 136);
                           (ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176); (SU_SC_FILE, SU_SC_FILE + 65536)] m1 m4).
      { refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU13) (munch_weaken _ _ _ _ _ MU4)); sub_fp29U. }
      assert (MUc : munch ([(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD - 32, SPD); (SPD + 128, SPD + 136);
                            (ac_sp F + SU_V_OFF + 168, ac_sp F + SU_V_OFF + 176)] ++ sys_winFU29) m1 m4).
      { refine (munch_weaken _ _ _ _ _ MUf). sub_fp29U. }
       
      assert (KJ : PA_model.dkeep d1 dJ) by exact (PA_model.dkeep_trans _ _ _ BK1 FK).
      pose proof KJ as (JP & JC & JFE & JH & JT & JA & JB & JS & JN & JOB & JOW & JDG & JTE).
      assert (PSJ : PA_model.prstep d1 dJ) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.A26_model.prstep_trans _ _ _ BPS FPS).
      assert (ESTJ : d_steps dJ = d_steps d1) by exact (prstep_steps29U d1 dJ PSJ).
      assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
      { eapply (stk_transport_disjoint psegsUS); [exact ST3| exact MU4| exact WM4|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fillW. cbn [disjoint_from]. unfold SU_V_OFF.
        repeat split; try exact I; lia. }
      assert (SYS4 : TrampSysStmtSU.sys_cells m4 (DslZlibS.zt_sys (d_t d1))).
      { eapply sys_cells_far29U; [exact SYS1| exact MUf| exact WM14|].
        intros A n0 HA HB. cbn [disjoint_from]. clear - HA HB AL ALO ALS ESPD.
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_SC_FILE, SU_V_OFF in *.
        repeat split; try exact I; lia. }
      assert (ERR4 : rw_cells psegsUS m4 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d1)))]).
      { eapply (rw_cells_transport psegsUS); [exact ERR1| exact MUf| exact WM14|].
        cbn [disjoint_from cells_size csize]. clear - AL ALO ALS ESPD. unfold SU_SC_FILE, SU_V_OFF in *. unfold RERRNO in *.
        repeat split; try exact I; lia. }
      assert (SFR4 : rw_cells psegsUS m4 (SU_SC_FILE + Z.of_nat k) [Cells.CB (65536 - k) jR]).
      { eapply (rw_cells_transport psegsUS); [exact SFR3| exact MU4| exact WM4|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fillW.
        cbn [disjoint_from cells_size csize]. rewrite Nat.add_0_r, Nat2Z.inj_sub by exact NLE. rewrite ZK.
        change (Z.of_nat 65536) with 65536. unfold SU_SC_FILE, SU_V_OFF in *. repeat split; try exact I; lia. }
      assert (SBF4 : exists fb', rw_cells psegsUS m4 SU_SC_FILE [Cells.CB 65536 fb']).
      { assert (X : rw_cells psegsUS m4 SU_SC_FILE ([Cells.CB k (to_bytes p)] ++ [Cells.CB (65536 - k) jR])).
        { apply (proj2 (rw_cells_app psegsUS _ _ _ _)). split; [exact RW4|]. cbn [cells_size csize]. rewrite Nat.add_0_r.
          exact SFR4. }
        pose proof (rw_cells_merge psegsUS m4 SU_SC_FILE [] ([Cells.CB k (to_bytes p)] ++ [Cells.CB (65536 - k) jR]) []
                      (ltac:(rewrite app_nil_r; exact X))) as Y.
        cbn [app] in Y.
        replace (cells_size [Cells.CB k (to_bytes p); Cells.CB (65536 - k) jR]) with 65536%nat in Y
          by (cbn [cells_size csize]; rewrite ?Nat.add_0_r, (Nat.add_comm k), Nat.sub_add by exact NLE; reflexivity).
        eexists. exact Y. }
      assert (LR4 : librep m4 dJ (pws cF) LA1 LBL1).
      { assert (ZER : - 2 ^ 31 <= DslZlibS.zt_errno (d_t d1) < 2 ^ 31)
          by (destruct (LR_ZTINV _ _ _ _ _ LR1) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER); exact ZER).
        apply (LR_TSYS m1 m4 d1 dJ (pws c1) LA1 LBL1 (DslZlibS.zt_sys (d_t d1)) (DslZlibS.zt_errno (d_t d1)) LR1);
          first [ exact JH | exact JB | exact JA | exact ZER | (rewrite JT; symmetry; apply zt_same29U) | idtac ].
        intros a Ha. apply MUf.
        assert (AR : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5).
            clear - Hr R1 R4 R5 AL. lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
            clear - Hr R1 R4 R5 AL. lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
        cbn [outside]. destruct AR as [[A1 A2]|A3].
        - clear - A1 A2 AL ALO ALS ESPD. unfold SU_SC_FILE, SU_V_OFF in *. repeat split; try exact I; lia.
        - clear - A3 AL ALO ALS ESPD. unfold SU_SC_FILE, SU_V_OFF, PDSL_STATICS in *. repeat split; try exact I; lia. }
      assert (MC4 : MemInvSUc librep hp F dJ st m4 cF).
      { eapply (minvc_sysFU29 librep hp F d1 dJ st m1 m4 _ c1 cF LA1 LBL1 (DslZlibS.zt_sys (d_t d1))
                  (DslZlibS.zt_errno (d_t d1)) AOK NL1).
        all: first [ exact MUc | exact WM14 | exact MI4 | exact ST4 | exact SYS4 | exact ERR4 | exact SBF4 | exact V4 | exact LR4
                   | exact FRL | exact FW | reflexivity
                   | exact JA | exact JH | exact JB | exact JP | exact JC | exact JS | exact JN | exact ESTJ
                   | (rewrite JT; symmetry; apply zt_same29U)
                   | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
                   | (match goal with |- ?G => idtac "U29_F1_MC4_LEFT" G end; fail 1) ]. }
      assert (PR14 : presSU F (winArmSU F) m1 m4).
      { apply (presSU_of_munch_out29U F _ _ m1 m4 MUf WM14). intros a Ha HC. cbn [outside].
        unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
        - fold SPD in H1. clear - H1 H2 ESPD AL ALO ALS SCR.
          unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *. unfold SU_SC_FILE in *.
          repeat split; try exact I; lia.
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
          clear - Hr Q1 Q4 Q5 AL ALO ALS ESPD SCR. unfold SU_V_OFF, SU_SC_FILE in *. repeat split; try exact I; lia.
        - clear - H1 H2 AL ALO ALS ESPD SCR. unfold PRELRO_LO, GLOBALS_TOP, SU_V_OFF in *.
          repeat split; try exact I;
            first [ lia
                  | (intros X; apply H2; unfold plib_wSU; left; unfold SU_SC_FILE in *; lia)
                  | (match goal with |- ?G => idtac "U29_PR14_LEFT" G end; fail 1) ]. }
       
      assert (FRM4 : rw_cells psegsUS m4 SPD (band29U j0 a80 j2 (Z_to_bv 64 (Z.of_N n)) j4 ++ map C8 sv)).
      { eapply (rw_cells_transport psegsUS); [exact FRM3| exact MU4| exact WM4|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.H_fill.fillW.
        rewrite cells_size_app, band29U_size, cs_mapC8_29U, LSV. cbn [disjoint_from]. unfold SU_V_OFF.
        repeat split; try exact I; lia. }
      assert (LP : Z.of_nat (length p) = Z.of_N n) by (rewrite FLEN; exact ZK).
      assert (BAT4 : bytes_at psegsUS m4 AddrUS.d_sc_file (to_bytes p)).
      { pose proof (rw_cells_bytes_at psegsUS m4 AddrUS.d_sc_file _ RW4) as X. cbn [cells_bytes cbytes] in X.
        rewrite app_nil_r in X. exact X. }
      assert (APART : TrampSysStmt.buf_apart AddrUS.d_fabsent 32 AddrUS.d_sc_file (Z.of_nat (length p)) (Z_to_bv 64 SPD)
                        (Z_to_bv 64 RATP)).
      { right. rewrite SPDR, EA, LP. unfold SU_SC_FILE in SCR.
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *. repeat split; lia. }
      assert (MFJ : mf 0 d dJ) by exact (mf_trans 0 0 d d1 dJ MF1 (PA_model.prstep_mf _ _ PSJ PC1) Z0 Z0).
      replace (Z_to_bv 64 (Z.of_N n)) with (Z_to_bv 64 (Z.of_nat (length p))) in FRM4 |- * by (rewrite LP; reflexivity).
      eapply (join29U F d dJ st m m4 cF sv j0 a80 j2 j4 FR fc 1%N p AddrUS.d_sc_file).
      all: first [ exact AOK | exact MC4 | exact ROOM | exact MFJ | exact FRM | exact LSV | exact FRM4 | exact FBY | exact BAT4
                 | exact APART
                 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans _ _ _ _ _ PR1 PR14)
                 | (rewrite LP; lia)
                 | lia
                 | (match goal with |- ?G => idtac "U29_F1_LEFT" G end; fail 1) ].
  Qed.

  

  Lemma hget29U : forall (F : actxSU) (d d1 : DS) (st : PState) (m m1 : mem) (c1 : vmc) (sv : list word)
      (j0 : list byte) (a80 : word) (j2 j4 : list byte) (FR : bvmap 5 word) (fc : bv 32) (src : N) (kind : Z)
      (ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    (src = 2%N /\ kind = K_RAW) \/ (src = 3%N /\ kind = K_ZBUF) ->
    suactx_ok F -> MemInvSUc librep hp F d1 st m1 c1 -> dinv d1 -> arm_room d -> mf 0 d d1 -> frm0 fc -> length sv = 13%nat ->
    rw_cells psegsUS m1 (ac_sp F - SU_DS_FRAME) (band29U j0 a80 j2 (Z_to_bv 64 0) j4 ++ map C8 sv) ->
    presSU F (winArmSU F) m m1 ->
    implM psegsUS (bindD (hsrc_m29U kind) (fset_tail29U src) d1) st
      (arm_postSU librep hp F 29%N d m sv (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP))
      (MS (mkR ra (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) t0 t1 t2
               (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 (Z.of_N src)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 SU29_HGET) fc None m1 (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_BYTES LR_TSYS LR_ZTINV NOTE TFSET TFDIG HGETN.
    intros F d d1 st m m1 c1 sv j0 a80 j2 j4 FR fc src kind ra t0 t1 t2 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
           x23 x24 x25 x26 x27 x28 x29 x30 x31 KS AOK MC1 DI1 ROOM MF1 FRM LSV FRM1 PR1.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold ARM_STACK_SU in ALS.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (subst SPD; unfold SU_DS_FRAME; lia).
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; unfold SU_TR_FRAME in AAB; lia).
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO. reflexivity. }
    assert (Z0 : 0 <= 0) by reflexivity.
    assert (SRC4 : (src < 4)%N) by (destruct KS as [[-> _]|[-> _]]; lia).
    assert (PC1 : d_pc d1 <= d_fe d1) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_model.mf_pcfe _ _ _ MF1).
    destruct (proj1 (MemInvSUc_NL librep hp F d1 st m1 c1) MC1) as (LA1 & LBL1 & NL1 & LR1).
    pose proof NL1 as (V1 & REL1 & WF1 & CH1 & SCR1 & HP1 & CB1 & AEF1 & SO1 & PAY1 & CFG1 & IB11 & IB21 & IB31
                       & ERR1 & UP1 & UR1 & SYS1 & SB1 & MEMI1 & ST1 & AUX1 & GZB1).
    destruct (band29U_split _ _ _ _ _ _ _ _ FRM1) as (B0 & B1 & B2 & B3 & B4).
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su29_hget0 _ SPD (Z.of_N src) a80 m1 FR fc);
      [ (destruct KS as [[-> _]|[-> _]]; [left| right]; reflexivity) | exact MEMI1 | exact B1 |].
    intros m2 C0 MU2 WM2 MI2.
    assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cells29U m1 m2 _ _ (SPD + 80) [C8 (Z_to_bv 64 0)]); [exact ST1| lia| cbn; lia| | exact WM2| exact C0].
      cbn [cells_size csize]. replace (SPD + 80 + Z.of_nat 8) with (SPD + 88) by lia. exact MU2. }
    assert (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) c1).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V1| exact MU2| exact WM2|].
      cbn [disjoint_from]. unfold SU_V_OFF. split; [lia| exact I]. }
    assert (MC2 : MemInvSUc librep hp F d1 st m2 c1).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d1 d1 st m1 m2 [(SPD + 80, SPD + 88)] c1 c1);
        try reflexivity;
        first [ exact AOK| exact MC1| exact MU2| exact WM2| exact MI2| exact ST2| exact V2| exact REL1| exact WF1 | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
              | (match goal with |- ?G => idtac "U29_H_MC2_LEFT" G end; fail 1) ]. }
    assert (PR12 : presSU F (winArmSU F) m1 m2).
    { apply (presSU_of_munch_out29U F _ _ m1 m2 MU2 WM2). intros a Ha HC. cbn [outside].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - fold SPD in H1. clear - H1 H2 ESPD. unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ALS ESPD. repeat split; try exact I; lia.
      - clear - H1 AL ALO ALS ESPD. unfold PRELRO_LO, GLOBALS_TOP in *. repeat split; try exact I; lia. }
    replace (Z_to_bv 64 (if Z.of_N src =? 2 then 1 else 2)) with (Z_to_bv 64 kind)
      by (destruct KS as [[-> ->]|[-> ->]]; reflexivity).
    apply evt_done.
     
    unfold hsrc_m29U. apply implM_bind_ret29U.
    eapply implMD_mono.
    { eapply (HGETN gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_FRAME LR_VM LR_KINDS LR_HP_NZ F d1 st m2 c1 kind
                SPD (SPD + 80) (Z_to_bv 64 0));
        first [ exact AOK | exact MC2 | exact C0
              | (destruct KS as [[_ ->]|[_ ->]]; cbn; tauto)
              | (clear - SPD16; Z.div_mod_to_equations; lia)
              | (unfold SU_DS_FRAME, SU_DS_SAVES_OFF in *; lia)
              | (match goal with |- ?G => idtac "U29_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros [w d2'] st3 ms3 PO.
    destruct PO as (y1 & y11 & y12 & y13 & y14 & y15 & m3 & -> & -> & ED & MC3 & A0R & FOUND & MU3 & WM3 & PR3).
    cbn [fst snd] in ED, MC3, A0R, FOUND |- *. subst d2'.
    rewrite (ret_pc_even SU29_RET_HGET) by (unfold SU29_RET_HGET; cbn; lia).
    try unfold wz in *.
    set (pc2 := if d_pc d1 <? d_fe d1 then d_pc d1 + 1 else d_pc d1) in *.
    assert (PCB : d_pc d1 <= pc2 <= d_fe d1) by (unfold pc2; destruct (Z.ltb_spec (d_pc d1) (d_fe d1)); lia).
    set (d2 := sd_pc d1 pc2) in *. set (c2 := set_pc c1 pc2) in *.
    assert (MF2 : mf 0 d d2) by exact (mf_trans 0 0 d d1 d2 MF1 (mf_sd_pc29U d1 _ PCB) Z0 Z0).
     
    assert (WM13 : wmono psegsUS m1 m3) by exact (wmono_trans psegsUS _ _ _ WM2 WM3).
    eassert (MU13 : munch _ m1 m3).
    { eapply munch_trans; [eapply munch_weaken; [| exact MU2]| exact MU3]. sub_fp29U. }
    assert (B0' : rw_cells psegsUS m3 SPD [CB 80 j0]).
    { eapply (rw_cells_transport psegsUS); [exact B0| exact MU13| exact WM13|].
      cbn [disjoint_from cells_size csize]. unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (B2' : rw_cells psegsUS m3 (SPD + 88) [CB 40 j2]).
    { eapply (rw_cells_transport psegsUS); [exact B2| exact MU13| exact WM13|].
      cbn [disjoint_from cells_size csize]. unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (B3' : rw_cells psegsUS m3 (SPD + 128) [C8 (Z_to_bv 64 0)]).
    { eapply (rw_cells_transport psegsUS); [exact B3| exact MU13| exact WM13|].
      cbn [disjoint_from cells_size csize]. unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (B4' : rw_cells psegsUS m3 (SPD + 136) (CB 112 j4 :: map C8 sv)).
    { eapply (rw_cells_transport psegsUS); [exact B4| exact MU13| exact WM13|].
      cbn [disjoint_from cells_size csize]. rewrite ?cs_mapC8_29U, ?LSV. unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (BAND3 : forall w8, rw_cells psegsUS m3 (SPD + 80) [C8 w8] ->
                     rw_cells psegsUS m3 SPD (band29U j0 w8 j2 (Z_to_bv 64 0) j4 ++ map C8 sv)).
    { intros w8 U. apply band29U_join; [exact B0'| exact U| exact B2'| exact B3'| exact B4']. }
    assert (PR03 : presSU F (winArmSU F) m m3).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR1|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans; [exact PR12| exact PR3]. }
    destruct w as [[slot e]|].
    2: {  
      unfold fset_tail29U, hsrc29U. cbv iota. apply implMD_ret.
      apply su29_hget_null. apply evt_done.
      destruct (band29U_post _ _ _ _ _ _ _ _ (BAND3 _ FOUND)) as ((loc3 & LO3) & SV3).
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|].
      split; [eexists; exact MC3|]. split; [exact SV3|]. split; [exact LO3|]. split; [exact PR03|].
      eapply mf_arm_frame; [exact MF2| first [ (vm_compute; discriminate) | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) ]]. }
     
    destruct FOUND as (SL & EE & HK & HPN & HPV & P0 & U3).
    set (pv := nthN slot (pws c1) 0) in *.
    destruct (proj1 (MemInvSUc_NL librep hp F d2 st m3 c2) MC3) as (LA3 & LBL3 & NL3 & LR3).
    pose proof NL3 as (V3 & REL3 & WF3 & CH3 & SCR3 & HP3 & CB3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33
                       & ERR3 & UP3 & UR3 & SYS3 & SB3 & MEMI3 & ST3 & AUX3 & GZB3).
    assert (EH2 : d_h d2 = d_h d1) by (unfold d2; destruct d1; reflexivity).
    destruct (LR_KINDS m3 d2 (pws c2) LA3 LBL3 LR3) as (KE & KG & KFD).
    assert (EIN : In e (d_h d1)).
    { rewrite EE, nthN_nth. apply nth_In. rewrite <- EH2, (vw_h_len _ WF3). lia. }
    pose proof (KE e ltac:(rewrite EH2; exact EIN)) as (_ & _ & _ & _ & KRAW & KZBUF & _ & _).
    assert (OB : exists o bs, h_p e = Some o /\ (o = ZO_raw bs \/ o = ZO_zbuf bs)).
    { destruct KS as [[_ ->]|[_ ->]].
      - destruct (proj1 KRAW HK) as (bs & HPE). exists (ZO_raw bs), bs. split; [exact HPE| left; reflexivity].
      - destruct (proj1 KZBUF HK) as (bs & HPE). exists (ZO_zbuf bs), bs. split; [exact HPE| right; reflexivity]. }
    destruct OB as (o & bs & HPE & OBS).
    assert (HPE2 : h_p (nthN slot (d_h d2) h_empty) = Some o) by (rewrite EH2, <- EE; exact HPE).
    destruct (LR_BYTES m3 d2 (pws c2) LA3 LBL3 slot o bs LR3 SL HPE2 OBS) as (HN & BAT & (p0 & A & t & INA & PVA & LTt)).
    rewrite EH2, <- EE in HN.
    change (nthN slot (pws c2) 0) with pv in BAT, PVA.
    assert (BYB : Forall (fun b => 0 <= b < 256) bs).
    { pose proof (proj1 (Forall_forall _ _) (di_bytes d1 DI1) e EIN) as HB.
      apply HB. destruct OBS as [<- | <-]; [left| right]; exact HPE. }
    assert (TB : 16 <= t <= 16 + 65536)
      by exact (arena_chain_size29U m3 _ _ LA3 p0 A t CH3 (PA_fr_lib.In_lib_arena _ _ INA)).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP3
                  ltac:(apply in_or_app; right; apply in_or_app; left; exact (PA_fr_lib.In_lib_arena _ _ INA)))
      as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    assert (ZOB : DslZlibS.zobj_bytes o = bs) by (destruct OBS as [-> | ->]; reflexivity).
     
    unfold hsrc29U. cbv iota. rewrite HPE. cbv iota. rewrite HN, ZOB, ltakeN_zlen29U.
     
    apply PA_fr_lib.implM_prefix'.
    eapply (su29_hget_ok _ SPD pv (Z_to_bv 64 (h_n e)) (Z_to_bv 64 0) m3 FR fc); [lia| exact MEMI3| exact U3| exact B3'|].
    intros m4 C4 MU4 WM4 MI4.
    apply evt_done.
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cells29U m3 m4 _ _ (SPD + 128) [C8 (Z_to_bv 64 (h_n e))]); [exact ST3| lia| cbn; lia| | exact WM4| exact C4].
      cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact MU4. }
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V3| exact MU4| exact WM4|].
      cbn [disjoint_from]. unfold SU_V_OFF. split; [lia| exact I]. }
    assert (MC4 : MemInvSUc librep hp F d2 st m4 c2).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d2 st m3 m4 [(SPD + 128, SPD + 136)] c2 c2);
        try reflexivity;
        first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact ST4| exact V4| exact REL3| exact WF3 | apply Z.le_refl
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
              | (match goal with |- ?G => idtac "U29_H_MC4_LEFT" G end; fail 1) ]. }
    assert (U4 : rw_cells psegsUS m4 (SPD + 80) [C8 (Z_to_bv 64 (h_n e))]).
    { eapply (rw_cells_transport psegsUS); [exact U3| exact MU4| exact WM4|]. cbn [disjoint_from cells_size csize].
      repeat split; try exact I; lia. }
    assert (FRM4 : rw_cells psegsUS m4 SPD (band29U j0 (Z_to_bv 64 (h_n e)) j2 (Z_to_bv 64 (h_n e)) j4 ++ map C8 sv)).
    { eapply (band29U_move m3 m4 _ SPD j0 _ j2 (Z_to_bv 64 0) j4 (map C8 sv)); [exact (BAND3 _ U3)| exact MU4| exact WM4| | | | exact U4| exact C4].
      all: cbn [disjoint_from cells_size csize]; rewrite ?cs_mapC8_29U, ?LSV; unfold SU_V_OFF; repeat split; try exact I; lia. }
    assert (PR34 : presSU F (winArmSU F) m3 m4).
    { apply (presSU_of_munch_out29U F _ _ m3 m4 MU4 WM4). intros a Ha HC. cbn [outside].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - fold SPD in H1. clear - H1 H2 ESPD. unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP1 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        clear - Hr R1 R4 R5 AL ALO ALS ESPD. repeat split; try exact I; lia.
      - clear - H1 AL ALO ALS ESPD. unfold PRELRO_LO, GLOBALS_TOP in *. repeat split; try exact I; lia. }
    assert (BAT4 : bytes_at psegsUS m4 pv (to_bytes bs)).
    { eapply bytes_at_transport; [exact BAT| exact MU4|].
      rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.to_bytes_length. cbn [disjoint_from].
      clear - PVA LTt TB Q1 Q4 AL ALO ALS ESPD. unfold zlength in *. repeat split; try exact I; lia. }
    assert (APART : TrampSysStmt.buf_apart AddrUS.d_fabsent 32 pv (Z.of_nat (length bs)) (Z_to_bv 64 SPD) (Z_to_bv 64 RATP)).
    { right. rewrite SPDR, EA. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      clear - Q1 Q2 Q3 Q4 Q5 LTt TB AL ALO ALS PVA. unfold zlength in *. repeat split; lia. }
    replace (Z_to_bv 64 (h_n e)) with (Z_to_bv 64 (Z.of_nat (length bs))) in FRM4 |- * by (rewrite HN; reflexivity).
    eapply (join29U F d d2 st m m4 c2 sv j0 (Z_to_bv 64 (Z.of_nat (length bs))) j2 j4 FR fc src bs pv).
    all: first [ exact AOK | exact MC4 | exact ROOM | exact MF2 | exact FRM | exact LSV | exact FRM4
               | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.PA_fr_lib.presSU_trans _ _ _ _ _ PR03 PR34)
               | exact SRC4 | exact BYB | exact BAT4 | exact APART
               | (clear - HN LTt TB; unfold zlength in *; lia)
               | (clear - P0 A0R; lia)
               | (match goal with |- ?G => idtac "U29_HJ_LEFT" G end; fail 1) ].
  Qed.

   
  Theorem su29_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 29%N.
  Proof using LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_BYTES LR_TSYS LR_ZTINV NOTE TFSET TFDIG HGETN Z29S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_SU in ALS.
    pose proof ROOM as (RM1 & RM2 & RM3).
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((29 =? 27)%N) with false. change ((28 <=? 29)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z29S. unfold SysArmsS.op_file_set.
    rewrite <- SU29_ENTRY_arm. unfold wz in *.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD : SPD + 352 = ac_sp F) by (subst SPD; unfold SU_DS_FRAME; lia).
    destruct (proj1 (MemInvSUc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CBK & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (PA_lib.u8_pre_ofA hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & U8P & PAYP0 & PAYT0).
     
    pose proof (rw_cells_split_CB psegsUS m SPD [] 248 loc [] [80%nat; 8%nat; 40%nat; 8%nat; 112%nat] LOC ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    first [ lazymatch type of LS with rw_cells _ _ _ (Cells.CB _ ?x0 :: Cells.CB _ ?x1 :: Cells.CB _ ?x2 :: Cells.CB _ ?x3 :: Cells.CB _ ?x4 :: _) =>
              set (j0 := x0) in LS; set (j1 := x1) in LS; set (j2 := x2) in LS; set (j3 := x3) in LS; set (j4 := x4) in LS end
          | (let T := type of LS in idtac "U29_LS" T; fail 1) ].
    pose proof (F_printf_core_common.cb8_c8_in m SPD [CB 80 j0] [CB 40 j2; CB 8 j3; CB 112 j4] j1 LS) as LS1.
    pose proof (F_printf_core_common.cb8_c8_in m SPD [CB 80 j0; C8 (le_bytes_to_word j1); CB 40 j2] [CB 112 j4] j3 LS1) as LS2.
    cbn [app] in LS2.
    pose proof (band29U_of m SPD j0 _ j2 _ j4 sv LS2 SV) as FRM0.
    destruct (band29U_split _ _ _ _ _ _ _ _ FRM0) as (B0 & B1 & B2 & B3 & B4).
     
    eapply (PA_lib.implMD_run_bind _ (A26D.choiceD 4)); [intros st0; apply A26D.dsl_choice_run|].
    destruct (u8D_shape29U d) as (pc1 & EPC1 & BPC1).
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (UA & UR1 & UW1 & UK1).
    destruct (A26D.u8D d) as [b0 d1] eqn:EU. cbn [fst snd] in UA, UR1, UW1, UK1, EPC1. subst d1.
    assert (CH1 : A26D.choiceD 4 d = ((Z.to_N b0 mod 4)%N, sd_pc d pc1)) by (unfold A26D.choiceD; rewrite EU; reflexivity).
    rewrite CH1. cbn [fst snd].
    destruct BPC1 as [BP1 BP2]. specialize (BP2 RM1).
    assert (PCB : d_op_off d <= pc1 <= d_fe d) by (pose proof (vw_cur _ WF) as CUR; lia).
     
    apply PA_fr_lib.implM_prefix'.
    apply (su29_s0 _ SPD m FR fc).
    eapply evt_cut.
    { apply (U_u8.dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact U8P]. }
    cbv beta. intros ms1 (y11 & y12 & y13 & m1 & -> & MU1 & WM1 & MI1 & V1 & PB1).
    rewrite (ret_pc_even SU29_RET_U8) by (unfold SU29_RET_U8; cbn; lia).
    pose proof (U_u8.u8_val_range c (to_bytes (d_prog d))) as BR0. rewrite <- UA in BR0. rewrite <- UA.
     
    assert (B3' : rw_cells psegsUS m1 (SPD + 128) [C8 (le_bytes_to_word j3)]).
    { eapply (rw_cells_transport psegsUS); [exact B3| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize].
      unfold SU_V_OFF. repeat split; try exact I; lia. }
    eapply (su29_s1 _ SPD b0 _ m1 FR fc); [exact BR0| exact MI1| exact B3'|].
    intros m2 C0 MUs WMs MI2.
    pose proof (wmono_trans psegsUS _ _ _ WM1 WMs) as WM12.
    assert (MU12 : munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24); (SPD + 128, SPD + 136)] m m2).
    { refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU1) (munch_weaken _ _ _ _ _ MUs)).
      - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & _). split; [exact X1| exact I].
      - intros x Hx. cbn [outside] in Hx |- *. destruct Hx as (X1 & X2 & _). split; [exact X2| exact I]. }
    assert (ST1 : stk psegsUS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU1| exact WM1| cbn; unfold SU_V_OFF; split; [lia| exact I]]. }
    assert (ST2 : stk psegsUS m2 (ac_lo F) (ac_sp F)).
    { eapply (stk_over_cells29U m1 m2 _ _ (SPD + 128) [C8 (Z_to_bv 64 0)]); [exact ST1| lia| cbn; lia| | exact WMs| exact C0].
      cbn [cells_size csize]. replace (SPD + 128 + Z.of_nat 8) with (SPD + 136) by lia. exact MUs. }
    assert (V2 : VAT psegsUS m2 (ac_sp F + SU_V_OFF) (set_pc c (u8_pc c))).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V1| exact MUs| exact WMs|].
      cbn [disjoint_from]. unfold SU_V_OFF. split; [lia| exact I]. }
    pose proof UK1 as (KP & KC & KFE & KH & KT & KA & KB & KS & KN & KOB & KOW & KDG & KTE).
    assert (MC2 : MemInvSUc librep hp F (sd_pc d pc1) st m2 (set_pc c (u8_pc c))).
    { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (sd_pc d pc1) st m m2 _ c (set_pc c (u8_pc c)));
        first [ exact AOK| exact MC| exact MU12| exact WM12| exact MI2| exact ST2| exact V2| exact UR1| exact UW1
              | reflexivity | exact KP | exact KC | exact KH | exact KT | exact KA | exact KB | exact KS | exact KN
              | (apply d_steps_sd_pc29U)
              | (apply Z.eq_le_incl; symmetry; apply d_steps_sd_pc29U)
              | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF; lia)
              | (match goal with |- ?G => idtac "U29_CMC2_LEFT" G end; fail 1) ]. }
    assert (B1' : rw_cells psegsUS m2 (SPD + 80) [C8 (le_bytes_to_word j1)]).
    { eapply (rw_cells_transport psegsUS); [exact B1| exact MU12| exact WM12|]. cbn [disjoint_from cells_size csize].
      unfold SU_V_OFF. repeat split; try exact I; lia. }
    assert (FRM2 : rw_cells psegsUS m2 SPD (band29U j0 (le_bytes_to_word j1) j2 (Z_to_bv 64 0) j4 ++ map C8 sv)).
    { eapply (band29U_move m m2 _ SPD j0 _ j2 _ j4 (map C8 sv)); [exact FRM0| exact MU12| exact WM12| | | | exact B1'| exact C0].
      all: cbn [disjoint_from cells_size csize]; rewrite ?cs_mapC8_29U, ?LSV; unfold SU_V_OFF; repeat split; try exact I; lia. }
    assert (PR02 : presSU F (winArmSU F) m m2).
    { apply (presSU_of_munch_out29U F _ _ m m2 MU12 WM12). intros a Ha HC. cbn [outside].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - fold SPD in H1. clear - H1 H2 ESPD. unfold winArmSU, winVSU, winDSU, SU_DS_SAVES_OFF, SU_V_OFF, SU_DS_FRAME in *.
        repeat split; try exact I; lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (Q1 & _ & _ & Q4 & Q5).
        clear - Hr Q1 Q4 Q5 AL ALO ALS ESPD. unfold SU_V_OFF. repeat split; try exact I; lia.
      - clear - H1 AL ALO ALS ESPD. unfold PRELRO_LO, GLOBALS_TOP, SU_V_OFF in *. repeat split; try exact I; lia. }
    assert (MF1 : mf 0 d (sd_pc d pc1)) by (apply mf_sd_pc29U; lia).
    assert (DI1 : dinv (sd_pc d pc1)) by (apply dinv_sd_pc29U; [exact DI| exact PCB]).
     
    pose proof (Z.mod_pos_bound b0 4 ltac:(lia)) as RB.
    replace ((Z.to_N b0 mod 4)%N) with (Z.to_N (b0 mod 4)) by (rewrite Z2N.inj_mod by lia; reflexivity).
    assert (RC : b0 mod 4 = 0 \/ b0 mod 4 = 1 \/ b0 mod 4 = 2 \/ b0 mod 4 = 3) by lia.
    destruct RC as [RK|[RK|[RK|RK]]]; rewrite RK.
    -  
      change (Z.to_N 0) with 0%N. rewrite su29_target0.
      apply evt_done.
      match goal with |- implM _ _ ?st0 _ ?MS0 =>
        eapply implMD_bind with (Q1 := fun r s' ms' => r = (Some (fst (A26D.takeD SC_FILE (sd_pc d pc1))),
                                                            snd (A26D.takeD SC_FILE (sd_pc d pc1))) /\ s' = st0 /\ ms' = MS0) end.
      { change ((0 =? 0)%N) with true. cbv iota.
        eapply (PA_lib.implMD_run_bind _ (A26D.takeD SC_FILE)); [intros st0; apply A26D.dsl_take_run|].
        cbv beta. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
      intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
      match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
        change (implM sg (fset_tail29U 0 (Some (fst (A26D.takeD SC_FILE (sd_pc d pc1)))) (snd (A26D.takeD SC_FILE (sd_pc d pc1))))
                 st0 Q0 ms0) end.
      eapply (take29U F d (sd_pc d pc1) st m m2 (set_pc c (u8_pc c)) sv j0 _ j2 j4 FR fc);
        first [ exact AOK | exact MC2 | exact ROOM | exact FRM | exact LSV | exact FRM2 | exact MF1 | exact PR02
              | (match goal with |- ?G => idtac "U29_B0_LEFT" G end; fail 1) ].
    -  
      change (Z.to_N 1) with 1%N. rewrite su29_target1.
      apply evt_done.
      match goal with |- implM _ _ ?st0 _ ?MS0 =>
        eapply implMD_bind with (Q1 := fun r s' ms' => r = (Some (fst (fill_r29U SC_FILE (sd_pc d pc1))),
                                                            snd (fill_r29U SC_FILE (sd_pc d pc1))) /\ s' = st0 /\ ms' = MS0) end.
      { change ((1 =? 0)%N) with false. change ((1 =? 1)%N) with true. cbv iota.
        eapply (PA_lib.implMD_run_bind _ (A26D.boundedD SC_FILE)); [intros st0; apply A26D.dsl_bounded_run|].
        unfold fill_r29U. destruct (A26D.boundedD SC_FILE (sd_pc d pc1)) as [n d3]. cbn [fst snd]. cbv beta.
        destruct (n =? 0)%N.
        - apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity].
        - eapply (PA_lib.implMD_run_bind _ (A26D.fillD n)); [intros st0; apply A26D.dsl_fill_run|].
          cbv beta. apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
      intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
      match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
        change (implM sg (fset_tail29U 1 (Some (fst (fill_r29U SC_FILE (sd_pc d pc1)))) (snd (fill_r29U SC_FILE (sd_pc d pc1))))
                 st0 Q0 ms0) end.
      eapply (fill29U F d (sd_pc d pc1) st m m2 (set_pc c (u8_pc c)) sv j0 _ j2 j4 FR fc);
        first [ exact AOK | exact MC2 | exact ROOM | exact FRM | exact LSV | exact FRM2 | exact MF1 | exact PR02
              | (match goal with |- ?G => idtac "U29_B1_LEFT" G end; fail 1) ].
    -  
      change (Z.to_N 2) with 2%N. rewrite (su29_target23 2 ltac:(lia) ltac:(lia)).
      apply evt_done.
      match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
        change (implM sg (bindD (hsrc_m29U K_RAW) (fset_tail29U 2) (sd_pc d pc1)) st0 Q0 ms0) end.
      eapply (hget29U F d (sd_pc d pc1) st m m2 (set_pc c (u8_pc c)) sv j0 _ j2 j4 FR fc 2%N K_RAW);
        first [ (left; split; reflexivity) | exact AOK | exact MC2 | exact DI1 | exact ROOM | exact FRM | exact LSV
              | exact FRM2 | exact MF1 | exact PR02
              | (match goal with |- ?G => idtac "U29_B2_LEFT" G end; fail 1) ].
    -  
      change (Z.to_N 3) with 3%N. rewrite (su29_target23 3 ltac:(lia) ltac:(lia)).
      apply evt_done.
      match goal with |- implM ?sg _ ?st0 ?Q0 ?ms0 =>
        change (implM sg (bindD (hsrc_m29U K_ZBUF) (fset_tail29U 3) (sd_pc d pc1)) st0 Q0 ms0) end.
      eapply (hget29U F d (sd_pc d pc1) st m m2 (set_pc c (u8_pc c)) sv j0 _ j2 j4 FR fc 3%N K_ZBUF);
        first [ (right; split; reflexivity) | exact AOK | exact MC2 | exact DI1 | exact ROOM | exact FRM | exact LSV
              | exact FRM2 | exact MF1 | exact PR02
              | (match goal with |- ?G => idtac "U29_B3_LEFT" G end; fail 1) ].
  Qed.

   
  Theorem SU_A29_proof : SU_A29.SU_A29_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK29S BKK29S LR_FRAME LR_VM LR_KINDS LR_HP_NZ LR_BYTES LR_TSYS LR_ZTINV NOTE TFSET TFDIG HGETN Z29S.
    unfold SU_A29.SU_A29_stmt.
    eapply arm_stmtSUxB_of0; [exact su29_core | exact BK29S | exact BKK29S].
  Qed.

End Arm29SU.
