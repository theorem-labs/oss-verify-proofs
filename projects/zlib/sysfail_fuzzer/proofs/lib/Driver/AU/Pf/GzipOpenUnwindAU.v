(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step SysStep ZBridge MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU GzOpenSAU SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation driver_return := SAUSpFrame.SAU_DRET.

Lemma descriptor L m sp mode :
  ArmStmtSAU.atraces_okA L -> bv_unsigned mode <= bv_unsigned sp - 176 ->
  GzOpenSAU.gz_open_unwA L m sp mode.
Proof.
  intros rows below. exists []. split; [intros; apply ABase.uc_stop; lia|].
  split; [cbn; lia|]. apply (ArmStmtSAU.atraces_inA L _ rows).
  unfold ArmStmtSAU.ATRACES_A. repeat first [left; reflexivity | right].
Qed.

Local Lemma record m address fp ra :
  rw_cells psegsAUS m (address-16) [C8 fp; C8 ra] ->
  bytes_at psegsAUS m (address-16) (le8 fp) /\ bytes_at psegsAUS m (address-8) (le8 ra).
Proof.
  change ([C8 fp; C8 ra]) with ([C8 fp] ++ [C8 ra]).
  intros pair. apply Startup_kit.rw_cells_app in pair. destruct pair as [first last].
  apply rw_cells_bytes_at in first,last. cbn [cells_bytes cbytes] in first,last.
  rewrite app_nil_r in first,last. change (Z.of_nat (cells_size [C8 fp])) with 8 in last.
  replace (address-16+8) with (address-8) in last by ring. exact (conj first last).
Qed.

Lemma pathname L m (sp frame parent old_fp old_ra : word) :
  let top := ABase.al_top L in
  let tail := if bv_unsigned parent + 16 <? top then [bv_unsigned old_ra] else [] in
  ArmStmtSAU.open_trace_rows L ->
  In (ABase.AFREE_PC :: (AddrAUS.f_target_run + 0xe48) :: tail) (ABase.al_U L) ->
  bv_unsigned sp <= bv_unsigned frame-16 -> bv_unsigned frame+16 < top -> top <= 2^64 ->
  bv_unsigned frame mod 8 = 0 -> bv_unsigned frame < bv_unsigned parent ->
  bv_unsigned parent mod 8 = 0 -> 4096 <= bv_unsigned old_ra -> bv_unsigned old_ra <> ABase.AMALLOC_PC ->
  ~ (bv_unsigned parent < bv_unsigned old_fp /\ bv_unsigned old_fp < top-16 /\ bv_unsigned old_fp mod 8 = 0) ->
  rw_cells psegsAUS m (bv_unsigned frame-16) [C8 parent; C8 (wz driver_return)] ->
  rw_cells psegsAUS m (bv_unsigned parent-16) [C8 old_fp; C8 old_ra] ->
  GzOpenSAU.gz_open_unwA L m sp frame.
Proof.
  intros top tail rows free floor read bound align nested palign user different stop here caller.
  exists (driver_return :: tail). split.
  - intros m' above. apply (ABase.uchain_frame m m' top ABase.AMALLOC_PC _ _ _ _).
    2:{ intros a range. apply above. rewrite unsigned_lit by (pose proof (bv_unsigned_in_range 64 sp); lia). lia. }
    replace (driver_return :: tail) with ((if driver_return =? ABase.AMALLOC_PC then [] else [driver_return]) ++ tail)
      by reflexivity.
    destruct (record _ _ _ _ here) as [fp ret]. eapply ABase.uc_step with (fp:=bv_unsigned parent).
    + lia.
    + lia.
    + exact align.
    + change (0 < 28)%nat. lia.
    + now rewrite Z_to_bv_bv_unsigned.
    + exact ret.
    + split; [apply Z.leb_le|apply Z.ltb_lt]; reflexivity.
    + apply bv_unsigned_in_range.
    + unfold tail. destruct (Z.ltb_spec (bv_unsigned parent+16) top) as [valid|end_frame].
      * replace [bv_unsigned old_ra] with ((if bv_unsigned old_ra =? ABase.AMALLOC_PC then [] else [bv_unsigned old_ra]) ++ [])
          by (rewrite (proj2 (Z.eqb_neq _ _) different); reflexivity).
        destruct (record _ _ _ _ caller) as [older return_pc]. eapply ABase.uc_step with (fp:=bv_unsigned old_fp).
        -- exact nested.
        -- lia.
        -- exact palign.
        -- change (0 < 27)%nat. lia.
        -- now rewrite Z_to_bv_bv_unsigned.
        -- now rewrite Z_to_bv_bv_unsigned.
        -- split; [exact user|apply bv_unsigned_in_range].
        -- apply bv_unsigned_in_range.
        -- apply ABase.uc_stop. tauto.
      * apply ABase.uc_stop. lia.
  - split.
    + unfold tail. destruct (_ <? _); cbn; lia.
    + exact (rows _ free).
Qed.
