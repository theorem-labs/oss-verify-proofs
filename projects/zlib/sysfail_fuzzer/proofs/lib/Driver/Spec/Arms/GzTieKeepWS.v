(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS ZHooksS GzErrorS StrError GzWrite_m GzPut_m GzFlushM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzqS GzqM GzReadFuel SysReach GzSysKeepW.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DslMonad DslPrimD ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzModeTie GzTieD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzWriteArmS GzPutArmsS ArmsGz4951S ArmsGzqS GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require Import GzModeTieKeepS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export BudKeepD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

 
Definition keeps_tie_44_stmt : Prop := forall sc_io_addr : Z, GzTieD.keeps_tie GzModeTieKeepS.PT
  (@GzWriteArmS.op_gz_write PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).
Definition keeps_tie_45_stmt : Prop := forall sc_io_addr : Z, GzTieD.keeps_tie GzModeTieKeepS.PT
  (@GzPutArmsS.op_gz_fwrite PState bptr raw_malloc raw_free ps_so set_so_ps (@ZArmsD.stageD PState bptr) sc_io_addr).
Definition keeps_tie_46_stmt : Prop := GzTieD.keeps_tie GzModeTieKeepS.PT
  (@GzPutArmsS.op_gz_putc PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_47_stmt : Prop := GzTieD.keeps_tie GzModeTieKeepS.PT
  (@GzPutArmsS.op_gz_puts PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_48_stmt : Prop := GzTieD.keeps_tie GzModeTieKeepS.PT
  (@GzPrintfArmS.op_gz_printf PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_49_stmt : Prop := GzTieD.keeps_tie GzModeTieKeepS.PT
  (@ArmsGz4951S.op_gz_flush PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_55_stmt : Prop := GzTieD.keeps_tie GzModeTieKeepS.PT
  (@ArmsGzqS.op_gz_direct PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_56_stmt : Prop := GzTieD.keeps_tie GzModeTieKeepS.PT
  (@ArmsGzqS.op_gz_clearerr PState bptr raw_malloc raw_free ps_so set_so_ps).
Definition keeps_tie_57_stmt : Prop := GzTieD.keeps_tie GzModeTieKeepS.PT
  (@ArmsGzqS.op_gz_error PState bptr ps_so set_so_ps).

 
Section GzqTS.
  Context {St ptr : Type}.
  #[local] Abbreviation DS := (dstate ptr zt zobj).

  Lemma dT_gzq_handle_TS : dT TIE (ArmsGzqS.gzq_handle (St:=St) (ptr:=ptr))
    (fun h (d : DS) => match h with
                       | Some (slot, n, g) => exists e, TS slot e d /\ h_p e = Some (ZO_gz g) /\ h_n e = n
                       | None => TIE d end).
  Proof.
    unfold ArmsGzqS.gzq_handle. eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]].
    - destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; apply dT_ret; intros d S;
        try exact (TS_TIE _ _ _ S).
      exists e. split; [exact S| split; [exact Ep| reflexivity]].
    - apply dT_ret. intros d T. exact T.
  Qed.
End GzqTS.

 
Ltac tie_rest_TS :=
  solve [eapply dT_conseq; [apply KG_T; kg_tac | intros ? S; exact (TS_TIE _ _ _ S) | intros ? ? H; exact H]].

Section WalksW.

  Lemma keeps_tie_45 : keeps_tie_45_stmt.
  Proof.
    intros sc_io_addr. apply dT_TIE_PT. unfold GzPutArmsS.op_gz_fwrite.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]].
    2: { apply KG_T. cbn [GzPutArmsS.gz_of]. kg_tac. }
    eapply dT_bind; [apply KH_TS, KH_stage| intros bs].
    eapply dT_bind; [apply KH_TS, KH_choice| intros size0].
    eapply dT_bind; [apply KH_TS, KH_flag| intros ov].
    cbv zeta. unfold GzPutArmsS.gz_of.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try tie_rest_TS.
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a =>GzStateS.gz_mode (snd a) = GzStateS.gz_mode g)).
      intros d a gh _ E. exact (proj2 (GzSysKeepW.gz_runkeep_gzfwrite_m _ _ _ _ _ _ _ _ _ E)). }
    intros [r g']. cbv beta iota. apply dT_at. intros d0 [S0 M0]. cbn [snd] in M0.
    eapply dT_bind.
    { eapply dT_conseq; [unfold GzPutArmsS.gz_hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g' K_GZ Ep M0)
                        | intros d ->; exact S0 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_46 : keeps_tie_46_stmt.
  Proof.
    apply dT_TIE_PT. unfold GzPutArmsS.op_gz_putc.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]].
    2: { apply KG_T. cbn [GzPutArmsS.gz_of]. kg_tac. }
    eapply dT_bind; [apply KH_TS, KH_u16| intros c].
    unfold GzPutArmsS.gz_of.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try tie_rest_TS.
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a =>GzStateS.gz_mode (snd a) = GzStateS.gz_mode g)).
      intros d a gh _ E. exact (proj2 (GzSysKeepW.gz_runkeep_gzputc_m _ _ _ _ _ _ _ E)). }
    intros [r g']. cbv beta iota. apply dT_at. intros d0 [S0 M0]. cbn [snd] in M0.
    eapply dT_bind.
    { eapply dT_conseq; [unfold GzPutArmsS.gz_hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g' K_GZ Ep M0)
                        | intros d ->; exact S0 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_47 : keeps_tie_47_stmt.
  Proof.
    apply dT_TIE_PT. unfold GzPutArmsS.op_gz_puts.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]].
    2: { apply KG_T. cbn [GzPutArmsS.gz_of]. kg_tac. }
    eapply dT_bind; [apply KH_TS, KH_cstr| intros so].
    unfold GzPutArmsS.gz_of.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try tie_rest_TS.
    destruct so as [cs|]; [|tie_rest_TS]. cbv zeta.
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a =>GzStateS.gz_mode (snd a) = GzStateS.gz_mode g)).
      intros d a gh _ E. exact (proj2 (GzSysKeepW.gz_runkeep_gzputs_m _ _ _ _ _ _ _ E)). }
    intros [r g']. cbv beta iota. apply dT_at. intros d0 [S0 M0]. cbn [snd] in M0.
    eapply dT_bind.
    { eapply dT_conseq; [unfold GzPutArmsS.gz_hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g' K_GZ Ep M0)
                        | intros d ->; exact S0 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_48 : keeps_tie_48_stmt.
  Proof.
    apply dT_TIE_PT. unfold GzPrintfArmS.op_gz_printf.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]].
    2: { apply KG_T. cbn [GzPrintfArmS.gz_of]. kg_tac. }
    eapply dT_bind; [apply KH_TS, KH_choice| intros fmt].
    eapply dT_bind; [apply KH_TS, KH_u32| intros a].
    eapply dT_bind; [apply KH_TS, KH_cstr| intros so].
    eapply dT_bind; [apply KH_TS, KH_u16| intros wv].
    unfold GzPrintfArmS.gz_of.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try tie_rest_TS.
    destruct so as [cs|]; [|tie_rest_TS]. cbv zeta.
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a => GzStateS.gz_mode (snd a) = GzStateS.gz_mode g)).
      intros d a0 gh _ E. exact (proj2 (GzSysKeepW.gz_runkeep_gzprintf_x _ _ _ _ _ _ _ E)). }
    intros [r g']. cbv beta iota. apply dT_at. intros d0 [S0 M0]. cbn [snd] in M0.
    eapply dT_bind.
    { eapply dT_conseq; [unfold GzPrintfArmS.gz_hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g' K_GZ Ep M0)
                        | intros d ->; exact S0 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_44 : keeps_tie_44_stmt.
  Proof.
    intros sc_io_addr. apply dT_TIE_PT. unfold GzWriteArmS.op_gz_write.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]].
    2: { apply KG_T. cbn [GzWriteArmS.gzw_of]. kg_tac. }
    eapply dT_bind; [apply KH_TS, KH_stage| intros bs].
    eapply dT_bind; [apply KH_TS, KH_flag| intros sent].
    cbv zeta. unfold GzWriteArmS.gzw_of.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try tie_rest_TS.
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a =>GzStateS.gz_mode (snd a) = GzStateS.gz_mode g)).
      intros d a gh _ E. exact (proj2 (GzSysKeep.gz_runkeep_gzwrite_m _ _ _ _ _ _ _ _ _ E)). }
    intros [r g']. cbv beta iota. apply dT_at. intros d0 [S0 M0]. cbn [snd] in M0.
    eapply dT_bind.
    { eapply dT_conseq; [unfold GzWriteArmS.gzw_hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g' K_GZ Ep M0)
                        | intros d ->; exact S0 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_49 : keeps_tie_49_stmt.
  Proof.
    apply dT_TIE_PT. unfold ArmsGz4951S.op_gz_flush.
    eapply dT_bind; [apply dT_hget_TS| intros [[slot e]|]].
    2: { apply KG_T. kg_tac. }
    eapply dT_bind; [apply KH_TS, KH_choice| intros c].
    cbv zeta.
    destruct (h_p e) as [p|] eqn:Ep; [destruct p|]; try tie_rest_TS.
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a =>GzStateS.gz_mode (snd a) = GzStateS.gz_mode g)).
      intros d a gh _ E. exact (proj2 (GzSysKeepW.gz_runkeep_gzflush_m _ _ _ _ _ _ E)). }
    intros [r g']. cbv beta iota. apply dT_at. intros d0 [S0 M0]. cbn [snd] in M0.
    eapply dT_bind.
    { eapply dT_conseq; [unfold ZArmsGen.hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g' K_GZ Ep M0)
                        | intros d ->; exact S0 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_55 : keeps_tie_55_stmt.
  Proof.
    apply dT_TIE_PT. unfold ArmsGzqS.op_gz_direct.
    eapply dT_bind; [apply dT_gzq_handle_TS| intros [[[slot n] g]|]].
    2: { apply KG_T. kg_tac. }
    apply dT_at. intros d0 (e & S0 & Ep & En). subst n.
    eapply dT_conseq with (P := TS slot e); [| intros d ->; exact S0 | intros ? ? H; exact H].
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a =>GzStateS.gz_mode (snd a) = GzStateS.gz_mode g)).
      intros d a gh _ E. exact (proj2 (GzSysKeepW.gz_runkeep_gzdirect_hm _ _ _ _ _ E)). }
    intros [r g1]. cbv beta iota. apply dT_at. intros d1 [S1 M1]. cbn [snd] in M1.
    eapply dT_bind.
    { eapply dT_conseq; [unfold ZArmsGen.hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g1 K_GZ Ep M1)
                        | intros d ->; exact S1 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_56 : keeps_tie_56_stmt.
  Proof.
    apply dT_TIE_PT. unfold ArmsGzqS.op_gz_clearerr.
    eapply dT_bind; [apply dT_gzq_handle_TS| intros [[[slot n] g]|]].
    2: { apply KG_T. kg_tac. }
    apply dT_at. intros d0 (e & S0 & Ep & En). subst n.
    eapply dT_conseq with (P := TS slot e); [| intros d ->; exact S0 | intros ? ? H; exact H].
    eapply dT_bind.
    { eapply (dT_zliftS_TS _ _ _ _ _ _ (fun a =>GzStateS.gz_mode a = GzStateS.gz_mode g)).
      intros d a gh _ E. exact (proj2 (GzSysKeepW.gz_runkeep_gzclearerr_hm _ _ _ _ _ E)). }
    intros g1. apply dT_at. intros d1 [S1 M1].
    eapply dT_bind.
    { eapply dT_conseq; [unfold ZArmsGen.hstore; try unfold DslPrimD.modify;
                         exact (dT_refile_TS slot e g g1 K_GZ Ep M1)
                        | intros d ->; exact S1 | intros u d H; exact H]. }
    intros u. apply KG_T. kg_tac.
  Qed.

  Lemma keeps_tie_57 : keeps_tie_57_stmt.
  Proof. apply KG_PT. unfold ArmsGzqS.op_gz_error, ArmsGzqS.gzq_handle. kg_tac. Qed.
End WalksW.
