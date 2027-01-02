(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Mem Walk FP Cells Frame Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM GzReadFuelSPf GzipReadFileLoopModel GzipReadFileReloadModel GzipReadFileRetryModel GzBoundS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzReadSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileLoopEntryA AfterErrorReadFileLoopRunA GzipReadFileLoopLiftA
  GzipReadFileHandleA AfterErrorReadFileReportedReturnA GzipReadAtFileA GzipReadFileRequestA GzipReadStaticCallA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadFileLoopModel.
Module Run := AfterErrorReadFileLoopRunA.
Module Request := GzipReadFileRequestA.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAS.d_sc_io.
Local Notation ticks := GzipReadAfterErrorBudgetA.remaining.

Local Notation ds := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Definition scan g n (d:ds) :=
  Model.scan (Z.to_nat n) n [] g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d)).
Lemma small_at_entry g n d : 0<n<2*gz_size g ->
  scan g n d=Some (Model.Buffered (Z.to_nat n) n [] g (DslZlibS.zt_sys (DState.d_t d)) (DslZlibS.zt_errno (DState.d_t d))).
Proof.
  intros width. unfold scan. destruct (Z.to_nat n) as [|f] eqn:fuel.
  - pose proof (Z2Nat.id n ltac:(lia)) as measured;rewrite fuel in measured;cbn in measured;lia.
  - cbn [Model.scan]. rewrite (proj2 (Z.ltb_lt _ _) (proj2 width));reflexivity.
Qed.

Definition available {rc:runConstT} resv D g n (d:ds) :=
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) -> forall f out, (GzReadM.GZ_RD_FUEL<=f)%nat -> scan g n d=Some out -> Run.buffered resv D n f (f-Z.to_nat n)%nat out.

Definition empty_copy g := gz_skip g=0 /\ gz_have g=0 /\ gz_eof g=0 /\ gz_how g=COPY.
Lemma empty_copy_direct g n : GzipReadAtFileA.direct g n -> empty_copy g.
Proof. unfold GzipReadAtFileA.direct,empty_copy;tauto. Qed.
Lemma empty_copy_dec g : {empty_copy g}+{~empty_copy g}.
Proof. unfold empty_copy. destruct (Z.eq_dec (gz_skip g) 0),(Z.eq_dec (gz_have g) 0),(Z.eq_dec (gz_eof g) 0),(Z.eq_dec (gz_how g) COPY);tauto. Defined.

Lemma buffered_error fuel n prior g sy e f len bytes h next err :
  Model.scan fuel n prior g sy e=Some (Model.Buffered f len bytes h next err) -> gz_err h=gz_err g.
Proof.
  revert n prior g sy e. induction fuel as [|fuel IH];intros n prior g sy e scanned;[discriminate|].
  cbn [Model.scan] in scanned. destruct (n<?2*gz_size g);[injection scanned as _ _ _ <- _ _;reflexivity|].
  destruct (GzipReadFileReloadModel.load g n sy) as [[[r loaded] sy'] err'] eqn:trace.
  destruct (r<?0).
  - destruct ((err'=?SysState.EAGAIN) && negb (length loaded=?0)%nat)%bool;[eapply IH in scanned;exact scanned|discriminate].
  - destruct (negb (r=?0) || (gz_avail_in g=?0))%bool;discriminate.
Qed.

 
Lemma buffered_room fuel n prior g sy e f len bytes h next err :
  0<n -> gz_skip g=0 -> gz_have g=0 -> 0<=gz_pos g -> SysState.sys_wf sy ->
  GzipReadFileHandleA.room g (n+131072) ->
  Model.scan fuel n prior g sy e=Some (Model.Buffered f len bytes h next err) ->
  GzipReadFileHandleA.room h (len+131072).
Proof.
  revert n prior g sy e. induction fuel as [|fuel IH];intros n prior g sy e pos skip empty low wf room scanned;[discriminate|].
  cbn [Model.scan] in scanned. destruct (n<?2*gz_size g);[injection scanned as _ <- _ <- _ _;exact room|].
  destruct (GzipReadFileReloadModel.load g n sy) as [[[r loaded] sy'] err'] eqn:trace.
  destruct (Z.ltb_spec r 0) as [failed|complete].
  - destruct ((err'=?SysState.EAGAIN) && negb (length loaded=?0)%nat)%bool eqn:retry;[|discriminate].
    apply Bool.andb_true_iff in retry as [code data]. apply Z.eqb_eq in code;subst err'.
    assert (nonempty:loaded<>[]) by (intro nil;rewrite nil in data;discriminate).
    pose proof (GzipReadFileRetryModel.residual n g sy r loaded sy' pos wf failed nonempty trace) as progress.
    set (got:=Z.of_nat (length loaded)) in *.
    assert (exact_pos:SysState.s64 (gz_pos g+got)=gz_pos g+got).
    { apply GzUngetcInvP.s64_id. unfold GzipReadFileHandleA.room,GzBoundS.gz_sum,GZ_OFF_MAX in room;lia. }
    apply (IH (n-got) (prior++loaded) (GzipReadFileRetryModel.resumed g loaded) sy' SysState.EAGAIN);
      [lia|exact skip|exact empty| |exact (GzipReadFileReloadModel.load_wf g n sy r loaded sy' _ pos wf trace)| |exact scanned].
    + change (0<=SysState.s64 (gz_pos g+got)). rewrite exact_pos;lia.
    + unfold GzipReadFileHandleA.room,GzBoundS.gz_sum in room |- *.
      change (SysState.s64 (gz_pos g+got)+gz_skip g+gz_have g+(n-got+131072)<=GZ_OFF_MAX).
      rewrite exact_pos;lia.
  - destruct (negb (r=?0) || (gz_avail_in g=?0))%bool;discriminate.
Qed.

Definition copy_buffered {rc:runConstT} resv D n ff extra g out : Prop :=
  match out with
  | Model.Buffered _ len _ h _ _ =>
    gz_err h=gz_err g -> GzipReadFileHandleA.room h (len+131072) -> Run.buffered resv D n ff extra out
  | _ => True
  end.
