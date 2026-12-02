(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLayoutBinder.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipFetchLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
Local Ltac with_layout statement := GzipLayoutBinder.after_layout statement
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout (list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock) GzipFetchLayoutA.required.


From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzReadSAW2C GzOpenSA RoLitSA GzFpKeepSA GzRclientLawsA
  GzPostFoldA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzErrLitPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzSkipWalkA GzSkipInvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSkipRepA GzSkipFoldA GzSkipLayoutFetchPfA GzSkipEofPfA GzSkipLayoutLoopPfA.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
 
 
Lemma gua_evenA : bv_unsigned (wz (ss_retf gua_siteA)) mod 2 = 0 /\ bv_unsigned (wz (ss_rete gua_siteA)) mod 2 = 0.
Proof. split; vm_compute; reflexivity. Qed.

Lemma gua_litA : In (ss_str gua_siteA, GzReadM.msg_unexpected_eof) RoLitSA.gz_ro_lits.
Proof.
  unfold RoLitSA.gz_ro_lits. cbn [ss_str gua_siteA]. repeat (first [left; reflexivity | right]).
Qed.

Lemma gua_frszA : forall p fr, ss_fr gua_siteA p fr -> Z.of_nat (Cells.cells_size fr) <= ss_fs gua_siteA.
Proof.
  intros p fr (j0 & c & s11 & s10 & s9 & s8 & s7 & s6 & s5 & s4 & s3 & s2 & s1 & s0 & ra & LJ & ->).
  cbn [ss_fs gua_siteA]. unfold gua_spillA. cbn [app Cells.cells_size Cells.csize]. lia.
Qed.

Section SkipTopA.
  Context {rc : runConstT}.
  Variable AHEAPS : alayout -> footprint -> astateA -> list ablock -> mem -> Prop.
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable RATPA : Z.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable RESV : list (Z * Z).
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variables GZFETCH_DEPTH_SA GZERROR_DEPTH_SA : Z.
  Variable LOCPS : Z.
  Variable aclientS : list ablock -> Z -> Z -> Prop.

   
  Hypothesis L_SYSPRE : GzCallA.GZA_SYS_PRE psegsAS sys_preA sys_cellsA.
  Hypothesis L_ERRNOCELL : GzCallA.GZA_ERRNO_CELL psegsAS errno_preA errno_addrA.
  Hypothesis N_SYS : GzCallA.GZA_SYS_NEXT psegsAS sys_preA sys_cellsA.
  Hypothesis N_ERRNO : GzCallA.GZA_ERRNO_NEXT psegsAS errno_preA errno_addrA.
  Hypothesis P_APRES : GzCallA.GZA_LOCPIN_APRES psegsAS apresS RATPA LOCPS.
  Hypothesis P_XSYS : GzCallA.GZA_LOCPIN_XSYS sched_fp errno_addrA sys_fpA RATPA LOCPS.
  Hypothesis Z_ERRNO : @GzCallA.GZA_ERRNO_ZAPART rc errno_addrA RATPA.
  Hypothesis L3 : @GzCallA.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis W_AHEAP : @GzCallA.GZA_AHEAP_WR rc psegsAS AHEAPS.
  Hypothesis W_RAUXV : @GzCallA.GZA_RAUXV_WR rc psegsAS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallA.GZA_SCHED_WR rc psegsAS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallA.GZA_SYS_WR rc psegsAS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallA.GZA_ERRNO_WR rc psegsAS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallA.GZA_RT_WR rc psegsAS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallA.GZA_GLOB_WR rc psegsAS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallA.GZA_STKSH_WR rc psegsAS AHEAPS.
  Hypothesis W_APRES : @GzCallA.GZA_APRES_WR rc psegsAS apresS.
  Hypothesis A_TRANS : GzCallA.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallA.GZA_APRES_MONO apresS.
  Hypothesis A_LIST : GzCallA.GZA_APRES_LIST apresS.
  Hypothesis C_APRES : GzCallA.GZA_APRES_CLIENT psegsAS apresS aclientS.
  Hypothesis C_ABOVE : GzCallA.GZA_ACLIENT_ABOVE aclientS.
  Hypothesis C_STKSH : GzCallA.GZA_ACLIENT_STKSH aclientS.
  Hypothesis X_STKSH : @GzCallA.GZA_XSYS_OFF_STKSH rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis X_BELOW : @GzCallA.GZA_XSYS_BELOW rc sched_fp errno_addrA sys_fpA RATPA.
  Hypothesis C_HEAP : GzCallA.GZA_ACLIENT_HEAP aclientS.
  Hypothesis A_NONCL : GzRclientLawsA.GZA_APRES_NONCLIENT apresS aclientS.
  Hypothesis A_FRESH : GzRclientLawsA.GZA_ACLIENT_FRESH AHEAPS aclientS.
  Hypothesis A_FKAP : GzPostFoldA.GZA_AHEAP_FK_APART AHEAPS.
  Hypothesis A_BLKEQ : GzCallA.GZA_AHEAP_BLK_EQ AHEAPS.
  Hypothesis A_PTRND : GzFpKeepSA.GZA_AHEAP_PTR_NODUP AHEAPS.
  Hypothesis A_IDEQ : GzCallA.GZA_AHEAP_ID_EQ AHEAPS.
  Hypothesis A_FP : GzCallA.GZA_AHEAP_FP AHEAPS.
  Hypothesis A_OFFLOC : GzCallA.GZA_AHEAP_OFF_LOCALE AHEAPS RATPA LOCPS.
  Hypothesis A_OFFSH : GzCallA.GZA_AHEAP_OFF_SHADOW AHEAPS.
  Hypothesis A_ABOVE : GzCallA.GZA_AHEAP_ABOVE_IMG AddrAS.img_hi AHEAPS.
   
  Hypothesis FETCH : ltac:(with_layout (@GzReadSAW2C.gz_fetch_stmtSAW2K rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS LOCPS RESV gz_defrep
    gz_infrep GZFETCH_DEPTH_SA)).
  Hypothesis ERRD : @GzSkipEofPfA.diagnostic rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA
    sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZERROR_DEPTH_SA LOCPS.
  Hypothesis DF0 : 0 < GZFETCH_DEPTH_SA. Hypothesis DF8 : GZFETCH_DEPTH_SA mod 8 = 0.
  Hypothesis DE0 : 0 < GZERROR_DEPTH_SA. Hypothesis DE8 : GZERROR_DEPTH_SA mod 8 = 0.
   
  Hypothesis RSH : @GzSkipRepA.rep_skip_haveA_stmt rc gz_defrep gz_infrep.
  Hypothesis RET : @GzSkipRepA.rep_eof_tailA_stmt rc gz_defrep gz_infrep.

   
  Theorem skip_loop_topA : forall S : skip_siteA,
    ltac:(with_layout (@skip_loop_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFETCH_DEPTH_SA GZERROR_DEPTH_SA LOCPS S)).
  Proof.
    assert (PRE : forall S : skip_siteA,
      @sk_pre_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
        RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SA GZERROR_DEPTH_SA LOCPS S)
      by (eapply GzSkipFoldA.sk_preA; eassumption).
    assert (FOLD : forall S : skip_siteA,
      @sk_fold_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
        RATPA rt_cellsS glob_shzS atraces_okS aresv_okS gz_defrep gz_infrep GZFETCH_DEPTH_SA GZERROR_DEPTH_SA LOCPS S)
      by (eapply GzSkipFoldA.sk_foldA; eassumption).
    assert (FETCHT : forall S : skip_siteA,
      ltac:(with_layout (@sk_fetch_turn_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
        sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFETCH_DEPTH_SA
        GZERROR_DEPTH_SA LOCPS S)))
      by (eapply GzSkipLayoutFetchPfA.sk_fetch_turnA with (aclientS:=aclientS); eassumption).
    assert (EOFT : forall S : skip_siteA,
      @sk_eofmsg_turn_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA
        sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFETCH_DEPTH_SA
        GZERROR_DEPTH_SA LOCPS S)
      by (eapply GzSkipEofPfA.sk_eofmsg_turnA; eassumption).
    exact (@GzSkipLayoutLoopPfA.skip_loop_okA rc AHEAPS apresS sched_rep sched_fp
      rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS
      RESV gz_defrep gz_infrep GZFETCH_DEPTH_SA GZERROR_DEPTH_SA LOCPS L_SYSPRE L_ERRNOCELL L3
      W_AHEAP W_RAUXV W_SCHED W_SYS W_ERRNO W_RT W_GLOB W_STKSH W_APRES P_APRES P_XSYS A_TRANS A_MONO A_LIST
      A_OFFLOC A_BLKEQ A_PTRND DF0 PRE RSH RET FETCHT EOFT).
  Qed.

   
  Corollary skip_loop_guaA :
    ltac:(with_layout (@skip_loop_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA errno_addrA sys_fpA
      RATPA rt_cellsS glob_shzS atraces_okS aresv_okS RESV gz_defrep gz_infrep GZFETCH_DEPTH_SA GZERROR_DEPTH_SA LOCPS
      gua_siteA)).
  Proof. exact (skip_loop_topA gua_siteA). Qed.
End SkipTopA.
