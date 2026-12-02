(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Malloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzOpenM GzPathS GzMallocCalleeS GzCloseCalleeS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCalleeFS GzBmapHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS GzOpenSB TrampSysStmt SysCellsP GzDpostSeqP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzHeapRdLaws GzRpresFreshP GzBmapLawsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require strlen_spec_r2 snprintf_c_proof_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRheapSsp GzRheapApart GzCstoreP StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_snprintf3L ArgsOkD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib FmtFp.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_pieces.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzOpenKitP.
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation HK0 := (ZHooksS.hooksS ZHooksD.G0).

 
Lemma s64_lt : forall x, SysState.s64 x < 2^63.
Proof.
  intros x. unfold SysState.s64. cbv zeta. unfold SysState.m64.
  pose proof (Z.mod_pos_bound x (2^64) ltac:(lia)) as R.
  destruct (x mod 2^64 <? 2^63) eqn:E; [apply Z.ltb_lt in E; exact E| lia].
Qed.

 
Lemma sys_lseek_res : forall s e fd off wh r e' s', SysState.sys_lseek s e fd off wh = (r, e', s') ->
  r = -1 \/ 0 <= r < 2^63.
Proof.
  intros s e fd off wh r e' s' H. unfold SysState.sys_lseek in H.
  destruct (SysState.tick s SysState.K_LSEEK) as [x s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| injection H as <- _ _; left; reflexivity].
  cbv zeta in H.
  repeat match type of H with
         | context [match ?b with Some _ => _ | None => _ end] => destruct b
         | context [if ?c then _ else _] => destruct c eqn:?
         end;
    injection H as <- _ _; try (left; reflexivity).
  all: right; split; [| apply s64_lt];
       match goal with Hn : (?v <? 0) = false |- 0 <= ?v => apply Z.ltb_ge in Hn; exact Hn end.
Qed.

 
Lemma mask_r : forall r, 0 <= r < 2^63 ->
  Z.land (Z.land (Z.b2z (r + 1 <? 1) + -1) 18446744073709551615) r = r.
Proof.
  intros r Hr. replace (r + 1 <? 1) with false by (symmetry; apply Z.ltb_ge; lia).
  change (Z.land (Z.land (Z.b2z false + -1) 18446744073709551615) r) with (Z.land (Z.ones 64) r).
  rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

 
Lemma tail_read_m : forall self pblk path gm fd t sc cf sy e lg r e' s' start,
  gm_mode gm = GZ_READ -> SysState.sys_lseek sy e fd 0 1 = (r, e', s') -> start = (if r =? -1 then 0 else r) ->
  GzOpenM.gz_open_tail HK0 self pblk path gm fd (ZHooksS.mkGS t sc cf sy e lg)
  = Prog.MRet (Some (gz_opened self pblk path gm fd start), ZHooksS.mkGS t sc cf s' e' lg).
Proof.
  intros self pblk path gm fd t sc cf sy e lg r e' s' start HM HL HS. subst start.
  unfold GzOpenM.gz_open_tail. rewrite HM.
  change (GZ_READ =? GZ_APPEND) with false. change (GZ_READ =? GZ_READ) with true. cbv beta iota.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno]. try change GzOpenM.SEEK_CUR with 1. rewrite HL. reflexivity.
Qed.
Lemma tail_append_m : forall self pblk path gm fd t sc cf sy e lg r e' s',
  gm_mode gm = GZ_APPEND -> SysState.sys_lseek sy e fd 0 2 = (r, e', s') ->
  GzOpenM.gz_open_tail HK0 self pblk path gm fd (ZHooksS.mkGS t sc cf sy e lg)
  = Prog.MRet (Some (gz_opened self pblk path gm fd 0), ZHooksS.mkGS t sc cf s' e' lg).
Proof.
  intros self pblk path gm fd t sc cf sy e lg r e' s' HM HL.
  unfold GzOpenM.gz_open_tail. rewrite HM. change (GZ_APPEND =? GZ_APPEND) with true. cbv beta iota.
  unfold ZIface.sbind. cbn [ZHooksS.hooksS ZHooksS.gh_lseek]. unfold ZHooksS.sys_step.
  cbn [ZHooksS.gs_sys ZHooksS.gs_errno]. try change GzOpenM.SEEK_END with 2. rewrite HL. reflexivity.
Qed.
Lemma tail_write_m : forall self pblk path gm fd t sc cf sy e lg,
  gm_mode gm = GZ_WRITE ->
  GzOpenM.gz_open_tail HK0 self pblk path gm fd (ZHooksS.mkGS t sc cf sy e lg)
  = Prog.MRet (Some (gz_opened self pblk path gm fd 0), ZHooksS.mkGS t sc cf sy e lg).
Proof. intros self pblk path gm fd t sc cf sy e lg HM. unfold GzOpenM.gz_open_tail. rewrite HM. reflexivity. Qed.

Section GzOpenTailP.
  Context {rc : runConstT}.
   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> (word -> option byte) -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> (word -> option byte) -> (word -> option byte) -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : (word -> option byte) -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : (word -> option byte) -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : (word -> option byte) -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : (word -> option byte) -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZOPEN_STACK_S : Z.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc psegsS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc psegsS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc psegsS prelro0S.
  Hypothesis TLSB0 : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc psegsS rpresS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
   
  Hypothesis BMAP_IN0 : GzCallP.BMAP_IN bmapS.
   
  Hypothesis GZ_RHEAP_POS0 : GzCallP.GZ_RHEAP_POS RHEAP.
  Hypothesis GZ_AL16 : GzHeapRdLaws.GZ_RHEAP_AL16 RHEAP.
  

  Hypothesis GZ_RHEAP_HSTORE : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis GZ_RAUXV_HSTORE : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc psegsS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_RESTRICT : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis GZ_RCLIENT_FRESH : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  

  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_RHEAP_DISJ : @GzCallP.GZ_RHEAP_DISJ RHEAP.
   
  Hypothesis GZ_RHEAP_TLS0 : GzCallP.GZ_RHEAP_TLS RHEAP RATPS.
  

  Hypothesis GZ_BMAP_KEEP0 : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_HEAD0 : GzBmapHead.GZ_BMAP_HEAD bmapS.
  

  Hypothesis GZ_RCLIENT_BLK0 : GzCstoreP.GZ_RCLIENT_BLK rclientS.
   
  Variables (TMALLOC_STACK_S FREE_STACK_S : Z).
  Hypothesis HDM : 0 <= TMALLOC_STACK_S /\ TMALLOC_STACK_S + 80 <= GZOPEN_STACK_S.
  Hypothesis HDF : 0 <= FREE_STACK_S /\ FREE_STACK_S + 80 <= GZOPEN_STACK_S.
  Hypothesis HMALLOC : @GzCalleeFS.malloc_spec_zS_stmtF rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S AddrPS.f_tramp_malloc TMALLOC_STACK_S.
  Hypothesis HFREE : @GzCalleeFS.free_spec_zS_stmtF rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS RATPS prelro0S bmapS AddrPS.f_free FREE_STACK_S.
  

  Hypothesis HSTRLEN : strlen_spec_r2.strlen_spec_r2_stmt.
  Hypothesis GZ_RD8 : GzHeapRdLaws.GZ_RHEAP_RD_UPTO8 psegsS RHEAP.
  Hypothesis GZ_RHEAP_SSP0 : GzRheapSsp.GZ_RHEAP_SSP RHEAP.
  Hypothesis GZ_RHEAP_IMG0 : GzRheapApart.GZ_RHEAP_IMG AddrPS.img_lo AddrPS.img_hi RHEAP.
  Hypothesis HDSNP : 80 + snprintf_c_proof_r2.SNP_DEPTH <= GZOPEN_STACK_S.
   
  Hypothesis HOPEN : TrampSysStmt.tramp_sys_open_stmt psegsS SYS_B AddrPS.f_tramp_sys_open.
  Hypothesis HFCNTL : TrampSysStmt.tramp_sys_fcntl_stmt psegsS SYS_B AddrPS.f_tramp_sys_fcntl.
  Hypothesis HLSEEK : TrampSysStmt.tramp_sys_lseek_stmt psegsS SYS_B AddrPS.f_tramp_sys_lseek.
  Hypothesis GZ_RHEAP_TSYS0 : GzCallP.GZ_RHEAP_TSYS psegsS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS0 : GzCallP.GZ_RAUXV_TSYS psegsS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_SCHED_APART_TSYS0 : GzCallP.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE0 : GzCallP.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW0 : @GzCallP.GZ_TSYS_BELOW rc SYS_B RATPS.

  #[local] Abbreviation mem := (word -> option byte).
  #[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Let cpost_hstore := @GzOpenKitP.cpost_hstore rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.
  Let lseek_call := @GzOpenKitP.lseek_call rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S rclientS bmapS gz_defrep gz_infrep GZOPEN_STACK_S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_STK GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE GZ_PRELRO_RPRES GZ_TLS_CLIENT BMAP_IN0 GZ_RHEAP_POS0 GZ_AL16 GZ_RHEAP_HSTORE GZ_RAUXV_HSTORE GZ_RPRES_X GZ_HEAP_APART_XSYS GZ_RPRES_RESTRICT GZ_RCLIENT_FRESH GZ_RHEAP_NODUP GZ_RHEAP_DISJ GZ_RHEAP_TLS0 GZ_BMAP_KEEP0 GZ_BMAP_HEAD0 GZ_RCLIENT_BLK0 TMALLOC_STACK_S FREE_STACK_S HDM HDF HMALLOC HFREE HSTRLEN GZ_RD8 GZ_RHEAP_SSP0 GZ_RHEAP_IMG0 HDSNP HOPEN HFCNTL HLSEEK GZ_RHEAP_TSYS0 GZ_RAUXV_TSYS0 GZ_SCHED_APART_TSYS0 GZ_SCHED_DSTATE0 GZ_TSYS_BELOW0.

  

  Definition tail_case (P : Z -> Prop) : Prop :=
    forall (Q : machine_state -> Prop) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 : word) (fc : bv 32) (lo B : Z)
      (stX : PState) (dX : DS) (mX : mem) (LBLX : list block) (fcX : bv 32) (FX : bvmap 5 word)
      (RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 S8 S9 S10 S11 T3 T4 T5 T6 : word)
      (gm : gzmode) (fd pa pb : Z) (self pblk : N) (path : list Z) (J : list byte) (ps : list cell)
      (j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16 : list byte),
    cpre GZOPEN_STACK_S GzOpenS.GZOPEN_TICKS m st d LB LBL ra sp tp fc lo B ->
    cpost sp tp LB LBL (fun _ => False) lo m stX dX mX LBLX fcX B ->
    DState.d_sched32 dX = DState.d_sched32 d -> DState.d_cfg dX = DState.d_cfg d ->
    DState.d_alloc_n d <= DState.d_alloc_n dX -> DState.d_alloc_n dX < 2^31 ->
    P (gm_mode gm) ->
    -2^31 <= fd < 2^31 ->
    0 < pa -> pa + 248 <= bv_unsigned sp + -80 ->
    0 < pb -> pb + Z.of_nat (cells_size ps) <= bv_unsigned sp + -80 ->
    pb + Z.of_nat (cells_size ps) <= pa \/ pa + 248 <= pb ->
    length j0 = 4%nat -> length j1 = 12%nat -> length j2 = 8%nat -> length j3 = 16%nat -> length j4 = 4%nat ->
    length j5 = 4%nat -> length j6 = 4%nat -> length j7 = 8%nat -> length j8 = 4%nat -> length j9 = 4%nat ->
    length j10 = 4%nat -> length j11 = 4%nat -> length j12 = 8%nat -> length j13 = 4%nat -> length j14 = 8%nat ->
    length j15 = 4%nat -> length j16 = 100%nat ->
    rw_cells psegsS mX (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    rw_cells psegsS mX pa (tail_in gm fd pb j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16) ->
    (forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks LBLX a /\ ~ GzCallP.gz_in_blks (LB ++ LBL) a) ->
    rw_cells psegsS mX pb ps -> (forall a, pb <= a < pb + Z.of_nat (cells_size ps) -> GzCallP.gz_in_blks (LB ++ LBLX) a) ->
    (forall (dY : DS) (m' : mem) (s' : SysState.sysS) (e' start : Z)
            (ra' t0 t1 t2 s0' a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       (dY = dX /\ s' = DslZlibS.zt_sys (DState.d_t dX) /\ e' = DslZlibS.zt_errno (DState.d_t dX)) \/ dY = dsys dX s' e' ->
       (forall t sc cf lg, GzOpenM.gz_open_tail HK0 self pblk path gm fd
                              (ZHooksS.mkGS t sc cf (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) lg)
                            = Prog.MRet (Some (gz_opened self pblk path gm fd start), ZHooksS.mkGS t sc cf s' e' lg)) ->
       0 <= start < 2^63 ->
       cpost sp tp LB LBL (fun _ => False) lo m stX dY m' LBLX fcX B ->
       rw_cells psegsS m' (bv_unsigned sp + -80) [CB 8 J; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
       rw_cells psegsS m' pa (tail_out gm fd pb start j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16) ->
       rw_cells psegsS m' pb ps ->
       evt psegsS Q (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' S1 (Z_to_bv 64 pa) a1 a2 a3 a4 a5
                            a6 a7 (Z_to_bv 64 31153) S3 S4 S5 (Z_to_bv 64 pa) S7 S8 S9 S10 S11 t3 t4 t5 t6)
                         FX (Z_to_bv 64 (AddrPS.f_gz_open + 612)) fcX None m' (seg_rom psegsS))) ->
    evt psegsS Q (MS (mkR RA (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp T0 T1 T2 S0 S1 (Z_to_bv 64 pa) (Z_to_bv 64 fd) A2
                          A3 A4 A5 A6 A7 (Z_to_bv 64 31153) S3 S4 S5 (Z_to_bv 64 pa) S7 S8 S9 S10 S11 T3 T4 T5 T6)
                       FX (Z_to_bv 64 (AddrPS.f_gz_open + 740)) fcX None mX (seg_rom psegsS)).

  

  Local Ltac tail_start :=
    unfold tail_case;
    intros Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX
      RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 S8 S9 S10 S11 T3 T4 T5 T6
      gm fd pa pb self pblk path J ps j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
      CP INV EDS EDC EDA EDT HM HFD PA0 PAS PB0 PBS PAB L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 L16
      FR CS HW PS HPS K;
    cbv beta in HM;
    pose proof CP as CP'; unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in CP';
    destruct CP' as ((HRH & HLR & HND & HAUX & HSPB & (HSYS & ST & LOD & MIc & HSAP & HT164) & HERRP & HSCH & HATOP & HBRK)
                     & (HTP & SP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS));
    pose proof (bv_unsigned_in_range _ sp) as SPR; unfold bv_modulus in SPR;
    pose proof (@ATOP_lo rc) as HA0; pose proof (@ATOP_hi rc) as HA1;
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW _ _ _ _ HRH Hk))));
    assert (HCS : forall a, pa <= a < pa + 248 -> GzCallP.gz_in_blks (LB ++ LBLX) a)
      by (intros a Ha; destruct (HW a Ha) as [(k & Hk & Hka) _]; exists k;
          split; [apply in_or_app; right; exact Hk| exact Hka]);
    assert (HST : forall (dY : DS) (m1 m2 : mem), cpost sp tp LB LBL (fun _ => False) lo m stX dY m1 LBLX fcX B ->
                    Frame.munch [(pa, pa + 248)] m1 m2 -> Frame.wmono psegsS m1 m2 -> mem_inv psegsS m2 ->
                    cpost sp tp LB LBL (fun _ => False) lo m stX dY m2 LBLX fcX B)
      by (intros dY m1 m2 I1 MU WM2 MI2;
          exact (cpost_hstore sp tp LB LBL (fun _ => False) lo m stX dY m1 LBLX fcX B m2 (fun a => pa <= a < pa + 248) I1
                   HTP HATOP ltac:(lia) ltac:(lia) BLW HW (fun x Hx => munch1w _ _ _ _ x MU ltac:(cbv beta in Hx; lia)) WM2
                   MI2));
    pose proof INV as INV'; destruct INV' as ((MI & _) & _);
    pose proof (munch_refl [(pa, pa + 248)] mX) as MUN;
    pose proof (wmono_refl psegsS mX) as WM;
    unfold tail_in in CS; rewrite HM in CS.

   
  Lemma tail_rd : tail_case (fun x => x = GZ_READ).
  Proof using All.
    tail_start.
    pcv.
     
    zstep. zstep. zstep. br_lit.
     
    zstep. zstep. zstep. br_lit.
     
    zstep. zstep. zstep. zstep.
    refine (lseek_call Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fd 0 1 J pa pb _ ps CP INV EDS EDC EDA EDT
              _ HFD _ ltac:(lia) _ ltac:(lia) FR CS _ PS HPS _).
    all: try reflexivity.
    - intros a Ha. cbn [cells_size csize] in Ha. exact (HCS a ltac:(lia)).
    - intros r e' s' m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ELS INV1 FR1 CS1 PS1.
      rpc.
      clear FR CS PS MI MUN WM.
      pose proof INV1 as INV1'. destruct INV1' as ((MI1 & _) & _).
      pose proof (munch_refl [(pa, pa + 248)] m1) as MUN1.
      pose proof (wmono_refl psegsS m1) as WM1.
      destruct (sys_lseek_res _ _ _ _ _ _ _ _ ELS) as [Rm1|Rpos].
      +  
        subst r.
        

        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_lit.
         
        zstep. zstep. zstep. zstep. zstep.
        

        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_lit.
         
        zstep. zstep. zstep. zstep.
        name_mem m2.
        eapply (K (dsys dX s' e') m2 s' e' 0).
        * right. reflexivity.
        * intros t sc cf lg. exact (tail_read_m self pblk path gm fd t sc cf _ _ lg (-1) e' s' 0 HM ELS eq_refl).
        * lia.
        * exact (HST _ m1 m2 INV1 MUN1 WM1 MI1).
        * exact FR1.
        * unfold tail_out. cbv zeta. rewrite HM. change (GZ_READ =? GZ_READ) with true. cbv beta iota. exact CS1.
        * exact PS1.
      +  
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep.
        rewrite (mask_r r Rpos).
         
        zstep. zstep. zstep. zstep. br_lit.
         
        zstep. zstep. zstep. zstep. zstep.
         
        zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_lit.
         
        zstep. zstep. zstep. zstep.
        name_mem m2.
        eapply (K (dsys dX s' e') m2 s' e' r).
        * right. reflexivity.
        * intros t sc cf lg. refine (tail_read_m self pblk path gm fd t sc cf _ _ lg r e' s' r HM ELS _).
          replace (r =? -1) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
        * exact Rpos.
        * exact (HST _ m1 m2 INV1 MUN1 WM1 MI1).
        * exact FR1.
        * unfold tail_out. cbv zeta. rewrite HM. change (GZ_READ =? GZ_READ) with true. cbv beta iota. exact CS1.
        * exact PS1.
  Qed.

   
  Lemma tail_wr : tail_case (fun x => x = GZ_WRITE).
  Proof using All.
    tail_start.
    pcv.
     
    zstep. zstep. zstep. br_lit.
     
    zstep. zstep. zstep. br_lit.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_lit.
     
    zstep. zstep. zstep. zstep.
    name_mem m2.
    eapply (K dX m2 (DslZlibS.zt_sys (DState.d_t dX)) (DslZlibS.zt_errno (DState.d_t dX)) 0).
    - left. split; [reflexivity| split; reflexivity].
    - intros t sc cf lg. exact (tail_write_m self pblk path gm fd t sc cf _ _ lg HM).
    - lia.
    - exact (HST _ mX m2 INV MUN WM MI).
    - exact FR.
    - unfold tail_out. cbv zeta. rewrite HM. change (GZ_WRITE =? GZ_READ) with false. cbv beta iota. exact CS.
    - exact PS.
  Qed.

   
  Lemma tail_ap : tail_case (fun x => x = GZ_APPEND).
  Proof using All.
    tail_start.
    pcv.
     
    zstep. zstep. zstep. br_lit.
     
    zstep. zstep. zstep. zstep.
    refine (lseek_call Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX
              _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fd 0 2 J pa pb _ ps CP INV EDS EDC EDA EDT
              _ HFD _ ltac:(lia) _ ltac:(lia) FR CS _ PS HPS _).
    all: try reflexivity.
    - intros a Ha. cbn [cells_size csize] in Ha. exact (HCS a ltac:(lia)).
    - intros r e' s' m1 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 ELS INV1 FR1 CS1 PS1.
      rpc.
      clear FR CS PS MI MUN WM.
      pose proof INV1 as INV1'. destruct INV1' as ((MI1 & _) & _).
      pose proof (munch_refl [(pa, pa + 248)] m1) as MUN1.
      pose proof (wmono_refl psegsS m1) as WM1.
      

      zstep. zstep. zstep. zstep. zstep. zstep.
       
      zstep. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. br_lit.
       
      zstep. zstep. zstep. zstep.
      name_mem m2.
      eapply (K (dsys dX s' e') m2 s' e' 0).
      + right. reflexivity.
      + intros t sc cf lg. exact (tail_append_m self pblk path gm fd t sc cf _ _ lg r e' s' HM ELS).
      + lia.
      + exact (HST _ m1 m2 INV1 MUN1 WM1 MI1).
      + exact FR1.
      + unfold tail_out. cbv zeta. rewrite HM. change (GZ_APPEND =? GZ_READ) with false. cbv beta iota. exact CS1.
      + exact PS1.
  Qed.

   
  Lemma open_tail : @open_tail_stmt rc SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                      GZOPEN_STACK_S.
  Proof using All.
    unfold open_tail_stmt.
    intros Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX
      RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 S8 S9 S10 S11 T3 T4 T5 T6
      gm fd pa pb self pblk path J ps j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
      CP INV EDS EDC EDA EDT HMD.
    destruct HMD as [HM|[HM|HM]].
    - exact (tail_rd Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX
               RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 S8 S9 S10 S11 T3 T4 T5 T6
               gm fd pa pb self pblk path J ps j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
               CP INV EDS EDC EDA EDT HM).
    - exact (tail_wr Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX
               RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 S8 S9 S10 S11 T3 T4 T5 T6
               gm fd pa pb self pblk path J ps j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
               CP INV EDS EDC EDA EDT HM).
    - exact (tail_ap Q m st d LB LBL ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 fc lo B stX dX mX LBLX fcX FX
               RA T0 T1 T2 S0 S1 A2 A3 A4 A5 A6 A7 S3 S4 S5 S7 S8 S9 S10 S11 T3 T4 T5 T6
               gm fd pa pb self pblk path J ps j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12 j13 j14 j15 j16
               CP INV EDS EDC EDA EDT HM).
  Qed.
End GzOpenTailP.
