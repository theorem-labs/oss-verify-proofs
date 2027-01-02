(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From Stdlib Require Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells MState Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Monad AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzLeafStateAU GzLeafKeepAU GzOpenSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCaseStmtSAU GzErrorCaseNullSAU GzErrorCaseFreeSAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation psegsAUS := DAUSImg.psegsAUS.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation astateA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.astate.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DSA := (DState.dstate aptrA DslZlibS.zt DslZlibS.zobj).

Section GzErrorCaseABSAU.
  Context {rc : runConstT}.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPS := (AMalloc_iface.AHEAP AI).
  Variable apresS : list ablock -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable sched_rep : mem -> DSA -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okA : mem -> Z -> Prop.
  Variable sys_preA : Z -> mem -> SysState.sysS -> word -> word -> Z -> Prop.
  Variable errno_preA : Z -> mem -> word -> word -> word -> Prop.
  Variable sys_cellsA : mem -> SysState.sysS -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  #[local] Abbreviation RATPA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ATP.
  Variable rt_cellsS : mem -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable atraces_okS : alayout -> Prop.
  Variable aresv_okS : alayout -> Prop.
  Variable aclientS : list ablock -> Z -> Z -> Prop.
  Variable RESV : list (Z * Z).
  Variable str_out : Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option ablk3) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZERROR_DEPTH_SA : Z.
  Variable LOCPS : Z.

   
  Hypothesis L1 : GzCallAU.GZA_SYS_PRE psegsAUS sys_preA sys_cellsA.
  Hypothesis L2 : GzCallAU.GZA_ERRNO_CELL psegsAUS errno_preA errno_addrA.
  Hypothesis L3 : @GzCallAU.GZA_AHEAP_BELOW rc AHEAPS.
  Hypothesis L4 : GzCallAU.GZA_AHEAP_FP AHEAPS.
  Hypothesis L6 : GzCallAU.GZA_RT_SHBASE psegsAUS rt_cellsS.
   
  Hypothesis W_AHEAP : @GzCallAU.GZA_AHEAP_WR rc psegsAUS AHEAPS.
  Hypothesis W_RAUXV : @GzCallAU.GZA_RAUXV_WR rc psegsAUS AHEAPS rauxv_okA.
  Hypothesis W_SCHED : @GzCallAU.GZA_SCHED_WR rc psegsAUS AHEAPS sched_rep.
  Hypothesis W_SYS : @GzCallAU.GZA_SYS_WR rc psegsAUS AHEAPS sys_cellsA.
  Hypothesis W_ERRNO : @GzCallAU.GZA_ERRNO_WR rc psegsAUS AHEAPS errno_addrA RATPA.
  Hypothesis W_RT : @GzCallAU.GZA_RT_WR rc psegsAUS AHEAPS rt_cellsS.
  Hypothesis W_GLOB : @GzCallAU.GZA_GLOB_WR rc psegsAUS AHEAPS glob_shzS.
  Hypothesis W_STKSH : @GzCallAU.GZA_STKSH_WR rc psegsAUS AHEAPS.
  Hypothesis W_APRES : @GzCallAU.GZA_APRES_WR rc psegsAUS apresS.
   
  Hypothesis K_RAUXV : GzCallAU.GZA_RAUXV_KEEP apresS rauxv_okA.
  Hypothesis K_SCHED : GzCallAU.GZA_SCHED_KEEP apresS sched_rep.
  Hypothesis K_SYS : GzCallAU.GZA_SYS_KEEP apresS sys_cellsA.
  Hypothesis K_ERRNO : GzCallAU.GZA_ERRNO_KEEP psegsAUS apresS errno_addrA RATPA.
  Hypothesis K_RT : GzCallAU.GZA_RT_HEAP AHEAPS rt_cellsS.
  Hypothesis K_GLOB : GzCallAU.GZA_GLOB_KEEP apresS glob_shzS.
  Hypothesis K_STKSH : @GzCallAU.GZA_STKSH_KEEP rc psegsAUS apresS.
  Hypothesis A_TRANS : GzCallAU.GZA_APRES_TRANS apresS.
  Hypothesis A_MONO : GzCallAU.GZA_APRES_MONO apresS.
  Hypothesis A_DROP : GzCallAU.GZA_APRES_DROP AHEAPS apresS.
  Hypothesis A_BRIDGE : forall LBs sp (X : Z -> Prop) (m m' : mem),
    AMalloc_iface.aheap_pres (AMalloc_iface.aci AI) LBs sp m m' -> apresS LBs sp X m m'.
  Hypothesis S_BLOCKS : GzCallAU.GZA_SCHED_BLOCKS sched_rep.
   
  Hypothesis FDK : GzLeafKeepAU.GZA_DEFREP_HEAP_KEEP gz_defrep.
  Hypothesis FIK : GzLeafKeepAU.GZA_INFREP_HEAP_KEEP gz_infrep.
   
  Hypothesis H_ROWE : forall L : alayout, atraces_okS L ->
    In [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_PC; AddrAUS.f_gz_error + 144]
       (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_U L).
  Hypothesis HDEPTH : 80 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK <= GZERROR_DEPTH_SA.

   
  Theorem gzerr_caseA_pfA :
    @GzErrorCaseStmtSAU.gzerr_caseA_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out gz_defrep gz_infrep
      GZERROR_DEPTH_SA LOCPS.
  Proof.
    unfold GzErrorCaseStmtSAU.gzerr_caseA_stmtA, GzErrorCaseStmtSAU.gzerr_case_stmtA.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p g err msg lo B [Em Hc] Ha0 Hp Ha1 Herr Hmsg HPO Hrep Hheap Hloc Hpre.
    assert (HC : msg = None \/ err = Z_MEM_ERROR) by tauto.
    assert (HQ : msg = None -> bv_unsigned a2 = 0) by (intros ->; exact Hmsg).
    assert (HR : GzLeafStateAU.gzrepA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) by exact Hrep.
    eapply GzErrorCaseNullSAU.gecn_routeA
      with (FREE_DEPTH_SA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AFREE_STACK).
    all: first [ eassumption | exact GzErrorCaseFreeSAU.gecf_afree_pos ].
  Qed.

   
  Theorem gzerr_caseB_pfA :
    @GzErrorCaseStmtSAU.gzerr_caseB_stmtA rc AHEAPS apresS sched_rep sched_fp rauxv_okA sys_preA errno_preA sys_cellsA
      errno_addrA sys_fpA RATPA rt_cellsS glob_shzS atraces_okS aresv_okS aclientS RESV str_out gz_defrep gz_infrep
      GZERROR_DEPTH_SA LOCPS.
  Proof.
    unfold GzErrorCaseStmtSAU.gzerr_caseB_stmtA, GzErrorCaseStmtSAU.gzerr_case_stmtA.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc L RNG m st d LB LBL FK p g err msg lo B [[b [sm Em]] Hc] Ha0 Hp Ha1 Herr Hmsg HPO Hrep Hheap Hloc Hpre.
    assert (HC : msg = None \/ err = Z_MEM_ERROR) by tauto.
    assert (HQ : msg = None -> bv_unsigned a2 = 0) by (intros ->; exact Hmsg).
    assert (H2A : bv_unsigned a2 <= ATOP).
    { destruct msg as [s|].
      - destruct Hmsg as (_ & _ & H3 & _). exact H3.
      - pose proof (@ATOP_lo rc) as AL. change (bv_unsigned a2 = 0) in Hmsg. lia. }
    assert (HR : GzLeafStateAU.gzrepA gz_defrep gz_infrep m (LibBlkMapA.bmapA (DState.d_blocks d) LBL) p g) by exact Hrep.
    assert (EF : gz_msg_freed g = Some b).
    { pose proof HR as Hrep0.
      destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                         & Hs & Hc0 & LL1 & LL2 & LL3 & LL4 & Hrg & Hrest & Hbf & Hmd & Hap & BLK).
      destruct Hrest as (_ & _ & _ & HM & _). unfold GzLeafStateAU.msg_okA in HM. rewrite Em in HM.
      destruct HM as (NE & _).
      unfold gz_msg_freed. rewrite Em. cbv beta iota.
      destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR) as [E|_]; [exact (False_ind _ (NE E)) | reflexivity]. }
    eapply GzErrorCaseFreeSAU.gecf_routeA.
    all: first [ eassumption ].
  Qed.
End GzErrorCaseABSAU.
