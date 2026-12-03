(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i1wA A_i1wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanCalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt A_ir2StmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA ShadowKitA StreamInitStaticA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflateInitCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
Section Init.
Context {rc : runConstT}.
Variables (resv : list (Z*Z)) (F : actxA) (FB : Z) (R : footprint) (d : DS) (s : PStateA) (m : mem) (c : vmc).
Variables (LA LBL : list ablk3) (p : aptrA) (A : Z) (HA : Z->option Z) (er : word).
Variables (ra t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (FR : bvmap 5 word) (fc : bv 32).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation pv := (A+16).
#[local] Abbreviation head := ((p,A,128)::LA).
Definition result := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.i2w_postA AI ra (wz sp) (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
   (ac_L F) R d s (ac_lb G ++ head) LBL (ac_fk G) HA (ac_lo F) pv m.
Theorem run a3 a4 a5 a6 a7 : actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> fpA F R -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullAH HA) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA AI G R d s m c head LBL er ->
  ArmSpecSA.dinv d -> d_alloc_n d + 1 < 2^31 -> bv_unsigned ra mod 2 = 0 -> frm0 fc ->
  rw_cells psegsAUS m pv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.fresh_zstreamA ->
  implMDA R (zliftD (amallocD resv) afreeD req_fa G0 (fun hk => Inflate.inflateInit2_m ivar_16 hk (mkZCall [] 0 zstrm0) 15) d) s
    result (MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 s0 s1 (wz pv)
      (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.A_ZLIB_VERSION_A) (wz 112) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      FR (wz AddrAUS.f_inflateInit_) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx top fp reserved inv di ticks ra_ok fc_ok fresh.
  pose proof inv as (_ & _ & wf & _ & _ & heap & (_ & _ & blocks & _) & ef & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _ & rt & shstack & _ & _ & global & _).
  pose proof (actx_okA_site F ctx) as (align & lo & depth & height & high & _ & _ & run_top & _ & _ & _ & _ & single & _ & _ & _ & traces).
  pose proof fp as (stkr & stks & image & images & _).
  destruct (StreamAreaA.geometry G R s m p A LA LBL heap) as (bands & ptr & al8 & range & image_lo & below & pr & prsh & zsh).
  destruct (StreamInitStaticA.traces _ traces) as (malloc_at & frees). destruct (StreamInitStaticA.version m mi global) as (ver & versh).
  pose proof (vw_sched32 _ wf) as sched. pose proof (vw_alloc_n _ wf) as alloc. pose proof (vw_cfg _ wf) as cfg_bytes. pose proof (di_ids _ di) as ids.
  pose proof (@ATOP_lo rc) as al. unfold ARM_STACK_A, SAU_DS_FRAME in top,depth.
  assert (actual : bv_unsigned (wz sp) = sp) by (change (sp mod (2^64) = sp);apply Z.mod_small;lia).
  unfold result. eapply (A_i1wA.inflateInit_A AI resv AsanCalleeF6a.asan_memset_run6aF_ok (ac_L F) R d s (ac_lb G ++ head) LBL (ac_fk G) HA m);
    rewrite ?actual; first [exact reserved|exact StreamInitStaticA.hook_clients|exact blocks|exact ef|exact ids|exact mi|exact rt
      |exact cfg_bytes|exact ra_ok|exact fc_ok|exact malloc_at|exact single|solve [intros no;contradiction]|exact ver|exact versh|exact fresh
      |exact al8|exact zsh|exact range|exact image_lo|exact stkr|exact stks|exact image|exact images|exact pr
      |solve [rewrite <- app_assoc;exact heap]|reflexivity|solve [clear -align top;Z.div_mod_to_equations;lia]|solve [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.I2W_STACK_A,ABase.AFREE_STACK,HIGHMEM_LO,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.ZSTRM_SIZE_A;lia]|idtac].
  - apply (proj1 (stk_split psegsAUS m (ac_lo F) sp (ac_sp F) stack ltac:(lia))).
  - unfold stk_shz0. eapply (ShadowKitA.shz0_sub psegsAUS m (ac_sp F-ARM_STACK_A) ARM_STACK_A); [| | | | |exact shstack];unfold ARM_STACK_A,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.I2W_STACK_A,ABase.AFREE_STACK;lia.
  - exists (p,A,128). split;[apply in_or_app;left;apply in_or_app;right;now left|change (A <= pv /\ pv+112 <= A+128);lia].
  - replace (Z.of_nat (nshz pv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.ZSTRM_SIZE_A)) with 14;[exact prsh|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_i2wStmt.ZSTRM_SIZE_A. rewrite nshz_val by lia. Z.div_mod_to_equations;lia.
Qed.
End Init.
