(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzWriteSA LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCA LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLocaleA GzArmCallSA GzipRestoreA.

Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation rh := GzRhinvCA.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAS.
Section Caller.
Context {rc:runConstT}.
Definition pre resv := @GzCallA.gz_call_preA rc image AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI)
      C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA B.ATP C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun layout=>H.aresv_ok layout resv).
Lemma ready resv F FB R d s m c la lib ra fc depth ticks :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> fpA F R ->
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> dinv d ->
  0<depth<=ARM_STACK_A-SA_DS_FRAME -> d_alloc_n d+ticks<2^31 -> frm0 fc -> bv_unsigned ra mod 2=0 -> H.aresv_ok (ac_L F) resv ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  pre resv depth ticks (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) (ac_ab F) /\
  O.sm_free (ac_L F) (GzCallA.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))) 0.
Proof.
  intros ok stack fp mem inv fits room round even reserved (m0 & kit & kept).
  pose proof (GzipLocaleA.locale_after _ _ _ _ kept (proj1 kit)) as locale.
  pose proof mem as (_ & _ & _ & _ & _ & heap & _).
  assert (rt:Rt.rt_cellsA m) by (unfold M.MemInvAo in mem;tauto).
  pose proof (Kit.runtime _ _ _ _ _ (Kit.arm_keep _ _ _ _ kept (proj2 kit)) heap rt) as runtime.
  pose proof (proj1 ok) as sp32.
  assert (sp16:ac_s1 F mod 16=0) by (unfold SA_DS_FRAME in stack;Z.div_mod_to_equations;lia).
  assert (blks:GzArmCallSA.LR_BLKS_lawSA lr).
  { intros mx dx ps ls libs lr'. exact (proj2 (Law.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh mx dx ps ls libs lr')). }
  pose proof (GzipRestoreA.entry resv F FB R d s m c la lib _ (ac_s1 F) depth ticks ra fc
    ok stack fp mem blks inv room reserved ltac:(lia) ltac:(lia) (Z.le_refl _) sp16 even round locale) as entered.
  split.
  - destruct entered as [(hh & ls & ids & aux & ab & sy & ep & sc & lc & mi & rt0 & gs & sz & sw & fx & er) ex]. split;[|exact ex]. repeat first [assumption|split].
  - rewrite GzArmCallSA.gz_blocks_armA. apply (AF.sm_free_LBa (arm_ctxA F FB) la lib 0).
    apply (push_sm_free_neqA F FB 0 SA_DS_FKC ltac:(unfold SA_DS_FKC;lia)). unfold actx_okA in ok;tauto.
Qed.
Lemma source F FB R d s m c idx e g p :
  MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> dinv d -> ShadowGzipHandle.source d c idx e g p ->
  exists la lib,M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) /\
    GzWriteSA.gz_ahandleA gd gi rh m d lib p g.
Proof.
  intros mem inv (pv & idx_ok & n & kind & payload & selected & ptr).
  apply M.MemInvAc_iff in mem as (la & lib & er & mem). exists la,lib.
  assert (err:er=wz (zt_errno (d_t d))) by (unfold M.MemInvAo in mem;tauto). subst er. split;[exact mem|].
  pose proof mem as (_ & _ & _ & _ & _ & heap & library & _).
  pose proof (Id.lbl_ptr_nodupA _ _ _ _ (H.AI_hb_ids AI _ _ _ _ _ heap)) as ids. rewrite <-selected in payload.
  pose proof (Lib.LR_GZ_REP_LAW_A_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh _ _ _ _ _ _ _ library idx_ok (proj2 (di_ids _ inv)) ids payload) as hand.
  rewrite ptr in hand;exact hand.
Qed.
End Caller.
