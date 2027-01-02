(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA SASpFrame ArmStmtSA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA LibRepFullA GzRepsCA ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA LibRepA DriverRuntimeKitA GzRhinvCA LibLawsStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLocaleA GzArmCallSA GzipRestoreA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcCallerA GzipRuntimePinA GzUngetcCutsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
Import ListNotations.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.DriverRuntimeKitA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibLawsStateA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZtRepA.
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
Local Notation pre := GzipGetcCallerA.pre.
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Lemma prepare resv F FB R d s m c la lib ra fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> fpA F R ->
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> dinv d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> bv_unsigned ra mod 2=0 -> H.aresv_ok (ac_L F) resv ->
  (exists m0,Kit.kit m0 /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m) ->
  pre resv (192+depth) GzOpenS.GZERROR_TICKS (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    ra (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) (ac_ab F) /\
  pre resv depth GzOpenS.GZERROR_TICKS (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
    (wz GzUngetcCutsA.GZUA_RET_ERRROOM) (wz (ac_s1 F + -192)) (wz RATP_A) fc (ac_lo F) (ac_ab F) /\
  GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA m (wz RATP_A).
Proof.
  intros ok stack fp mem inv room round even reserved kit.
  assert (ticks:d_alloc_n d+GzOpenS.GZERROR_TICKS<2^31) by (unfold ARM_TICKS_MAX,GzOpenS.GZERROR_TICKS in *;lia).
  destruct (GzipGetcCallerA.ready resv F FB R d s m c la lib ra fc (192+depth) GzOpenS.GZERROR_TICKS
    ok stack fp mem inv ltac:(unfold depth,ARM_STACK_A,SA_DS_FRAME;lia) ticks round even reserved kit) as [outer _].
  split;[exact outer|]. destruct kit as (old & certified & kept).
  pose proof (GzipLocaleA.locale_after _ _ _ _ kept (proj1 certified)) as locale.
  pose proof mem as (_ & _ & _ & _ & _ & heap & _).
  assert (rt:Rt.rt_cellsA m) by (unfold M.MemInvAo in mem;tauto).
  pose proof (Kit.runtime _ _ _ _ _ (Kit.arm_keep _ _ _ _ kept (proj2 certified)) heap rt) as runtime.
  pose proof (proj1 ok) as sp32.
  assert (align:(ac_s1 F + -192) mod 16=0) by (unfold SA_DS_FRAME in stack;Z.div_mod_to_equations;lia).
  assert (blks:GzArmCallSA.LR_BLKS_lawSA lr).
  { intros mx dx ps ls libs lr'. exact (proj2 (Law.LR_BLKS_lawA_ok Zd.srep_defA Zi.srep_infA Zt.trepA Zt.tfpA gd gi rh mx dx ps ls libs lr')). }
  pose proof (GzipRestoreA.entry resv F FB R d s m c la lib _ (ac_s1 F + -192) depth GzOpenS.GZERROR_TICKS
    (wz GzUngetcCutsA.GZUA_RET_ERRROOM) fc ok stack fp mem blks inv ticks reserved
    ltac:(unfold depth;lia) ltac:(unfold depth,ARM_STACK_A,SA_DS_FRAME in *;lia) ltac:(lia) align eq_refl round locale) as entered.
  split.
  - destruct entered as [(hh & ls & ids & aux & ab & sy & ep & sc & lc & mi & rt0 & gs & sz & sw & fx & er) ex]. split;[|exact ex]. repeat first [assumption|split].
  - assert (env:PenvA.penvA R m) by (unfold M.MemInvAo in mem;tauto).
    apply GzipRuntimePinA.make_pin.
    + exact (GzipLocaleA.pin0_after _ _ _ _ kept (proj1 certified)).
    + exact (proj1 (SA_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
Qed.
End Caller.
