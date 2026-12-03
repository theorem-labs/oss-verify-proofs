(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Cells ZBridge Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzDpostSeqAU GzCallAU LibRepFullA PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA DriverRuntimeKitA SAU_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcRoomReturnAU GzipGetcCallerAU GzipLocaleAU GzipRuntimePinAU.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
Local Notation wz := (Z_to_bv 64).
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation D := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation T := GzOpenS.GZERROR_TICKS.
Local Notation child := GzipUngetcRoomReturnAU.room_return.
Section Prepare.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (GzipGetcCallerAU.pre resv).
Local Lemma push D T L R st d lb lbl fk lo B ra sp tp fc m site :
  64<D -> 0<=T -> 0<=site<2^47 -> site mod 2=0 ->
  pre D T L R m st d lb lbl fk ra sp tp fc lo B ->
  pre (D-64) T L R m st d lb lbl fk (wz site) (wz (bv_unsigned sp-64)) tp fc lo B.
Proof.
  intros deep ticks bounds even entry.
  pose proof entry as [(_ & _ & _ & _ & _ & sy & _ & _ & floor & inv & _) _].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sy) as (_ & stack & room).
  eapply (GzDpostSeqAU.gz_call_pre_pushA psegsAUS AddrAUS.img_lo AddrAUS.img_hi (Heap.AHEAP AI)
    C.gzc_sched_repA C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA
    C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA ArmStmtSAU.atraces_okA (fun L=>Heap.aresv_ok L resv)
    (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA D T).
  all: first [exact entry|assumption|solve [rewrite unsigned_lit by lia;assumption]|solve [replace (bv_unsigned sp-(bv_unsigned sp-64)) with 64 by ring;reflexivity]
    |solve [split; [apply wmono_refl|reflexivity]]|solve [apply (proj1 (stk_split _ _ lo (bv_unsigned sp-64) _ stack ltac:(lia)))]|lia].
Qed.

Lemma prepare F FB R d s m c la lib ra fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA F R ->
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> dinv d ->
  d_alloc_n d+ARM_TICKS_MAX<2^31 -> frm0 fc -> bv_unsigned ra mod 2=0 -> Heap.aresv_ok (ac_L F) resv ->
  (exists origin,Kit.kit origin /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) origin m) ->
  pre (64+D) T (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) ra (wz (ac_s1 F)) (wz RATP_A) fc (ac_lo F) (ac_ab F) /\
  pre D T (ac_L F) R m s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (wz child) (wz (ac_s1 F + -64)) (wz RATP_A) fc (ac_lo F) (ac_ab F) /\
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m (wz RATP_A).
Proof.
  intros ok stack fp opened inv slack frm even reserved kit.
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ra fc (64+D) T ok stack fp opened inv
    ltac:(split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity) ltac:(unfold ARM_TICKS_MAX,T in *;lia) frm even reserved kit) as [outer _].
  split;[exact outer|]. split.
  - pose proof ok as (align & low & deep & high & ceil & _ & _ & atop & _). pose proof (@ATOP_lo rc) as floor.
    assert (spword:bv_unsigned (wz (ac_s1 F))=ac_s1 F) by (apply unsigned_lit;unfold ATOP_MIN in floor;unfold ARM_STACK_A in deep;unfold SAU_DS_FRAME in stack;lia).
    pose proof (push (64+D) T (ac_L F) R s d (ac_lb F++la) lib (ac_fk (arm_ctxA F FB)) (ac_lo F) (ac_ab F)
      ra (wz (ac_s1 F)) (wz RATP_A) fc m child ltac:(unfold D;lia) ltac:(unfold T;lia)
      ltac:(split;[apply Z.leb_le|apply Z.ltb_lt];reflexivity) eq_refl outer) as inner.
    rewrite spword in inner. exact inner.
  - destruct kit as (origin & runtime & kept). assert (env:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.PenvA.penvA R m) by (unfold M.MemInvAo in opened;tauto).
    apply GzipRuntimePinAU.make_pin.
    + exact (GzipLocaleAU.pin0_after (arm_ctxA F FB) (winArmSAU F FB) origin m kept (proj1 runtime)).
    + exact (proj1 (SAU_s0kit.pfx_of_penv R m (proj1 env) (proj2 env))).
    + exact (Kit.arm_keep _ _ _ _ kept (proj2 runtime)).
Qed.
End Prepare.
