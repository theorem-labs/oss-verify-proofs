(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU ALayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcHeadAU CharNativeMemoryAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcStatusAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzRdOpsM GzReadFuel GzErrorS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcReleaseAU GzipGetcModeAU GzWriteIdlePfAU CharNativeRepresentationAU.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Mem := CharNativeMemoryAU.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharCalleePreAU CharCalleePinAU GzipRuntimePinAU CharNestedRulesAU.
Section Nested.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Variable resv : list (Z*Z).
Variables depth ticks : Z.
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA depth).

Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation free := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.sm_free.
Local Notation law := CharNativeRepresentationAU.handle_kept.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.


Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation inner := CharCalleePreAU.nested_fake.

Lemma push L R m mm st d lb lib fk lo bound fb ra sp tp fc s0 s1 s2 s3 s4 s5 s6 s7 s8 p g
    child_depth child_ticks child_ra :
  let top:=bv_unsigned sp in let q:=32*((top-96)/32) in
  4224<=depth -> 0<child_depth<=depth-112 -> child_ticks<=ticks -> bv_unsigned child_ra mod 2=0 ->
  pre depth ticks L R m st d lb lib fk ra sp tp fc lo bound -> pin m tp -> handle m d lib p g ->
  GzipGetcHeadAU.ready L R m mm (ModelA.psa_m st) (blocks lb lib fk) top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  pre child_depth child_ticks L R mm st d lb lib (fake fb::fk) child_ra (wz q) tp fc lo bound /\
  pin mm tp /\ handle mm d lib p g /\ ATOP<=q-child_depth /\ ATOP<=bound /\ bv_unsigned (wz q)=q.
Proof.
  intros top q deep fits budget even orig pinned hand ready.
  destruct ready as (pos & _ & _ & _ & _ & active & valid & wm & changes & _).
  pose proof orig as [(old & _ & _ & _ & cap & sys & _ & _ & floor & _) (thread & al & _ & _ & ceiling & _)].
  change (ATOP+4096<=lo) in floor. destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  fold top in al,room,cap. pose proof (ALayout.ao_stack L (proj1 old)) as (_ & _ & layout & _).
  pose proof orig as [_ (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & below & _)]. fold top in below.
  assert (high:top<2^47) by lia. assert (range:top-112<=q<=top-96) by (unfold q;Z.div_mod_to_equations;lia).
  assert (align:q mod 16=0 /\ q mod 8=0) by (unfold q;Z.div_mod_to_equations;lia).
  assert (selected:(fb=?0)=false) by (apply Z.eqb_neq;lia).
  assert (writes:munch (Mem.entered (B.al_fake L) lo top q fb) m mm) by (unfold Mem.entered;now rewrite selected).
  split.
  - pose proof (CharCalleePreAU.push resv depth ticks child_depth child_ticks L R m mm st d lb lib fk ra child_ra sp tp fc lo bound q fb q) as call.
    unfold inner in call;rewrite selected in call. apply call;try solve [eassumption|lia].
  - split.
    + rewrite thread in pinned |- *. eapply (CharCalleePinAU.preserve L R _ _ m mm lo top q fb);try eassumption.
      unfold CharNestedRulesAU.gz_fk_okA;repeat split;try lia;reflexivity.
    + split.
      * eapply (law m mm d lb lib fk p g);[exact hand|exact wm|].
        eapply (Mem.allocated_bytes L R _ (blocks lb lib fk) m mm lo top q);try solve [eassumption|lia].
        eapply Mem.entered_within;exact writes.
      * pose proof (@ATOP_lo rc). split;[lia|]. split;[lia|apply wa_unsigned;lia].
Qed.
End Nested.
