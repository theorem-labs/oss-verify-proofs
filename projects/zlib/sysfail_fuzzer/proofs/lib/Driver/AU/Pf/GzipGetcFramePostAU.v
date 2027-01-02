(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec MState Mem Frame Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzRdSFuel GzErrorS StrError ZHooksS GzBoundS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2 GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAU GzReadSAUW2 GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU GzStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcNestedAU GzipGetcScratchAU GzipGetcHeadAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Contracts := GzReadSAUW2.
Module IK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation fake f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pc off := (wz (AddrAUS.f_gzgetc+off)).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation blocks := GzCallAU.gz_blocksA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require RunDraw DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharPrivateFrameAU WriterHandleAU GzipPrintfNestedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstFkSAU ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFake_iface FsKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import SysStep.
Module Private := CharPrivateFrameAU.
Local Notation sh := ShadowA.shadow_of.
Local Notation marker z := (C1 (Z_to_bv 8 z)).
Local Open Scope Z_scope.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharOuterPostAU CharReturnClientsAU CharNativeMemoryAU CharNativeCleanupAU
   CharLiveReturnAU CharNestedRulesAU CharNestedReadsAU CharNativeStartAU CharCalleePreAU CharScratchSlotAU GzipGetcRetireAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzDpostSeqAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA ShadowWrA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ALayout.
Module Mem := CharNativeMemoryAU.
Local Open Scope Z_scope.
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Theorem finish outer_depth child_depth ticks L R R' m mm now mf st st' d d' lb lib lib' fk lo bound fb
     ra sp tp fc fc' s0 s1 s2 s3 s4 s5 s6 s7 s8 p g :
  let top:=bv_unsigned sp in let q:=32*((top-96)/32) in
  4224<=outer_depth -> pre outer_depth ticks L R m st d lb lib fk ra sp tp fc lo bound ->
  GzipGetcHeadAU.ready L R m mm (ModelA.psa_m st) (blocks lb lib fk) top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  handle m d lib p g ->
  post child_depth (wz q) tp L R lb lib (fake fb::fk) (fun a=>fp d lib p g a \/ GzReadP.in_buf (fb+32) 1 a) lo mm st' d' now lib' fc' bound R' ->
  DrvAgree.magree image (fun a=>Private.protected (fake fb::fk) q a /\ a<>fb+32) mm now ->
  mem_inv image mf -> wmono image now mf -> munch (GzipGetcRetireAU.retired fb (sh fb) (AFake_iface.fflag L 0 fb)) now mf ->
  heap L R' (ModelA.psa_m st') (blocks lb lib' fk) mf ->
  post outer_depth sp tp L R lb lib fk (fp d lib p g) lo m st' d' mf lib' fc' bound R'.
Proof.
  intros top q deep pre0 ready [[rep _] own] subcall agreed valid wm stores released.
  pose proof ready as (live & align & geo & _ & _ & active & _ & wrote & changed & kept & _).
  pose proof pre0 as [(orig & _ & _ & _ & sb & sys & _ & _ & floor & _ & _ & _ & sz & sw & _) (thread_ok & al & _ & _ & _ & _ & _ & _ & _ & _ & _ & cap & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & stack & room). fold top in stack,room,sb,sz,sw,al,cap.
  change (ATOP+4096<=lo) in floor. pose proof (@RunDraw.atop_range rc) as atop.
  assert (high:top<2^47) by (pose proof (ALayout.ao_stack L (proj1 orig)) as (_ & _ & h & _);lia).
  assert (qr:top-112<=q<=top-96) by (unfold q;Z.div_mod_to_equations;lia).
  assert (qa:q mod 8=0) by (unfold q;Z.div_mod_to_equations;lia).
  assert (uq:bv_unsigned (wz q)=q) by (apply wa_unsigned;lia).
  assert (nz:(fb=?0)=false) by (apply Z.eqb_neq;lia).
  pose proof (B.ablk_lin _ _ geo) as (_ & _ & ceiling & _).
  destruct subcall as [(pk & _ & low_stack & aux & live_heap & relation & clients & sys' & errno & sched & retain & rt & globals & _) attrs].
  rewrite uq in low_stack,clients.
  assert (hp:heap L R' (ModelA.psa_m st') (fake fb::blocks lb lib' fk) now).
  { unfold blocks in *. eapply H.AI_perm;[apply Permutation_sym,Permutation_middle|exact live_heap]. }
  pose proof (CharScratchSlotAU.private L R (ModelA.psa_m st) (blocks lb lib fk) mm lo top q fb) as hidden.
  unfold CharNativeStartAU.local_base in hidden. rewrite nz in hidden.
  specialize (hidden active floor ltac:(lia) (proj2 qr) high).
  set (X:=fp d lib p g) in *.
  set (Y:=fun a=>X a \/ GzReadP.in_buf (fb+32) 1 a) in *.
  assert (narrow:forall a,Y a -> X a \/ ~C.gzc_aclientA AI (blocks lb lib fk) top a).
  { intros a [hit|dest];[now left|]. right. unfold GzReadP.in_buf in dest. replace a with (fb+32) by lia;exact hidden. }
  assert (retained:forall k,In k lib -> In k lib' \/ forall a,LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k -> X a).
  { intros k member. destruct (retain k member) as [still|gone];[now left|right].
    intros a range. destruct (narrow a (gone a range)) as [yes|no];[exact yes|exfalso;apply no].
    eapply (C.gzc_aclient_heapA AI _ top a k);[unfold blocks;apply in_or_app;left;apply in_map,in_or_app;now right|exact range]. }
  assert (upper:stk image now q top).
  { eapply CharOuterPostAU.stack_agrees.
    - eapply A_dkitF.stk_wmonoA;[exact (proj2 (stk_split image m lo q top stack ltac:(lia)))|lia|exact wrote].
    - intros a range inside. eapply agreed;[exact range|split;[left;left;lia|lia]]. }
  destruct (GzDpostSeqAU.shok_sub image m (top-outer_depth) outer_depth (q-64) 64 (conj sz sw)
    ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as [shadow_zero shadow_writable].
  assert (stripe:nshz (q-64) 64=8%nat).
  { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. apply Nat2Z.inj. rewrite Z2Nat.id;Z.div_mod_to_equations;lia. }
  unfold shz0 in shadow_zero. unfold ShadowWrA.shw in shadow_writable. rewrite stripe in shadow_zero,shadow_writable.
  assert (zero:rw_cells image m (sh(q-64)) [CB 8 (repeat (Z_to_bv 8 0) 8)]) by (split;[split;[cbn;tauto|exact shadow_zero]|exact shadow_writable]).
  set (W:=Mem.windows (B.al_fake L) lo top q).
  assert (window:munch (Mem.entered (B.al_fake L) lo top q fb) m mm) by (unfold Mem.entered;now rewrite nz).
  assert (cleanup:munch (CharNativeCleanupAU.writes L q fb) now mf) by (unfold CharNativeCleanupAU.writes;now rewrite nz).
  assert (wide:munch W now mf).
  { eapply (CharLiveReturnAU.coarsen L R' (ModelA.psa_m st') (blocks lb lib' fk) now mf lo top q fb);[exact floor|lia|lia|now rewrite nz|exact cleanup]. }
  assert (ok:CharNestedRulesAU.gz_fk_okA q 0 L lo top W) by (repeat split;try assumption;try reflexivity;lia).
  assert (client:C.gzc_apresA AI (blocks lb lib fk) top (fun a=>X a \/ GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA tp a) m mf).
  { pose proof (CharReturnClientsAU.return_clients L R' (ModelA.psa_m st') lb lib lib' fk lo top q q fb m mm now mf) as law.
    cbv zeta in law. unfold CharCalleePreAU.nested_fake in law. rewrite nz in law.
    eapply law;try solve [eassumption|lia].
    - exact (Mem.allocated_bytes L R _ _ m mm lo top q orig floor ltac:(lia) (proj2 qr) high qa
        (Mem.entered_within _ lo top q fb m mm window)).
    - intros a [touch|system];[destruct (narrow a touch) as [yes|away];[left;now left|now right]|left;now right].
    - intros k member. destruct (retained k member) as [yes|gone];[now left|right;intros a where_;left;now apply gone].
  }
  assert (shadow:GzDpostSeqAU.shok image mf (top-outer_depth) outer_depth).
  { eapply GzDpostSeqAU.shok_agree;[exact (conj sz sw)|]. intros x range.
    destruct (GzDpostSeqAU.shrun_rep (top-outer_depth) outer_depth x ltac:(lia) ltac:(lia) range) as (y & where_ & ->).
    apply client;[apply GzDpostSeqAU.sh_addrA;lia|apply C.gzc_aclient_stkshA;lia|]. intros [touch|system].
    - destruct (WriterHandleAU.hnd_fp_blkA gd gi _ p g lib m _ rep own touch) as (k & member & where_k).
      eapply (C.gzc_aheap_off_shadowA AI L R _ _ m k y orig);[|lia|exact where_k]. apply in_or_app;left;apply in_map,in_or_app;now right.
    - rewrite thread_ok in system. apply (C.gzc_xsys_off_stkshA _ y system);[lia|reflexivity]. }
  split;[|exact attrs]. split;[exact pk|]. split;[exact valid|]. split.
  - eapply A_dkitF.stk_wmonoA;[eapply stk_merge;[exact low_stack|exact upper|lia]|lia|exact wm].
  - split;[exact (CharNestedReadsAU.gzv_rauxv_fkwrA AI q 0 L R' _ _ now mf lo top W bound aux live_heap floor ltac:(lia) sb wide wm ok)|].
    split;[exact released|]. split;[exact relation|]. split;[exact client|].
    split;[exact (CharNestedReadsAU.gzv_sys_fkwrA AI q 0 L R' _ _ now mf lo top W _ sys' live_heap floor ltac:(lia) wide wm ok)|].
    split;[exact (CharNestedReadsAU.gzv_errno_fkwrA AI q 0 L R' _ _ now mf lo top W tp _ errno live_heap floor ltac:(lia) thread_ok wide wm ok)|].
    split;[exact (CharNestedReadsAU.gzv_sched_fkwrA AI q 0 L R' _ _ now mf lo top W d' sched live_heap floor ltac:(lia) wide wm ok)|].
    split;[exact retained|]. split;[exact (CharNestedReadsAU.gzv_rt_fkwrA AI q 0 L R' _ _ now mf lo top W rt live_heap floor ltac:(lia) wide wm ok)|].
    split;[exact (CharNestedReadsAU.gzv_glob_fkwrA AI q 0 L R' _ _ now mf lo top W globals live_heap floor ltac:(lia) wide wm ok)|exact shadow].
Qed.
End Frame.
