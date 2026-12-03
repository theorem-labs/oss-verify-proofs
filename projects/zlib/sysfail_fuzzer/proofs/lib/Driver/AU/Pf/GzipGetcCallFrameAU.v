(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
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
Section Frame.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation pre := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc image heap (C.gzc_apresA AI) C.gzc_sched_repA C.gzc_sched_fpA
    C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA C.gzc_rt_cellsA C.gzc_glob_shzA).

Lemma keep depth ticks L R R' m mf st d lb lib fk ra sp tp fc lo bound p g dest st' d' lib' fc' :
  pre depth ticks L R m st d lb lib fk ra sp tp fc lo bound -> 0<depth -> handle m d lib p g ->
  post depth sp tp L R lb lib fk (fun a=>fp d lib p g a \/ GzReadP.in_buf dest 1 a) lo m st' d' mf lib' fc' bound R' ->
  DrvAgree.magree image (fun a=>Private.protected fk (bv_unsigned sp) a /\ a<>dest) m mf.
Proof.
  intros [(heap0 & _ & _ & _ & _ & sys & _ & _ & floor & _) (resident & _)] deep [[rep _] owned]
    [(_ & _ & _ & _ & _ & _ & agree & _) _]. subst tp.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (ATOP+4096<=lo) in floor. pose proof (@RunDraw.atop_range rc) as atop.
  set (all:=blocks lb lib fk) in *.
  assert (library:forall k,In k lib -> In (GzCallAU.to_ablockS k) all).
  { intros k listed;apply in_or_app;left;apply in_map,in_or_app;now right. }
  assert (fakes:forall b,In b fk -> In b all) by (intros b listed;apply in_or_app;now right).
  assert (range:forall a,Private.private_address fk (bv_unsigned sp) a -> 0<=a<2^47).
  { intros a [stack|(c & f & n & member & inside)];[lia|].
    destruct (H.AI_block_bounds AI _ _ _ _ _ _ heap0 (fakes _ member)) as (low & _ & high).
    change (B.AIMG_HI<=f) in low;change (f+n<=ATOP) in high;unfold B.AIMG_HI in low;lia. }
  assert (foreign:forall a,fp d lib p g a -> exists k,In k lib /\ LibBlkMapA.ab3_addr k<=a<LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k)
    by (intros a touched;exact (WriterHandleAU.hnd_fp_blkA gd gi _ p g lib m a rep owned touched)).
  intros a bound' [[client|(x & client & ->)] away].
  - apply agree;[exact bound'| |].
    + destruct client as [stack|(c & f & n & member & inside)];[now left|].
      right;right;left;exists (B.mkABlock (B.ABFake c) f n);split;[exact (fakes _ member)|exact inside].
    + intros [[touched|byte]|control];[|unfold GzReadP.in_buf in byte;lia|].
      * destruct (foreign _ touched) as (k & member & cell).
        destruct client as [stack|(c & f & n & mapped & inside)].
        -- destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap0 (library _ member)) as (_ & _ & below).
           change (LibBlkMapA.ab3_addr k+LibBlkMapA.ab3_size k<=ATOP) in below;lia.
        -- eapply (GzCallInstFkSAU.gzc_aheap_fk_apartA AI _ _ _ lb lib fk m k a heap0);[apply in_or_app;now right|exact cell|].
           exists (B.mkABlock (B.ABFake c) f n);auto.
      * destruct client as [stack|(c & f & n & member & inside)].
        -- pose proof (C.gzc_xsys_belowA a control);lia.
        -- exact (C.gzc_aheap_off_xsysA AI _ _ _ _ _ _ _ heap0 (fakes _ member) inside control).
  - pose proof (range x client) as physical. apply agree;[exact bound'| |].
    + right;right;right;exists x. split;[|apply C.gzc_shadow_of_shad].
      destruct client as [stack|(c & f & n & member & inside)];[left;lia|right;right;exists c,f,n;auto].
    + intros [[touched|byte]|control];[|unfold GzReadP.in_buf in byte;lia|].
      * destruct (foreign _ touched) as (k & member & cell).
        exact (C.gzc_aheap_off_shadowA AI _ _ _ _ _ _ x heap0 (library _ member) physical cell).
      * pose proof (C.gzc_xsys_imgA _ control) as (_ & high).
        unfold ShadowA.shadow_of,ShadowA.SHB,B.AIMG_HI in high;rewrite Z.shiftr_div_pow2 in high by lia;Z.div_mod_to_equations;lia.
Qed.

Lemma cells L R m mm st blocks0 top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 fk q mf :
  GzipGetcHeadAU.ready L R m mm st blocks0 top lo fb ra s0 s1 s2 s3 s4 s5 s6 s7 s8 ->
  top-112<=q<=top-96 -> q>=ATOP -> top<2^47 ->
  DrvAgree.magree image (fun a=>Private.protected (fake fb::fk) q a /\ a<>fb+32) mm mf ->
  rw_cells image mf (top-80) [C8 s8; C8 s7;C8 s6;C8 s5;C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra] /\
  rw_cells image mf fb [C8 (wz 0x41b58ab3);C8 (wz AddrAUS.a_gzgetc_3);C8 (pc 0)] /\
  rw_cells image mf (sh fb) (map (fun z=>marker z) [241;241;241;241;1;243;243;243]) /\
  rw_cells image mf (fb+56) [C8 (wz (AFake_iface.fflag L 0 fb))].
Proof.
  intros (pos & align & geo & _ & _ & _ & _ & _ & _ & _ & saved & header & marked & flag) qr qlow high kept.
  pose proof (B.ablk_lin _ _ geo) as (_ & positive & ceiling & bound).
  destruct (GzipPrintfNestedAU.bounds fb (ATOP+4096) geo pos (Z.le_refl _)) as (_ & _ & _ & separated).
  assert (inside:forall a,fb<=a<fb+64 -> Private.private_address (fake fb::fk) q a).
  { intros a where_;right;exists 0,fb,64;split;[now left|exact where_]. }
  split;[|split;[|split]].
  all: eapply DrvAgree.rw_cells_magree;[exact kept|eassumption|];intros a where_;cbn [cells_size csize map Nat.add] in where_.
  - split;[left;left;lia|lia].
  - split;[left;apply inside;lia|lia].
  - split;[|lia]. right;exists (8*(a-ShadowA.SHB)). unfold ShadowA.shadow_of in *;rewrite !Z.shiftr_div_pow2 in * by lia.
    split;[apply inside|];Z.div_mod_to_equations;lia.
  - split;[left;apply inside;lia|lia].
Qed.
End Frame.
