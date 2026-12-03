(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Step Cells PropExec Arr ZBridge FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require F_fmt_fp_lib Stdio_pure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzStateBlkA GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU GzCallAU GzCallInstSAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface AFake_iface ABase AciLocaleSAU StdioFiles F_printf_iface F_pop_arg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfInnerSpecAU GzipPrintfNestedAU GzipPrintfNestedMemoryAU
  GzipRuntimePinAU GzipPrintfOuterDepthAU CharNativeRepresentationAU GzVprintfPhasesAU.
Import ListNotations.
Local Open Scope Z_scope.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFake_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module C := GzCallInstSAU.
Module M := GzipPrintfNestedMemoryAU.
Local Notation image := psegsAUS.
Local Notation wz := (Z_to_bv 64).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation pin m tp := (GzipRuntimePinAU.pin image AciLocaleSAU.LOCP_SAU m tp).
Local Notation pc := (wz (AddrAUS.f_gzprintf+0x114)).
Local Notation block f := (B.mkABlock (B.ABFake 0) f 64).
Local Notation args_at := (GzVprintfSAU.args_vpA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA (C.gzc_aclientA AI)).
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).
Local Notation xsys := (GzCallAU.gz_xsysA C.gzc_sched_fpA C.gzc_errno_addrA C.gzc_sys_fpA).

Section Input.
Context {rc : runConstT}.
Variable resv : list (Z*Z).
Local Notation pre depth := (@GzCallAU.gz_call_preA rc image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA C.gzc_rauxv_okA
    C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA atraces_okA
    (fun l => H.aresv_ok l resv) depth GzVprintfSAU.GZVPRINTF_TICKS_A).
Lemma va_area m top s4 s3 s2 s1 s0 ra a2 a3 a4 a5 a6 a7 :
  rw_cells image m (top-128+32) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
  F_pop_arg.va_area m (top-48) [a2;a3;a4;a5;a6;a7].
Proof.
  intro saved. pose proof (proj2 (proj1 (Stdio_pure.rw_cells_app image m (top-128+32) [C8 s4;C8 s3;C8 s2;C8 s1;C8 s0;C8 ra] _) saved)) as spilled.
  replace (top-48) with (top-128+32+48) by lia. exact (proj2 (proj1 spilled)).
Qed.

Theorem prepare L R m mm st d lb lib fk ra sp tp a0 a1 a2 a3 a4 a5 a6 a7 s4 s3 s2 s1 s0 fc p g lo bound
    fb A fmt args ps r canary :
  let top:=bv_unsigned sp in let q:=top-128 in let va:=top-48 in let slots:=[a2;a3;a4;a5;a6;a7] in
  GzVprintfSAU.GZV_SHZ_A heap C.gzc_glob_shzA -> bv_unsigned a0=p -> 0<p -> a1=wz A ->
  handle m d lib p g -> (gz_size g=0 -> 2*gz_want g<=B.AREQMAX) -> top mod 32=0 ->
  pre GzipPrintfOuterDepthAU.depth L R m st d lb lib fk ra sp tp fc lo bound ->
  B.ablk (B.al_fake L) (B.al_fake L+K.FAKESZ) ->
  bytes_at image m A (F_fmt_fp_lib.zb fmt++[Z_to_bv 8 0]) -> Forall (fun c=>0<c<256) fmt ->
  65536<=A -> A+zlength fmt+1<=F_printf_iface.STATIC_SPLIT ->
  (forall i,0<=i<=zlength fmt -> seg_rom image (Mem.wa (A+i))<>None) -> GzVprintfSAU.gzv_globA A (zlength fmt+1) ->
  (forall x,A<=x<A+zlength fmt+1 -> ~GzStateBlkA.gzfpA (bmapA (DState.d_blocks d) lib) p g x) ->
  (forall x,va<=x<top -> ~xsys tp x) ->
  args_at m (bmapA (DState.d_blocks d) lib) p g (blocks lb lib fk) sp tp slots args ->
  GzipPrintfFormats.format_result fmt args (concat ps) r ->
  gz_pos g+gz_skip g+gz_have g+r<=GzBoundS.GZ_OFF_MAX -> StdioFiles.ssp_cells m canary ->
  GzipPrintfNestedAU.history L R (ModelA.psa_m st) (blocks lb lib fk) m mm lo top fb ->
  pre GzipPrintfInnerSpecAU.depth L R mm st d lb lib (fk++[block fb]) pc (wz q) tp fc lo bound -> pin mm tp ->
  rw_cells image mm (q+32) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra; C8 a2; C8 a3; C8 a4; C8 a5; C8 a6; C8 a7] ->
  GzipPrintfInnerSpecAU.pre resv GzipPrintfFormats.format_result pc (wz q) tp a0 a1 (wz va) fc mm L R st d
    lb lib (fk++[block fb]) p g lo bound A va fmt slots args ps r canary.
Proof.
  intros top q va slots shadow handle_addr positive format_addr receiver want aligned initial arena bytes chars low high rom global
    fmt_sep va_sep values rendered pos canary0 hist native runtime frame.
  pose proof initial as [(allocated & _ & _ & _ & upper & sys & _ & _ & floor & _)
    (_ & _ & _ & _ & highbound & _ & _ & _ & _ & _ & _ & below & _)].
  fold top in upper,below. change (ATOP+4096<=lo) in floor.
  pose proof (@ATOP_lo rc) as ground.
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  fold top in room. assert (4096+128<=GzipPrintfOuterDepthAU.depth) by (apply Z.leb_le;vm_compute;reflexivity).
  assert (depth : lo+4096<=top-128) by lia.
  pose proof (H.AI_layout AI _ _ _ _ _ allocated) as (_ & _ & ceiling & _).
  assert (ut : bv_unsigned (wz q)=q) by (rewrite unsigned_lit by (unfold q;lia);reflexivity).
  destruct (M.changes L R _ _ m mm lo top fb ltac:(unfold FrameA.SM_STK;lia) hist) as [stores wm].
  assert (handle' : handle mm d lib p g).
  { eapply (CharNativeRepresentationAU.handle_kept m mm d lb lib fk p g); [exact receiver|exact wm|].
    eapply (M.blocks_kept L R _ _ m mm lo top fb); first [eassumption|lia]. }
  assert (bytes' : bytes_at image mm A (F_fmt_fp_lib.zb fmt++[Z_to_bv 8 0])).
  { eapply bytes_at_transport; [exact bytes|exact stores|]. apply M.static_apart; [exact arena|lia|lia|].
    rewrite length_app,F_fmt_fp_lib.zb_length. change (A+Z.of_nat (length fmt+1)<=B.AIMG_HI).
    assert (F_printf_iface.STATIC_SPLIT<=B.AIMG_HI) by (apply Z.leb_le;reflexivity). unfold zlength in high;lia. }
  assert (inclusion : incl (blocks lb lib fk) (blocks lb lib (fk++[block fb]))).
  { unfold blocks. rewrite app_assoc. intros b found. apply in_or_app;now left. }
  assert (values' : args_at mm (bmapA (DState.d_blocks d) lib) p g (blocks lb lib (fk++[block fb])) (wz q) tp slots args).
  { eapply (M.arguments L R _ _ _ m mm lo top fb sp (wz q) tp); try eassumption. rewrite ut. fold top. unfold q;lia. }
  assert (canary' : StdioFiles.ssp_cells mm canary).
  { destruct canary0 as [got guard]. split; eapply rw_cells_transport;
      [exact got|exact stores|exact wm| |exact guard|exact stores|exact wm|];
      apply M.static_apart; first [exact arena|lia|apply Z.leb_le;reflexivity]. }
  assert (spill : F_pop_arg.va_area mm va slots) by exact (va_area _ _ _ _ _ _ _ _ _ _ _ _ _ _ frame).
  unfold GzipPrintfInnerSpecAU.pre,GzVprintfPhasesAU.gzv_preA.
  change (zlength slots) with 6. rewrite ut.
  repeat (apply conj;[first [eassumption|reflexivity|exact (proj1 runtime)|unfold va,q;lia|
      intros x within; apply va_sep;unfold va in *;lia]|]). exact I.
Qed.
End Input.
