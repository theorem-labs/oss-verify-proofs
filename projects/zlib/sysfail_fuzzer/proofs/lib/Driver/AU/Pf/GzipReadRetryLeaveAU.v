(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadFieldsAU.
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Mem RunConst FP Cells Walk Arr ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU AddrAUS GzReadSAU GzRepsCAU GzWriteSAU GzCallAU GzCallInstSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CharNativeRepresentationAU GzipReadWrapperAU GzipReadPublicZeroAU
  GzipReadCallFrameAU GzipReadNestedFrameAU GzRdOpsNrLeafPfAU GzRdOpsNrPfAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation io := AddrAUS.d_sc_io.
Local Notation pc off := (wz (AddrAUS.f_gzread+off)).
Local Notation handle := (GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadAfterAU.
Local Notation value := GzipReadAfterAU.value.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadRetryWalkAU.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation pre := (@GzCallAU.gz_call_preA rc psegsAUS AddrAUS.img_lo AddrAUS.img_hi (AMalloc_iface.AHEAP AI) GzCallInstSAU.gzc_sched_repA
  GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_preA GzCallInstSAU.gzc_errno_preA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_RATPA GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA
  ArmStmtSAU.atraces_okA (fun l=>AMalloc_iface.aresv_ok l resv)).
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (AMalloc_iface.AHEAP AI) (GzCallInstSAU.gzc_apresA AI)
  GzCallInstSAU.gzc_sched_repA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_rauxv_okA GzCallInstSAU.gzc_sys_cellsA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA
  GzCallInstSAU.gzc_rt_cellsA GzCallInstSAU.gzc_glob_shzA).

Local Lemma restored D T L R R' m first final st st' d d' lb lib lib' fk fc0 fc lo B p g n ra sp tp cs :
  let top:=bv_unsigned sp in let q:=top-80 in
  let X:=fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a in
  80<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc0 lo B -> handle m d lib p g ->
  munch [(q,top)] m first -> wmono psegsAUS m first -> rw_cells psegsAUS first q cs -> Z.of_nat (cells_size cs)=80 ->
  post (D-80) (wz q) tp L R lb lib fk X lo first st' d' final lib' fc B R' ->
  rw_cells psegsAUS final q cs /\ post D sp tp L R lb lib fk X lo m st' d' final lib' fc B R' /\
  mem_inv psegsAUS final /\ stk psegsAUS final lo q /\ GzRdOpsNrLeafPfAU.nrl_geoA 80 top lo /\ GzRdOpsNrLeafPfAU.nrl_fpA R' 80 top /\ wz top=sp.
Proof.
  intros top q X deep width entry hand changed wm saved size inner.
  destruct (GzipReadNestedFrameAU.pop resv 80 D T L R R' m first final st st' d d' lb lib lib' fk ra sp tp fc0 fc lo B
    cs p g n ltac:(lia) eq_refl ltac:(lia) size entry hand changed wm saved inner)
    as (regs & outer). fold top q X in regs,outer.
  pose proof entry as [(_ & _ & _ & _ & ceiling & sys & _ & _ & base & _ & _ & _ & _ & _ & (frameR & _ & img & _) & _)
    (_ & align & _ & _ & limit & _ & _ & _ & _ & _ & _ & cap & _)].
  pose proof (GzCallInstSAU.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor). pose proof GzRdOpsNrPfAU.atop_geoA as (high & above).
  pose proof inner as [(pk & inv & stck & _ & hp & _) _]. fold top in floor,ceiling,cap,align.
  unfold GzCallAU.GZA_PAGE in base.
  assert (qword:bv_unsigned (wz q)=q) by (apply unsigned_lit;unfold q;lia).
  rewrite qword in stck.
  assert (geo:GzRdOpsNrLeafPfAU.nrl_geoA 80 top lo) by (unfold GzRdOpsNrLeafPfAU.nrl_geoA;intuition lia).
  assert (fp:GzRdOpsNrLeafPfAU.nrl_fpA R' 80 top).
  { split.
    - eapply AFpZone.rng_fpk;[exact pk|exact img|apply AFpZone.zapart_img;unfold ABase.AIMG_HI;lia].
    - eapply AFpZone.rng_fpk;[exact pk|eapply rng_sub;[exact frameR|lia|lia]|apply AFpZone.zapart_atop;lia]. }
  assert (topword:wz top=sp) by (unfold top;apply Z_to_bv_bv_unsigned).
  exact (conj regs (conj outer (conj inv (conj stck (conj geo (conj fp topword)))))).
Qed.

Theorem reported_with D T L R R' m first final st st' d d' lb lib lib' fk fc0 lo B p g n
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 inner_s7 inner_s8:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let top:=bv_unsigned sp in let q:=top-80 in
  let X:=fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a in
  80<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc0 lo B -> handle m d lib p g ->
  munch [(q,top)] m first -> wmono psegsAUS m first -> rw_cells psegsAUS first q (GzipReadWrapperAU.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
  post (D-80) (wz q) tp L R lb lib fk X lo first st' d' final lib' fc B R' ->
  evtF psegsAUS R' (fun ms=>ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    post D sp tp L R lb lib fk X lo m st' d' final lib' fc B R')
  (MS (mkR (pc 384) (wz q) gp tp t0 t1 t2 (wz (-1)) (wz (p+120)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) inner_s7 inner_s8 s9 s10 s11
    t3 t4 t5 t6) fr (pc 384) fc None final (seg_rom psegsAUS)).
Proof.
  intros top q X deep width entry hand changed wm saved inner.
  destruct (restored D T L R R' m first final st st' d d' lb lib lib' fk fc0 fc lo B p g n ra sp tp _
    deep width entry hand changed wm saved eq_refl inner) as (regs & outer & inv & stck & geo & fp & topword).
  fold top q in regs,stck,geo,fp,topword.
  eapply evtF_cut;[eapply GzipReadRetryWalkAU.leave;exact (proj1 fp)|]. intros ms ->.
  eapply evtF_mono;[eapply GzipReadWrapperAU.leave with (lo:=lo)(orig_ra:=ra)(len:=(-1));first [exact regs|exact stck|exact inv|exact geo|exact fp|lia]|].
  intros ms (-> & _). rewrite topword;auto.
Qed.
Theorem reported D T L R R' m first final st st' d d' lb lib lib' fk fc0 lo B p g n
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let top:=bv_unsigned sp in let q:=top-80 in
  let X:=fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a in
  80<D -> 0<=n<=32768 -> pre D T L R m st d lb lib fk ra sp tp fc0 lo B -> handle m d lib p g ->
  munch [(q,top)] m first -> wmono psegsAUS m first -> rw_cells psegsAUS first q (GzipReadWrapperAU.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
  post (D-80) (wz q) tp L R lb lib fk X lo first st' d' final lib' fc B R' ->
  evtF psegsAUS R' (fun ms=>ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    post D sp tp L R lb lib fk X lo m st' d' final lib' fc B R')
  (MS (mkR (pc 384) (wz q) gp tp t0 t1 t2 (wz (-1)) (wz (p+120)) a0 a1 a2 a3 a4 a5 a6 a7
    (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) (wz io) (wz n) s9 s10 s11
    t3 t4 t5 t6) fr (pc 384) fc None final (seg_rom psegsAUS)).
Proof. apply reported_with. Qed.
Theorem settled D T L R R' m first final st st' d d' lb lib lib' fk fc0 lo B p g g' n count
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 inner_s0:word)
    (fr:bvmap 5 word) (fc:bv 32) :
  let top:=bv_unsigned sp in let q:=top-80 in
  let X:=fun a=>gzfpA (bmapA (DState.d_blocks d) lib) p g a \/ GzReadP.in_buf io n a in
  80<D -> 0<=n<=32768 -> 0<=count<=n -> (count=0 -> GzReadM.gz_serious g'=false -> gz_again g'=0) ->
  pre D T L R m st d lb lib fk ra sp tp fc0 lo B -> handle m d lib p g ->
  munch [(q,top)] m first -> wmono psegsAUS m first -> rw_cells psegsAUS first q (GzipReadWrapperAU.saved ra s0 s1 s2 s3 s4 s5 s6 s7 s8) ->
  post (D-80) (wz q) tp L R lb lib fk X lo first st' d' final lib' fc B R' -> handle final d' lib' p g' ->
  evtF psegsAUS R' (fun ms=>exists y1,
    ms=MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz (value count (gz_err g'))) y1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (ret_pc ra) fc None final (seg_rom psegsAUS) /\
    post D sp tp L R lb lib fk X lo m st' d' final lib' fc B R')
  (MS (mkR (pc 268) (wz q) gp tp t0 t1 t2 inner_s0 (wz (p+120)) (wz count) a1 a2 a3 a4 a5 a6 a7
    (wz (p+76)) (wz p) (wz SHB) (wz (shadow_of (p+120))) (wz (shadow_of (p+76))) (wz io) (wz n) s9 s10 s11
    t3 t4 t5 t6) fr (pc 268) fc None final (seg_rom psegsAUS)).
Proof.
  intros top q X deep width count_ok no_retry entry hand changed wm saved inner returned.
  destruct (restored D T L R R' m first final st st' d d' lb lib lib' fk fc0 fc lo B p g n ra sp tp _
    deep width entry hand changed wm saved eq_refl inner) as (regs & outer & inv & stck & geo & fp & topword).
  fold top q in regs,stck,geo,fp,topword.
  pose proof (proj1 inner) as (_ & _ & _ & _ & hp & _).
  unfold GzipReadAfterAU.value;destruct (Z.eqb_spec count 0) as [->|positive].
  - destruct (GzipReadFieldsAU.status_fields final _ p g' (proj1 (proj1 returned))) as (range & blk & _ & er & ag & _).
    assert (settled:gz_err g'=0 \/ gz_err g'=(-5) -> rw_cells psegsAUS final (p+76) [C4 (wz 0)]).
    { intros normal. rewrite <- (no_retry eq_refl);[exact ag|]. unfold GzReadM.gz_serious. destruct normal as [e|e];rewrite e;reflexivity. }
    pose proof (CharNativeRepresentationAU.footprint L R' _ final d' lb lib' fk p g' returned hp) as gfp.
    eapply evtF_cut.
    { eapply GzipReadPublicZeroAU.finish_when;first [exact (proj1 fp)|exact (GzRdOpsWalkKitP.rdk_ranges_err g' range)|eassumption]. }
    intros ms (b0 & b1 & ->). eapply evtF_mono.
    { eapply GzipReadWrapperAU.leave with (len:=GzipReadPublicZeroAU.answer (gz_err g'))(orig_ra:=ra);try eassumption.
      unfold GzipReadPublicZeroAU.answer;destruct ((_ =? _) || (_ =? _))%bool;lia. }
    intros ms (-> & _). exists b1. rewrite topword;auto.
  - eapply evtF_mono.
    { eapply GzipReadWrapperPositiveAU.finish with (orig_ra:=ra);first [eassumption|lia]. }
    intros ms (-> & _). exists a1. rewrite topword;auto.
Qed.
End Return.
