(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Frame Walk MState Cells ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzPathS SysState DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzCallAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailErrorFrameAU GzipAvailRestoredAU
  GzLookWalkPfAU GzipErrorResultAU LookMemoryErrorAU LookCleanupAU.
Import ListNotations. Local Open Scope Z_scope.
Module W:=GzLookWalkPfAU.
Module F:=GzipAvailFrameAU.
Module Y:=GzipAvailRestoredAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation frame:=112. Local Notation depth:=GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation site:=(wz (AddrAUS.f_gz_look+676+100)).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation pin:=(GzCallAU.gz_locale_pinA img AciLocaleSAU.LOCP_SAU).
Local Notation label d lib:=(bmapA (DState.d_blocks d) lib).
Section Exit.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation pre:=(F.pre resv).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Lemma call D T L R m st d lb lib fk caller ra sp gp tp fr fc lo B p g (pad:list byte)
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 h dx sx Rx ms :
  let top:=bv_unsigned sp in let q:=top-frame in
  let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  frame+depth<=D -> Z.of_nat (cells_size saved)=frame -> (frame=96 -> v11=s11) ->
  pre D T L R m st d lb lib fk caller sp tp fc lo B -> rep m (label d lib) p g -> gz_in_heapA (label d lib) g lib ->
  rw_cells img m q saved ->
  GzipErrorResultAU.result site (wz q) gp tp (wz p) (wz (p+136)) v2 v3 v4 v5 (wz SHB) v7 v8 v9 v10 v11 fr fc
    L R m d lb lib fk p g (-4) GzReadM.msg_oom lo B (h,dx) sx Rx ms ->
  evtF img Rx (Y.outcome D L R m d lb lib fk p g lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 h dx sx Rx) ms.
Proof.
  intros top q saved deep width kept11 entry repr owned spills
    (fx & fcx & floats & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & mx & libx & -> & child & stable).
  destruct (GzipAvailErrorFrameAU.restore resv frame D T L R m st d lb lib fk caller sp tp fc lo B p g sx dx mx libx fcx Rx
     ltac:(lia) eq_refl deep entry repr owned child) as (keep & places & stack & outer).
  pose proof (keep q saved ltac:(lia) ltac:(unfold q;lia) spills) as restored.
  pose proof (proj1 (proj2 (proj1 child))) as valid. pose proof (proj1 (proj2 (proj2 entry))) as align.
  destruct (places frame top ltac:(lia) ltac:(unfold q;lia) ltac:(lia) align) as [geo fp].
  assert (mid:W.glk_midAU mx Rx top lo saved).
  { split;[exact restored|]. split;[eapply (proj1 (stk_split _ _ lo q top stack ltac:(pose proof (proj1 geo);unfold q;lia)))|].
    exact (conj valid (conj geo fp)). }
  replace (ret_pc site) with site by (apply bv_eq;reflexivity).
  eapply evtF_cut.
  { exact (W.gz_look_gzerr_ret_walkAU v2 v3 v4 v5 v7 v8 v9 v10 v11 site gp tp
      t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fx fcx mx p Rx top fp). }
  intros at_exit ->. eapply evtF_mono;[eapply W.gz_look_exit_walkAU;exact mid|].
  intros last [-> _]. unfold Y.outcome;cbv zeta. exists fx,fcx,libx. split;[|exact (conj outer stable)].
  unfold Y.returned;do 14 eexists. try rewrite (kept11 eq_refl). unfold top;rewrite Z_to_bv_bv_unsigned;reflexivity.
Qed.

Theorem run D T L R m st d lb lib fk caller ra sp gp tp fr fc lo B p g (pad:list byte)
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 :
  let top:=bv_unsigned sp in let saved:=W.glk_savedAU pad s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra in
  frame+depth<=D -> Z.of_nat (cells_size saved)=frame -> (frame=96 -> v11=s11) -> GzOpenS.GZERROR_TICKS<=T ->
  pre D T L R m st d lb lib fk caller sp tp fc lo B -> pin m tp -> W.glk_st_preAU p m R top lo saved ->
  rep m (label d lib) p g -> gz_in_heapA (label d lib) g lib -> GzPathS.gz_path_ok g -> GzReadRun.gz_msgok g ->
  SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  impl R (lift (LookCleanupAU.report g) d) st
    (fun r sx Rx last=>fst (fst r)=false /\ Y.outcome D L R m d lb lib fk p g lo B ra sp gp tp
       s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 (snd (fst r)) (snd r) sx Rx last)
    (W.glk_msAU AddrAUS.f_gz_error p v2 v3 v4 v5 v7 v8 v9 v10 v11 site gp tp t0 t1 t2
       (wz p) (wz (-4)) (wz AddrAUS.d_gzread____str__5) a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros top saved deep width kept11 budget entry locale raw repr owned path msg wf.
  eapply (LookMemoryErrorAU.run resv D T L R st d lb lib fk caller sp gp tp fc lo B p g m saved);
    [exact deep|exact budget|exact entry|exact locale|exact raw|exact repr|exact owned|exact path|exact msg|exact wf|].
  intros [h dx] sx Rx ms done. eapply evtF_mono.
  - exact (call D T L R m st d lb lib fk caller ra sp gp tp fr fc lo B p g (pad:list byte)
      s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v2 v3 v4 v5 v7 v8 v9 v10 v11 h dx sx Rx ms
      deep width kept11 entry repr owned (proj1 (proj1 (proj2 raw))) done).
  - intros last restored;exact (conj eq_refl restored).
Qed.
End Exit.
