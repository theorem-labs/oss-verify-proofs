(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS StrError GzReadM GzPathS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzDpostSeqA GzDpostMonoA GzCallA GzCallInstSA
  GzWriteSA GzRepsCA GzStackDepthsSA GzOpenSA StrErrorStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA ABase AMalloc_iface AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA GzRhinvCA GzipWriteCallsA GzipStrerrorCallA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipRuntimePinA GzipReadFileErrorWalkA GzipReadFrameA
  GzipReadStrerrorServiceA GzipErrorResultA GzRdOpsNrPfA GzRdOpsNrLeafPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
Import ListNotations.
Local Open Scope Z_scope.
Module H := AMalloc_iface.
Module C := GzCallInstSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import -(notations) DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileErrorModel GzReadRunPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadRetryFactsA GzipReadRetryInputA.
Module W := GzipReadFileErrorWalkA.
Module Frame := GzipReadFrameA.
Local Notation wz := (Z_to_bv 64).
Local Notation pc off := (wz (AddrAS.f_gz_read+off)).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
Local Notation pin := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA).
Local Notation thread := (wz C.gzc_RATPA).
Local Notation ea := (C.gzc_errno_addrA thread).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation ticks := GzOpenS.GZERROR_TICKS.
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA.
Section Error.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation pre := (@GzCallA.gz_call_preA rc psegsAS AddrAS.img_lo AddrAS.img_hi (H.AHEAP AI) C.gzc_sched_repA
  C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA C.gzc_glob_shzA
  ArmStmtSA.atraces_okA (fun l=>H.aresv_ok l resv)).
Local Ltac num := first [apply Z.leb_le;reflexivity|apply Z.ltb_lt;reflexivity|reflexivity].

Local Notation child SP := (wz (SP + -272)).
Local Notation atpc := Frame.grd_ms2A.
Definition result SP gp s2 s3 s4 s5 s8 s9 fr fc L R m d lb lib fk p g e lo B :=
  GzipErrorResultA.result (pc 1572) (child SP) gp thread (wz p) (wz 4294967295) s2 s3 s4 s5 (wz (shadow_of p))
    (wz (p+16)) s8 s9 (wz SHB) (wz (p+28)) fr fc L R m d lb lib fk p g (-1) (StrError.strerror_m e) lo B.



Theorem diagnose L R m st d lb lib fk entry back sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 error_s8
    t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc lo B p g :
  let e:=DslZlibS.zt_errno (DState.d_t d) in
  bv_unsigned sp<=ABase.al_top L -> pre depth ticks L R m st d lb lib fk back sp thread fc lo B -> pin m thread -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> -2^31<=e<2^31 ->
  (forall now u0 u1 u2 ptr b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6,
     evtF psegsAS R (fun mx=>mx=MS (mkR back sp gp thread u0 u1 u2 s0 s1 (wz p) (wz (-1)) ptr b3 b4 b5 b6 b7
       s2 s3 s4 s5 s6 s7 error_s8 s9 s10 s11 u3 u4 u5 u6) fr (wz AddrAS.f_gz_error) fc None now (seg_rom psegsAS))
     (MS (mkR entry sp gp thread u0 u1 u2 s0 s1 ptr b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
       fr (ret_pc entry) fc None now (seg_rom psegsAS))) ->
  impl R (GzOpenSA.gz_error_zA resv g (-1) (Some (StrError.strerror_m e)) d) st
    (GzipErrorResultA.result back sp gp thread s0 s1 s2 s3 s4 s5 s6 s7 error_s8 s9 s10 s11 fr fc L R m d lb lib fk p g (-1) (StrError.strerror_m e) lo B)
    (MS (mkR entry sp gp thread t0 t1 t2 s0 s1 (wz e) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      fr (wz AddrAS.f___interceptor_trampoline_strerror) fc None m (seg_rom psegsAS)).
Proof.
  intros e stack_limit before pinned hand pos mode erange setup.
  pose proof (proj1 ((proj1 (proj2 (proj1 hand))) mode)) as rh.
  assert (path:GzPathS.gz_path_ok g) by exact (GzReadM.gz_rhinv_path g rh).
  eapply GzipReadStrerrorServiceA.diagnose;
    first [exact stack_limit|exact before|exact pinned|exact (proj1 (proj1 hand))|exact (proj2 hand)|exact pos|exact path|exact erange|exact setup].

Qed.

Theorem callee D L R m st d lb lib fk SP gp s2 s3 s4 s5 s8 s9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc lo B p g :
  let e:=DslZlibS.zt_errno (DState.d_t d) in
  272<=SP<2^64 -> SP<=ABase.al_top L -> depth<=D-272 ->
  pre (D-272) ticks L R m st d lb lib fk (pc 1572) (child SP) thread fc lo B -> pin m thread -> handle m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> -2^31<=e<2^31 ->
  impl R (GzOpenSA.gz_error_zA resv g (-1) (Some (StrError.strerror_m e)) d) st
    (result SP gp s2 s3 s4 s5 s8 s9 fr fc L R m d lb lib fk p g e lo B)
    (atpc AddrAS.f___interceptor_trampoline_strerror p s2 s3 s4 s5 s8 s9 (pc 1556) gp thread t0 t1 t2 (wz e) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros e range top enough original pinned hand pos mode erange.
  pose proof (GzipReadRetryInputA.restrict resv (D-272) ticks depth ticks L R m st d lb lib fk (pc 1572) (pc 1572) (child SP) thread fc lo B
    ltac:(split;[num|exact enough]) ltac:(lia) eq_refl original) as before.
  pose proof before as [(_ & _ & _ & _ & _ & sys & _ & _ & _ & _ & _ & _ & _ & _ & (frameR & _ & img & _) & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  assert (spv:bv_unsigned (child SP)=SP-272) by (apply wa_unsigned;lia).
  assert (parent_fp:GzRdOpsNrLeafPfA.nrl_fpA R 272 SP).
  { split;[exact img|]. eapply rng_sub;[exact frameR|rewrite spv in floor;unfold depth in floor;lia|lia]. }
  eapply diagnose;[rewrite spv;lia|exact before|exact pinned|exact hand|exact pos|exact mode|exact erange|].
  intros. replace (ret_pc (pc 1556)) with (pc 1556) by (apply bv_eq;vm_compute;reflexivity).
  apply W.gz_read_strerr_ret_walkA. exact parent_fp.
Qed.



Theorem run_return D L R m st d lb lib fk SP gp s2 s3 s4 s5 s8 s9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc lo B p g
    Q :
  let e:=DslZlibS.zt_errno (DState.d_t d) in let flagged:=GzipReadFileErrorModel.flagged g e in
  272<=SP<2^64 -> SP<=ABase.al_top L -> depth<=D-272 ->
  pre (D-272) ticks L R m st d lb lib fk (pc 1572) (child SP) thread fc lo B -> pin m thread -> handle m d lib p flagged ->
  0<p<2^64 -> gz_mode flagged=GZ_READ -> -2^31<=e<2^31 ->
  (forall h dx sx Rx fx fc' mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6,
     result SP gp s2 s3 s4 s5 s8 s9 fr fc L R m d lb lib fk p flagged e lo B (h,dx) sx Rx
       (atpc (AddrAS.f_gz_read+1572) p s2 s3 s4 s5 s8 s9 (pc 1572) gp thread u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx fc' mx SP) ->
     GzipReadRetryFactsA.fresh d dx -> (exists alloc,h=gz_error_m flagged (-1) (Some (StrError.strerror_m e)) alloc) ->
     evtF psegsAS Rx (Q (h,dx) sx Rx)
       (atpc (AddrAS.f_gz_read+1000) p s2 s3 s4 s5 s8 s9 (pc 1572) gp thread u0 u1 u2 (wz (-1)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx fc' mx SP)) ->
  impl R (GzOpenSA.gz_error_zA resv flagged (-1) (Some (StrError.strerror_m e)) d) st Q
    (atpc AddrAS.f___interceptor_trampoline_strerror p s2 s3 s4 s5 s8 s9 (pc 1556) gp thread t0 t1 t2 (wz e) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros e flagged range top deep pre0 locale hand p64 mode err continue.
  pose proof pre0 as [(_ & _ & unique & _ & _ & sys0 & _) (_ & _ & _ & _ & _ & _ & _ & low & budget & _)].
  pose proof (proj1 (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys0)) as syscells.
  pose proof (callee D L R m st d lb lib fk SP gp s2 s3 s4 s5 s8 s9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc lo B p flagged
    range top deep pre0 locale hand p64 mode err) as native.
  pose proof (GzipReadRetryFactsA.outcome resv R flagged d m lib p st _ _ (-1) (Some (StrError.strerror_m e))
    hand mode (SysCellsP.sys_cells_wf psegsAS AddrAS.d_fabsent m _ syscells)
    low ltac:(unfold ticks in budget;lia) unique
    ltac:(intros txt equal;injection equal as <-;apply GzReadRunPf.strerror_short) native) as returned.
  unfold ImplA.implMDA in returned |-*. eapply SysStepF.implF_epost_evtF;[exact returned|].
  intros [[h dx] sx] Rx ms (out & fresh & pure). pose proof out as (fx & fc' & fpregs & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & mx & lib' & -> & post & keep).
  replace (ret_pc (pc 1572)) with (pc 1572) in * by (apply bv_eq;vm_compute;reflexivity).
  pose proof pre0 as [(_ & _ & _ & _ & _ & sys & _ & _ & above & _ & _ & _ & _ & _ & f0 & _) _].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & floor).
  destruct (GzDpostSeqA.gz_fp0A_fpkA AddrAS.img_lo AddrAS.img_hi L R Rx lo ltac:(num) ltac:(num)
    ltac:(unfold GzCallA.GZA_PAGE in above;lia) (proj1 (proj1 post)) f0) as (stackR & _ & img & _).
  assert (parent_fp:GzRdOpsNrLeafPfA.nrl_fpA Rx 272 SP).
  { split;[exact img|]. rewrite wa_unsigned in floor by lia. eapply rng_sub;[exact stackR|unfold depth in deep;lia|lia]. }
  eapply evtF_cut;[apply W.gz_read_load_gzerr_ret_walkA;exact parent_fp|].
  intros state ->. eapply continue;[exact out|exact fresh|exact pure].
Qed.

Theorem run {A:Type} D L R m st d lb lib fk SP gp s2 s3 s4 s5 s8 s9 t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc lo B p g
    (next:gzst->MD PStateA AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj A) Q :
  let e:=DslZlibS.zt_errno (DState.d_t d) in let flagged:=GzipReadFileErrorModel.flagged g e in
  272<=SP<2^64 -> SP<=ABase.al_top L -> depth<=D-272 ->
  pre (D-272) ticks L R m st d lb lib fk (pc 1572) (child SP) thread fc lo B -> pin m thread -> handle m d lib p flagged ->
  0<p<2^64 -> gz_mode flagged=GZ_READ -> -2^31<=e<2^31 ->
  (forall h dx sx Rx fx fc' mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6,
     result SP gp s2 s3 s4 s5 s8 s9 fr fc L R m d lb lib fk p flagged e lo B (h,dx) sx Rx
       (atpc (AddrAS.f_gz_read+1572) p s2 s3 s4 s5 s8 s9 (pc 1572) gp thread u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx fc' mx SP) ->
     GzipReadRetryFactsA.fresh d dx -> (exists alloc,h=gz_error_m flagged (-1) (Some (StrError.strerror_m e)) alloc) ->
     impl Rx (next h dx) sx Q
       (atpc (AddrAS.f_gz_read+1000) p s2 s3 s4 s5 s8 s9 (pc 1572) gp thread u0 u1 u2 (wz (-1)) b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fx fc' mx SP)) ->
  impl R (bindD (GzOpenSA.gz_error_zA resv flagged (-1) (Some (StrError.strerror_m e))) next d) st Q
    (atpc AddrAS.f___interceptor_trampoline_strerror p s2 s3 s4 s5 s8 s9 (pc 1556) gp thread t0 t1 t2 (wz e) a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m SP).
Proof.
  intros e flagged range top deep pre0 locale hand p64 mode err continue.
  unfold bindD. eapply ImplAKit.implMDA_bind with
    (Q1:=fun pair sx Rx ms=>impl Rx (next (fst pair) (snd pair)) sx Q ms).
  - eapply (run_return D L R m st d lb lib fk SP gp s2 s3 s4 s5 s8 s9);try eassumption.
    intros h dx sx Rx fx fc' mx u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 out fresh pure.
    apply evtF_done. eapply continue;[exact out|exact fresh|exact pure].
  - intros [h dx] sx Rx ms next_step. exact next_step.
Qed.
End Error.
