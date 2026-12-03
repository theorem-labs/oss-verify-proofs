(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA DslZlibS GzReadRun GzReadM GzReadFuel GzReadFuelSPf GzErrorS StrError GzBoundS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU GzCallAU ZliftTblA GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchCycleAU GzipFetchLookTurnAU GzipFetchLoopPublicAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipFetchCycleStateAU. Module F:=S.F. Module Base:=S.Base. Module W:=GzReadSAUW2.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock) (lo B p:Z)
 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
 (R:footprint) (m:word->option byte) (d:DS) (st:ModelA.PStateA) (lib:list block) (g:gzst) (fc:bv 32).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Local Notation window:=(fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation cycle_result:=(S.result D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d lib g).
Definition result (v:Z*gzst) dx sx Rx last :=
  exists u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr fx final libx,
    last=MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz (fst v)) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
      fr (ret_pc ra) fx None final (seg_rom img) /\
    F.post D sp tp L R lb lib fk window lo m sx dx final libx fx B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ GzStateBlkA.gz_in_heapA (table dx libx) (snd v) (lb++libx) /\
    W.rd_f2sA (snd v) dx /\ W.rd_hpostW2A gd gi snd p v final (table dx libx) /\
    W.blk_mkeepA g (snd v) (table d lib) (table dx libx) /\ GzReadRun.gz_msgok (snd v) /\ GzReadRun.gz_rdWB (snd v) /\
    LazyCallRegion.agrees img GzipGetsNativeFetchAU.destination m final.
Hypothesis original:F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B.
Hypothesis width:192<D.
Hypothesis initial:hand m d lib p g.
Lemma publish v dx sx Rx last : cycle_result v dx sx Rx last -> result v dx sx Rx last.
Proof.
  intros (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fr & fx & final & libx &
    -> & sofar & current & mode & file & msg).
  pose proof (S.Chain.effects D L lb fk lo B p sp tp R m d lib g Rx final sx dx libx fx (snd v) sofar) as total.
  pose proof (S.Chain.mapped D L lb fk lo B p sp tp R m d lib g ra resv ticks st fc original Rx final sx dx libx fx (snd v)
     sofar (proj2 initial) (proj2 current)) as maps.
  pose proof sofar as [(_ & _ & lists & _) _].
  pose proof current as [[physical inv] (ids & members & distinct)].
  destruct (proj1 inv mode) as (rh & wq & ui & wb & copy).
  assert (after:F.post D sp tp L R lb lib fk window lo m sx dx final libx fx B Rx).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply S.Chain.C.gzc_apres_monoA|exact total|].
    intros a [hit|outside_];[now left|unfold GzReadP.in_buf in outside_;lia]. }
  do 18 eexists;split;[reflexivity|]. split;[exact after|]. split;[exact lists|]. split.
  - split;[exact ids|]. split;[|exact distinct]. intros id present.
    destruct (members id present) as (obj & mapped & member);exists obj;split;[exact mapped|apply in_or_app;now right].
  - split;[exact file|]. split;[exact (conj (conj physical rh) (conj wq (conj ui copy)))|].
    split;[exact maps|]. split;[exact msg|]. split;[exact wb|].
    pose proof original as [(hp & _) (thread & _)]. intros a band.
    eapply GzipReadRetryInputAU.scratch_kept;[exact hp|exact initial|exact thread| |now left].
    eapply GzDpostMonoAU.gz_call_post_monoA;[apply S.Chain.C.gzc_apres_monoA|exact after|intros z [hit|none];tauto].
Qed.
Variable fuel:nat.
Local Notation branch pad := (GzipFetchCycleAU.branch resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  pad R m d lib g fuel).
Definition implementation t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :=
  impl R (lift (fun hk=>GzReadM.gz_fetch_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
    (@GzReadFuel.rd_decomp StrError.strerror_m fuel) hk fuel g) d) st (fun '(v,dx) sx Rx last=>result v dx sx Rx last)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
       fr (wz AddrAUS.f_gz_fetch) fc None m (seg_rom img)).

Theorem from_head (allowed:gzst->Prop) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> pin m tp -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) ->
  W.rd_f2sA g d -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  allowed g -> (forall pad,GzipFetchCycleHeadAU.head resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    pad R m d lib g fuel fuel allowed) ->
  implementation t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.
Proof.
  unfold implementation;intros enough pinned addr mode empty low upper zero_size file guard accepted engine.
  destruct ((proj1 (proj2 (proj1 initial))) mode) as (rh & wq & ui & wb & cp).
  pose proof (GzipGetcInvokeAU.msgok m d lib p g initial) as msg.
  assert (fj:GzReadFuelSPf.fj g (ZHooksS.gs0 d)).
  { eapply GzReadFuelSPf.fj_intro;[exact (conj rh msg)|exact (conj wb (conj wq ui))|exact (proj1 (proj2 file))|exact cp|exact (proj1 file)]. }
  assert (gate:(GzReadM.gz_serious g && (gz_again g=?0))%bool=false).
  { destruct guard as [ok|[buf|again]];[unfold GzReadM.gz_serious,Z_OK;rewrite ok;reflexivity|
    unfold GzReadM.gz_serious,GzReadM.Z_BUF_ERROR;rewrite buf;reflexivity|apply Z.eqb_neq in again;rewrite again;apply Bool.andb_false_r]. }
  eapply ZliftTblA.zliftS_eqrunA with (m1:=GzFetchModelP.floop fuel fuel g);[unfold GzReadM.gz_fetch_m;now rewrite gate|].
  unfold impl;eapply SysStepF.implF_from_evtF;eapply evtF_mono.
  - eapply (GzipFetchLoopPublicAU.enter resv (fun _=>False) ltac:(tauto) (fun _ (_:unit)=>True)
       ltac:(unfold LazyCallRegion.local_to;intros;exact I) tt);first [eassumption|exact I].
  - intros first (mx & pad & v0 & v1 & v2 & v3 & v4 & v5 & v6 & v7 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & c8 & c9 & c10 & c11 &
      -> & saved & push & mono & entry & pin1 & hand1 & _ & regs & locals & geo & foot).
    pose proof (S.enter resv D L lb fk lo B p ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R m d st lib g fc original width
       fuel mx enough initial hand1 file fj empty low upper zero_size entry push mono saved locals) as active.
    pose proof (engine pad R mx st d lib g fc ra t0 t1 t2
       c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 v0 v1 v2 v3 v4 v5 v6 v7 t3 t4 t5 t6 fr active accepted regs) as ran.
    unfold impl in ran. eapply SysStepF.implF_epost_evtF;[exact ran|].
    intros [[v dx] sx] Rx last returned;apply evtF_done;eapply publish;exact returned.
Qed.
Theorem call t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  GzipDecompOutAU.Iter.Native.INFZ_STACK_A<=D-192-160 ->
  208+GzStackDepthsSA.GZERROR_STACK_SA<=D-192-160 ->
  GzipFetchLayoutAU.required L fk -> In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> pin m tp -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) ->
  W.rd_f2sA g d -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  (forall pad,branch pad (fun h=>gz_how h=LOOK)) -> (forall pad,branch pad (fun h=>gz_how h=COPY)) ->
  implementation t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.
Proof.
  intros deep report layout row enough pinned addr mode empty low upper zero_size file guard look copy.
  eapply (from_head (fun _=>True));try first [eassumption|exact I].
  intros pad;exact (GzipFetchCycleAU.run resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R m d st lib g fc
    original width fuel deep report layout row enough initial pinned (look pad) (copy pad) fuel).
Qed.
Theorem noncopy t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  GzipDecompOutAU.Iter.Native.INFZ_STACK_A<=D-192-160 ->
  208+GzStackDepthsSA.GZERROR_STACK_SA<=D-192-160 ->
  GzipFetchLayoutAU.required L fk -> In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) ->
  (GzReadM.GZ_RD_FUEL<=fuel)%nat -> pin m tp -> bv_unsigned a0=p -> gz_mode g=GZ_READ -> gz_have g=0 ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> (gz_size g=0 -> gz_how g=LOOK /\ gz_again g=0) ->
  W.rd_f2sA g d -> (gz_err g=0 \/ gz_err g= -5 \/ gz_again g<>0) ->
  gz_how g<>COPY ->
  (forall h x y start,gz_how h=LOOK -> GzipFetchLookCalleeAU.service resv (D-192) p h x y start (fun _=>True)) ->
  implementation t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr.
Proof.
  intros deep report layout row enough pinned addr mode empty low upper zero_size file guard nc look.
  eapply (from_head (fun h=>gz_how h<>COPY));try eassumption.
  intro pad;eapply (GzipFetchCycleAU.run_noncopy resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R m d st lib g fc
    original width fuel deep report layout row enough initial pinned).
  assert (compressed:forall h,gz_how h=GZIP -> gz_how h<>COPY) by (intros h eqn;rewrite eqn;discriminate).
  exact (GzipFetchLookTurnAU.run_in resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R m d st lib g fc
    original width fuel initial pinned look (fun h=>gz_how h<>COPY) compressed).
Qed.

End Public.
