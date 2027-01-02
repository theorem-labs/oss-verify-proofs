(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Cells Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2 SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzErrorS StrError DslZlibS ZHooksS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import AddrAUS DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallInstSAU GzDpostMonoAU GzReadSAUW2 GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailAllAU GzipLookReturnedAU GzipDecompRefillFrameAU
  GzipDecompRefillStepsAU GzipGetcReadTraceAU GzipReadRetryReportAU GzipGetcCallerAU GzipGetcIdleAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Steps:=GzipDecompRefillStepsAU.
Module Walk:=Steps.W.
Module N:=Steps.N.
Module C:=GzCallInstSAU.
Module S:=GzReadSAUW2.
Local Notation img:=psegsAUS.
Local Notation wz:=(Z_to_bv 64).
Local Notation pre:=GzipGetcCallerAU.pre.
Local Notation post:=GzipGetcIdleAU.native_post.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation fp d lib p g:=(GzStateBlkA.gzfpA (table d lib) p g).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation prog g:=(fun hk=>GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g).
Local Notation lift resv:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).

Section Caller.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition carried D L R m d lb lib fk tp top lo B p g saved (code:Z) h sx dx Rx mx libx fc':=
  let q:=top-160 in
    post D (wz q) tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fc' B Rx /\
    GzCallAU.gz_lkeepA d dx lib libx /\ GzStateBlkA.gz_in_heapA (table dx libx) h (lb++libx) /\
    S.rd_hpostW2A gd gi snd p (code,h) mx (table dx libx) /\ S.blk_mkeepA g h (table d lib) (table dx libx) /\
    (forall a,p+160<=a<p+172 -> mx (wa a)=m (wa a)) /\
    (forall bo oo k,gz_out g=Some (bo,oo) -> table d lib bo=Some k -> forall a,ab3_addr k<=a<ab3_addr k+ab3_size k -> mx (wa a)=m (wa a)) /\
    rw_cells img mx q saved /\ N.nrl_fpA Rx 160 top /\
    (forall site T,bv_unsigned site mod 2=0 -> DState.d_alloc_n dx+T<2^31 ->
      pre resv D T L Rx mx sx dx lb libx fk site (wz q) tp fc' lo B /\ pin mx tp).

Definition returned D L R m d lb lib fk gp tp top lo B p g cap mid prev saved code h gs:=
  (fun '(v,dx) sx Rx last=>v=(code,h) /\ DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
      DState.d_alloc_n dx=ZHooksS.gs_tick gs /\ DslZlibS.zt_sys (DState.d_t dx)=ZHooksS.gs_sys gs /\
      DslZlibS.zt_errno (DState.d_t dx)=ZHooksS.gs_errno gs /\
      exists u0 u1 u2 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx libx,
        Steps.reached p cap mid prev gp tp u0 u1 u2 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top code h last /\
        carried D L R m d lb lib fk tp top lo B p g saved code h sx dx Rx mx libx fc').

Theorem call D L R m st d lb lib fk ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc
  top lo B p g cap mid prev saved code h gs :
  let q:=top-160 in
  208+GzStackDepthsSA.GZERROR_STACK_SA<=D ->
  pre resv D GzReadP.GZAVAIL_TICKS_S L R m st d lb lib fk Steps.link (wz q) tp fc lo B ->
  pin m tp -> N.nrl_geoA 160 top lo -> N.nrl_fpA R 160 top ->
  top<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.al_top L ->
  rw_cells img m q saved -> Z.of_nat (cells_size saved)=160 ->
  0<=p<2^64 -> rep m (table d lib) p g -> GzStateBlkA.gz_in_heapA (table d lib) g (lb++lib) ->
  GzReadM.gz_rhinv g -> GzReadRun.gz_wq g -> GzReadRun.gz_ui g -> GzReadRun.gz_rdWB g ->
  0<gz_size g -> gz_how g<>COPY -> gz_avail_in g=0 ->
  (prog g) (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d)=Prog.MRet ((code,h),gs) ->
  code= -1 \/ code=0 -> DState.d_alloc_n d<=ZHooksS.gs_tick gs ->
  impl R (lift resv (prog g) d) st
    (returned D L R m d lb lib fk gp tp top lo B p g cap mid prev saved code h gs)
    (Walk.gdc_at_msAU (AddrAUS.f_gz_decomp+192) p cap mid prev ra gp tp t0 t1 t2
       a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr fc m top).
Proof.
  intros q deep entry pinned place frame ceiling before saved_size pointer physical owned rh wq ui wb size nc empty model codes tick.
  destruct (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p g
      (proj1 (proj1 entry)) physical rh) as (_ & hfp & _).
  pose proof (proj1 (Steps.fields m (table d lib) p g R top physical rh frame hfp)) as read. rewrite empty in read.
  unfold impl; eapply ITreeAU2.implF_evtF.
  - exact (Walk.gz_decomp_loop_avail_walkAU mid prev ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
        t3 t4 t5 t6 fr fc m p cap R top read).
  - intros at_call ->.
    pose proof (GzipAvailAllAU.call resv D p g a1 a2 deep L R d st lb lib fk m Steps.link (wz q) gp tp
        t0 t1 t2 (wz p) (wz (-2)) (wz p) a1 a2 a3 a4 a5 a6 a7 (wz (p+168)) mid (wz (p+144)) (wz (p+136))
        (wz (shadow_of p+18)) prev (wz (-3)) (wz SHB) (wz cap) (wz (shadow_of p+21)) t3 t4 t5 t6 fr fc lo B
        (conj (wa_unsigned _ pointer) (conj eq_refl eq_refl)) entry physical owned
        (conj rh (conj size (conj wq (conj ui nc)))) Logic.I pinned ltac:(contradiction) ltac:(contradiction)) as called.
    pose proof (GzipGetcReadTraceAU.observe R (lift resv (prog g)) d st _ _ _
        (GzLiftSeqP.gzl_lift_leaves (ModelA.amallocD resv) ModelA.afreeD _ ZHooksD.G0 (prog g) d (code,h) gs model) called) as traced.
    unfold impl in traced. eapply SysStepF.implF_epost_evtF;[exact traced|].
    intros [[[v z] dx] sx] Rx ms [native (same & sched & cfg & count & sys & errno_)].
    cbn [fst snd] in same,sched,cfg,count,sys,errno_. injection same as -> ->.
    destruct native as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' & mx & libx &
      -> & effects & kept & live & _ & repr & blocks & cursor & output).
    assert (after:post D (wz q) tp L R lb lib fk (fp d lib p g) lo m sx dx mx libx fc' B Rx).
    { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact effects|intros a [used|bad];[exact used|contradiction]]. }
    destruct (GzipDecompRefillFrameAU.restore resv D GzReadP.GZAVAIL_TICKS_S L R Rx m st d lb lib fk Steps.link tp fc lo B
       p g top saved sx dx mx libx fc' place ceiling entry physical owned before saved_size after) as [saved' frame'].
    destruct (proj1 after) as (_ & _ & _ & _ & new_heap & _).
    destruct (GzipLookReturnedAU.fields L Rx mx (ModelA.psa_m sx) (DState.d_blocks dx) lb libx fk p h
      new_heap (proj1 (proj1 repr)) (proj2 (proj1 repr))) as (_ & new_fp & _).
    assert (return_pc:ret_pc Steps.link=Steps.link).
    { unfold Steps.link;apply ret_pc_even;split;vm_compute;congruence || reflexivity. }
    rewrite return_pc. eapply evtF_mono.
    + exact (Steps.run (table dx libx) Rx p cap mid prev gp tp u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc' mx top code h
        codes (proj1 (proj1 repr)) (proj2 (proj1 repr)) frame' new_fp).
    + intros last reached. cbn [returned fst snd]. split;[reflexivity|]. split;[exact sched|]. split;[exact cfg|]. split;[exact count|].
      split;[exact sys|]. split;[exact errno_|]. do 17 eexists.
      refine (conj reached (conj after (conj kept (conj live (conj repr (conj blocks (conj cursor
          (conj output (conj saved' (conj frame' _)))))))))).
      intros site T aligned budget. pose proof (proj1 (proj2 entry)) as thread;subst tp.
      eapply (GzipReadRetryReportAU.next_budget resv D GzReadP.GZAVAIL_TICKS_S T L R Rx m mx st sx d dx lb lib libx fk
        Steps.link (wz q) fc fc' lo B p g 0 site);try assumption.
      * change (208+32768<=D) in deep;lia.
      * lia.
      * eapply (GzipGetcReadTraceAU.returned_handle d lib m p [] g).
        -- split;[exact (conj physical rh)|]. split;[exact wq|]. split;[exact ui|contradiction].
        -- destruct owned as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct]. intros id present.
           destruct (members id present) as (k & hit & _). exists k;split;[exact hit|eapply bmapA_In;exact hit].
        -- exact wb.
      * eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact after|intros a used;now left].
      * lia.
Qed.
End Caller.
