(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA DslZlibS GzReadRun GzReadM GzReadFuelSPf GzBoundS ZHooksS GzipFetchDecompProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchDecompFrameAU GzipFetchDecompCallAU
  GzipFetchDecompAfterAU GzipFetchDecompBindAU GzipDecompOutAU.
Import ListNotations. Local Open Scope Z_scope.
Module Restore:=GzipFetchDecompFrameAU. Module F:=Restore.F. Module Issue:=Restore.Issue. Module Loop:=Restore.Loop.
Module Base:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Bind:=GzipFetchDecompBindAU. Module W:=GzReadSAUW2.
Module Progress:=GzipFetchDecompProgress. Module Area:=GzipGetsNativeFetchAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation window d lib p g:=(fun a=>GzStateBlkA.gzfpA (tab d lib) p g a \/ GzReadP.no_buf a).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Section Turn.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock)
   (lo B p:Z) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
   (pad:list byte) (R:footprint) (m:word->option byte) (d:DS) (st:ModelA.PStateA) (lib:list block) (g:gzst) (fc:bv 32).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation top:=(bv_unsigned sp). Local Notation q:=(top-192).
Local Notation saved:=(CB 88 pad::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Local Notation ticks:=GzReadPW2.GZDECOMP_TICKS_W.
Definition change Rx final dx sx libx fx code bytes h :=
  F.post D sp tp L R lb lib fk (window d lib p g) lo m sx dx final libx fx B Rx /\
  GzCallAU.gz_bkeepA d dx lib (window d lib p g) /\ GzCallAU.gz_lkeepA d dx lib libx /\
  Area.fresh_blocks d dx /\ DState.d_alloc_n d<=DState.d_alloc_n dx /\
  DState.d_sched32 dx=DState.d_sched32 d /\ DState.d_cfg dx=DState.d_cfg d /\
  W.blk_mkeepA g h (tab d lib) (tab dx libx) /\ hand final dx libx p h /\ gz_mode h=GZ_READ /\
  W.rd_f2sA h dx /\ GzReadRun.gz_msgok h /\ gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\
  LazyCallRegion.agrees img Area.destination m final /\ Progress.returned d dx g (code,bytes,h).
Definition finish (P:((Z*gzst)*DS)->ModelA.PStateA->footprint->machine_state->Prop) := forall code bytes h dx sx Rx mx libx fx
  u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr,
  change Rx mx dx sx libx fx code bytes h -> (code= -1 \/ code=0) ->
  P ((code,h),dx) sx Rx (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz code) y1 y2 y3 y4 y5 y6 y7
     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6) fr (ret_pc ra) fx None mx (seg_rom img)).
Definition repeat_at f n P := forall bytes h dx sx Rx mx libx fx u0 u1 u2 k1 x y y2 y3 y4 y5 y6 y7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 u3 u4 u5 u6 fr,
  change Rx mx dx sx libx fx 0 bytes h -> Progress.again h ->
  rw_cells img mx q saved -> Loop.locals p q mx -> Loop.registers p k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 ->
  GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA Rx 192 top ->
  (forall t site,bv_unsigned site mod 2=0 -> DState.d_alloc_n dx+t<2^31 ->
     F.pre resv D t L Rx mx sx dx lb libx fk site sp tp fx lo B /\ pin mx tp) ->
  impl Rx (lift (GzFetchModelP.floop f n h) dx) sx P (MS (mkR Issue.link (wz q) gp tp u0 u1 u2 (wz p) k1 x y y2 y3 y4 y5 y6 y7
    k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 u3 u4 u5 u6) fr (wz (AddrAUS.f_gz_fetch+324)) fx None mx (seg_rom img)).
Theorem run T f n P previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr :
  192<D -> ticks<=T ->
  GzipDecompOutAU.Iter.Native.INFZ_STACK_A<=D-192-160 ->
  208+GzStackDepthsSA.GZERROR_STACK_SA<=D-192-160 ->
  GzipFetchLayoutAU.required L fk -> In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  (GzReadM.GZ_RD_FUEL<=f)%nat -> GzReadFuelSPf.fj g (ZHooksS.gs0 d) -> gz_have g=0 -> gz_how g=GZIP ->
  GzBoundS.gz_lowU g -> GzBoundS.gz_sum g<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP -> W.rd_f2sA g d ->
  GzRdOpsNrLeafPfAU.nrl_geoA 192 top lo -> GzRdOpsNrLeafPfAU.nrl_fpA R 192 top ->
  Loop.registers p c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 -> Loop.locals p q m -> rw_cells img m q saved ->
  finish P -> repeat_at f n P ->
  impl R (lift (GzFetchModelP.floop f (S n) g) d) st P
    (MS (mkR previous (wz q) gp tp t0 t1 t2 (wz p) c1 a0 a1 a2 a3 a4 a5 a6 a7 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6)
      fr (wz (AddrAUS.f_gz_fetch+324)) fc None m (seg_rom img)).
Proof.
  intros depth time inflate_depth refill_depth layout row parent pin0 initial fuel invariant empty gzip low sum file geo foot regs locals frame stop next.
  pose proof invariant as ((rh & msg) & work & sys & _). pose proof initial as [[rep rest] live].
  pose proof (GzipFetchDecompCallAU.push_at resv T D L R m st d lb lib fk ra sp tp fc lo B time depth parent) as entry.
  pose proof parent as [(hp & _ & _ & _ & _ & _ & _ & _ & floor & _) (_ & _ & _ & _ & _ & _ & _ & nonnegative & room & _)].
  destruct (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p g hp rep rh) as (_ & _ & below & _).
  change (ATOP+4096<=lo) in floor.
  assert (positive:0<p<2^64).
  { pose proof rep as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & (self & hit & addr & _) & _).
    assert (listed:In (GzCallAU.to_ablockS self) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
    pose proof (Restore.C.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ hp listed) as lower.
    change (AddrAUS.img_hi<=ab3_addr self) in lower. change (ab3_addr self=p) in addr.
    pose proof (@ATOP_hi rc);assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);lia. }
  assert (owned:GzStateBlkA.gz_in_heapA (tab d lib) g (lb++lib)).
  { destruct live as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct]. intros id found.
    destruct (members id found) as (b & mapped & member);exists b;split;[exact mapped|apply in_or_app;now right]. }
  unfold impl;eapply SysStepF.implF_from_evtF;eapply evtF_mono.
  - eapply (Issue.call resv (fun _=>False) ltac:(tauto) (fun _ (_:unit)=>True) ltac:(unfold LazyCallRegion.local_to;intros;exact I) tt (D-192) ticks L R m st d lb lib fk top tp fc lo B p g
     previous gp t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr);first [eassumption|lia|exact I].
  - intros ms (start & b1 & bo & oo & obj & -> & child & pin1 & phys & output & hit & cursor & capacity & slots & _ & writes & mono & issued).
    assert (saved1:rw_cells img start q saved).
    { eapply rw_cells_transport;[exact frame|exact writes|exact mono|]. pose proof (proj1 geo) as over.
      cbn [Issue.Dispatch.writes disjoint_from];split;[right;lia|split;[right;lia|exact I]]. }
    eapply (Bind.bind resv R f n g d st);[exact gzip|exact sys|exact (conj (conj rh empty) msg)|exact work| |].
    + eapply (GzipGetcReadTraceAU.observe R (lift (Bind.decompress f g)) d st _ _ (fun r dx=>Progress.returned d dx g r)).
      * eapply Progress.leaves;first [eassumption|change (DState.d_alloc_n d+T<2^31) in room;change (4<=T) in time;lia].
      * eapply (GzipDecompOutAU.call resv (D-192) L R d st lb lib fk start Issue.link (wz q) gp tp t0 t1 t2 (wz p) c1 (wz p) b1 a2 a3 a4 a5 a6 a7
          c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6 fr fc lo B p g f bo oo obj);
          first [eassumption|exact (proj1 layout)|exact (proj2 layout)|exact (conj rh empty)|apply wa_unsigned;lia].
    + intros [[code bytes] h] dx sx Rx ms [[result current_file] progress].
      destruct result as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & frx & fx & final & libx & -> &
        called & kept & lists & fresh & spent & sched & cfg & ownedx & mapped & current & message & status & pos & skip & read).
      destruct (Restore.restore resv T D L R Rx m m start final st sx d dx lb lib libx fk ra sp tp fc fx lo B p g saved depth parent pin0 initial
        eq_refl (munch_refl _ _) (wmono_refl _ _) frame issued saved1 slots called sched cfg spent)
        as (restored & locals' & geo' & foot' & valid & stack & outer & region & budget).
      cbn [fst snd] in *.
      assert (effects:change Rx final dx sx libx fx code bytes h).
      { split;[exact outer|]. split.
        - intros id e found;destruct (kept id e found) as [old|released];[now left|right].
          intros k member key a band;destruct (released k member key a band) as [touch|zero];[now left|unfold GzReadP.in_buf in zero;lia].
        - exact (conj lists (conj fresh (conj spent (conj sched (conj cfg (conj mapped (conj current (conj read (conj current_file
            (conj message (conj pos (conj skip (conj region progress))))))))))))). }
      pose proof ((proj1 (proj2 (proj1 current))) read) as (rhx & _).
      eapply (GzipFetchDecompAfterAU.run resv p top lo Rx final ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp
        u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 frx fx L sx dx lb libx fk f n code bytes h pad P).
      all:try first [eassumption|exact (proj1 (proj1 current))|exact (proj1 (proj2 (proj2 (proj2 (proj2 (proj1 outer))))))].
      * intros v stack';rewrite Z_to_bv_bv_unsigned;eapply stop;eassumption.
      * intros x y k -> zero active regs';eapply next;first [eassumption|exact (conj zero active)].
Qed.
End Turn.
