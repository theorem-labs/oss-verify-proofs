(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadRun GzReadM GzReadFuelSPf GzBoundS ZHooksS GzReadRunPf GzipFetchLookProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchCycleHeadAU GzipFetchDecompFrameAU GzipFetchDecompAfterAU GzipFetchDecompBindAU GzipFetchLookCalleeAU GzipFetchLookDispatchAU.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipFetchCycleStateAU. Module F:=S.F. Module Loop:=S.Loop. Module Base:=S.Base.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Module Callee:=GzipFetchLookCalleeAU. Module Dispatch:=GzipFetchLookDispatchAU.
Section Cycle.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock) (lo B p:Z)
 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (pad:list byte)
 (R0:footprint) (m0:word->option byte) (d0:DS) (st0:ModelA.PStateA) (lib0:list block) (g0:gzst) (fc0:bv 32).
Local Notation trace:=(S.Chain.chain D L lb fk lo B p sp tp R0 m0 d0 lib0 g0).
Local Notation ready:=(S.ready D L lb fk lo B p ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0).
Local Notation output:=(S.result D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R0 m0 d0 lib0 g0).
Local Notation final:=(fun '(v,dx) sx Rx last=>output v dx sx Rx last).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation site:=Dispatch.link. Local Notation top:=(bv_unsigned sp).
Local Notation q:=(top-192).
Local Notation saved:=(CB 88 pad::GzipReadFrameAU.grd_savedA s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra).
Hypothesis original:F.pre resv D ticks L R0 m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B.
Hypothesis width:192<D.
Variable fuel:nat.
Hypothesis initial:hand m0 d0 lib0 p g0.
Hypothesis pinned:pin m0 tp.
Local Notation branch:=(GzipFetchCycleHeadAU.branch resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
  pad R0 m0 d0 lib0 g0 fuel).
Hypothesis look:forall g a1 a2 start,gz_how g=LOOK -> Callee.service resv (D-192) p g a1 a2 start (fun _=>True).
Theorem run_in (allowed:gzst->Prop) (include_:forall h,gz_how h=GZIP -> allowed h):
  GzipFetchCycleHeadAU.branch_in resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0 fuel allowed (fun g=>gz_how g=LOOK).
Proof.
  intros n ih R m st d lib g fc previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
     a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr active how regs.
  pose proof active as (history & current & file & fj & zero & measure & allowance & low & upper & _ & frame & slots & geo & foot).
  pose proof fj as ((rh & msg) & (wb & wq & ui) & wf & _).
  pose proof original as [_ (_ & _ & even & _ & _ & _ & _ & _ & room0 & _)]. change (DState.d_alloc_n d0+9<2^31) in room0.
  assert (limit:DState.d_alloc_n d+5<2^31) by (pose proof (GzReadRunPf.phi_range g0);pose proof (GzReadRunPf.phi_range g);lia).
  destruct (S.next_pre resv D L lb fk lo B p ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 st0 lib0 g0 fc0 original width
    _ R m st d lib g fc ra active initial pinned even) as (parent & pin0).
  pose proof parent as [(heap & _) (_ & _ & _ & _ & _ & _ & _ & nonnegative & _ & _ & (old & unique) & _)].
  pose proof current as [[physical _] live].
  destruct (GzipLookReturnedAU.fields L R m (ModelA.psa_m st) (DState.d_blocks d) lb lib fk p g heap physical rh)
    as (block_ & ptrfp & below & mode & _).
  assert (ptr:bv_unsigned (wz p)=p).
  { destruct block_ as (_ & _ & range_). unfold amem_rng,HIGHMEM_LO,SHB in range_;apply wa_unsigned;lia. }
  assert (owned:GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) lib) g (lb++lib)).
  { destruct live as (ids & members & distinct);split;[exact ids|]. split;[|exact distinct].
    intros id found;destruct (members id found) as (obj & hit & inside);exists obj;split;[exact hit|apply in_or_app;now right]. }
  pose proof (GzipFetchDecompCallAU.push_to resv 4 4 site D L R m st d lb lib fk ra sp tp fc lo B eq_refl (Z.le_refl _) width parent) as child.
  unfold impl;eapply SysStepF.implF_from_evtF;eapply evtF_mono.
  - eapply Dispatch.enter;[exact regs|exact block_|exact ptrfp|now rewrite how in mode|exact (proj1 foot)].
  - intros first ->.
    eapply (GzipFetchDecompBindAU.bind_look resv R fuel n g d st _ final _);[exact how|exact wf|exact (conj (conj rh zero) msg)|exact (conj wb (conj wq ui))| |].
    + destruct (GzipFetchLookProgress.leaves (ModelA.amallocD resv) ModelA.afreeD g d fj zero how nonnegative limit old unique) as (progress & fresh & kept).
      eapply (GzipGetcReadTraceAU.observe R _ d st _ _ (fun _ dx=>Callee.Area.kept_blocks d dx g) kept).
      eapply (GzipGetcReadTraceAU.observe R _ d st _ _ (fun _ dx=>Callee.Area.fresh_blocks d dx) fresh).
      eapply (GzipGetcReadTraceAU.observe R _ d st _ _ (fun r dx=>GzipFetchLookProgress.returned d dx g r) progress).
      exact (look g a1 a2 m how L R d st lb lib fk m site (wz q) gp tp t0 t1 t2 (wz p) c1 (wz p) a1 a2 a3 a4 a5 a6 a7
        c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 t3 t4 t5 t6 fr fc lo B (conj ptr (conj eq_refl eq_refl)) child physical owned
        (conj (conj rh zero) (conj wq (conj ui (conj msg (conj wb (conj how upper)))))) (conj file I) (conj pin0 (Callee.initial m)) ltac:(contradiction) ltac:(contradiction)).
    + intros [code h] dx sx Rx ms [[[outcome progress] fresh] kept].
      destruct outcome as (u0 & u1 & u2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & u3 & u4 & u5 & u6 & fr' & fx & mx & libx & -> &
        called & lists & allocated & file1 & hp & mapped & message & bounded & region).
      cbn [fst snd] in *.
      destruct progress as (status & pos & skip & self & owners & sch & cfg & spent & descend). cbn [fst snd] in pos,skip,descend.
      destruct (GzipFetchLookReturnAU.restore_at resv 4 D L R Rx m m mx st sx d dx lb lib libx fk ra sp tp fc fx lo B p g saved
        width parent current (munch_refl _ _) (wmono_refl _ _) frame eq_refl called) as (saved1 & geo1 & foot1 & valid & stack & outer).
      assert (locals:Loop.locals p q mx).
      { unfold Loop.locals in slots |- *;repeat match type of slots with _ /\ _=>let one:=fresh "slot" in destruct slots as [one slots] end.
        repeat match goal with |- _ /\ _=>split end.
        all:eapply (GzipFetchDecompFrameAU.inside_frame m mx q saved);[exact frame|exact saved1|eassumption|lia|].
        all:cbn [cells_size csize GzipReadFrameAU.grd_savedA];lia. }
      assert (live1:GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks dx) libx) h libx).
      { destruct allocated as (ids & members & distinct);split;[exact ids|]. split;[|exact distinct].
        intros id found;destruct (members id found) as (obj & hit & inside);exists obj;split;[exact hit|eapply bmapA_In;exact hit]. }
      pose proof (GzipGetcReadTraceAU.returned_handle dx libx mx p [] h hp live1 bounded) as hand1.
      pose proof (proj2 (proj1 hp)) as rh1.
      pose proof (proj1 outer) as (_ & _ & _ & _ & native_heap & relation & _).
      pose proof (GzipGetsFetchFrameAU.kept D 4 R L m st d lb lib fk ra sp tp fc lo B resv p g dx libx h
        parent current relation live1 self fresh kept) as named.
      assert (history1:trace Rx mx sx dx libx fx h).
      { eapply (S.extend resv D L lb fk lo B p ra sp tp R0 m0 d0 st0 lib0 g0 fc0 original width);try eassumption.
        intros id e hit;destruct (named id e hit) as [same|freed];[now left|right].
        intros obj member key a in_obj;left;exact (freed obj member key a in_obj). }
      eapply (GzipFetchDecompAfterAU.look resv p top lo Rx mx ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp tp
        u0 u1 u2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr' fx L sx dx lb libx fk fuel n code h pad final).
      all:try first [eassumption|exact (proj1 (proj1 hp))|exact native_heap].
      * intros v _;rewrite Z_to_bv_bv_unsigned;do 18 eexists;split;[reflexivity|exact (conj history1 (conj hand1 (conj (proj1 rh1) (conj file1 message))))].
      * intros x y k ok changed have more regs1.
        destruct (descend ok changed have more) as (gzip & size & fj1 & smaller & cost).
        assert (low1:GzBoundS.gz_lowU h) by (change (0<=gz_skip h /\ 0<=gz_pos h+gz_have h);change (0<=gz_skip g /\ 0<=gz_pos g+gz_have g) in low;lia).
        assert (sum1:GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) by (unfold GzBoundS.gz_sum in *;lia).
        eapply ih;[|exact (include_ h gzip)|exact regs1].
        split;[exact history1|]. split;[exact hand1|]. split;[exact file1|]. split;[exact fj1|]. split;[exact have|].
        split;[rewrite Nat2Z.inj_succ in measure;lia|]. split;[lia|]. split;[exact low1|]. split;[exact sum1|]. split;[intros;lia|].
        exact (conj saved1 (conj locals (conj geo1 foot1))).
Qed.
Theorem run:branch (fun g=>gz_how g=LOOK).
Proof. exact (run_in (fun _=>True) (fun _ _=>I)). Qed.
End Cycle.
