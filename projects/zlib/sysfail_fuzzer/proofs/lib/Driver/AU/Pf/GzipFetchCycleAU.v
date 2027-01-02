(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Cells MState Frame Step Tac Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadRun GzReadM GzReadFuelSPf GzBoundS ZHooksS GzipFetchDecompProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchModelP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchDecompTurnAU GzipFetchCycleStateAU GzipFetchCycleHeadAU.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipFetchCycleStateAU. Module F:=S.F. Module Loop:=S.Loop. Module Base:=S.Base.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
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
Hypothesis original:F.pre resv D ticks L R0 m0 st0 d0 lb lib0 fk ra sp tp fc0 lo B.
Hypothesis width:192<D.
Lemma advance R m st d lib fc g Rx mx sx dx libx fx code bytes h :
  trace R m st d lib fc g ->
  GzipFetchDecompTurnAU.change D L lb fk lo B p sp tp R m d lib g Rx mx dx sx libx fx code bytes h ->
  trace Rx mx sx dx libx fx h /\ hand mx dx libx p h /\ gz_mode h=GZ_READ /\ S.W.rd_f2sA h dx /\ GzReadRun.gz_msgok h /\
    gz_pos h=gz_pos g /\ gz_skip h=gz_skip g /\ GzipFetchDecompProgress.returned d dx g (code,bytes,h).
Proof.
  intros earlier (after & kept & lists & fresh & spent & schedule & config & mapped & current & mode & file & msg & pos & skip & region & progress).
  pose proof progress as (self & owners & _);cbn [snd] in self,owners.
  split;[eapply (S.extend resv D L lb fk lo B p ra sp tp R0 m0 d0 st0 lib0 g0 fc0 original width);eassumption|].
  exact (conj current (conj mode (conj file (conj msg (conj pos (conj skip progress)))))).
Qed.
Variable fuel:nat.
Definition head:=GzipFetchCycleHeadAU.head resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0 fuel.
Definition branch:=GzipFetchCycleHeadAU.branch resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0 fuel.
Hypothesis deep:GzipDecompOutAU.Iter.Native.INFZ_STACK_A<=D-192-160.
Hypothesis report:208+GzStackDepthsSA.GZERROR_STACK_SA<=D-192-160.
Hypothesis layout:GzipFetchLayoutAU.required L fk.
Hypothesis row:In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L).
Hypothesis enough:(GzReadM.GZ_RD_FUEL<=fuel)%nat.
Hypothesis initial:hand m0 d0 lib0 p g0.
Hypothesis pinned:pin m0 tp.
Lemma gzip_in allowed (include_:forall h,gz_how h<>COPY -> allowed h) :
  GzipFetchCycleHeadAU.branch_in resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0 fuel allowed (fun g=>gz_how g=GZIP).
Proof.
  intros n ih R m st d lib g fc previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
     a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr active how regs.
  pose proof active as (history & current & file & fj & empty & measure & allowance & low & upper & zero_size & frame & locals & geo & cover).
  pose proof original as [_ (_ & _ & even & _)].
  destruct (S.next_pre resv D L lb fk lo B p ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 st0 lib0 g0 fc0 original width
    _ R m st d lib g fc ra active initial pinned even) as (pre & pin_).
  eapply (GzipFetchDecompTurnAU.run resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
     pad R m d st lib g fc 4 fuel n final previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr);
     try first [eassumption|apply Z.le_refl].
  - intros code bytes h dx sx Rx mx libx fx u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr' change status.
    destruct (advance R m st d lib fc g Rx mx sx dx libx fx code bytes h history change) as (chain & hand1 & mode & file1 & msg & _).
    do 18 eexists;split;[reflexivity|exact (conj chain (conj hand1 (conj mode (conj file1 msg))))].
  - intros bytes h dx sx Rx mx libx fx u0 u1 u2 k1 x y y2 y3 y4 y5 y6 y7 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 u3 u4 u5 u6 fr' change repeat saved' locals' regs' geo' foot' _.
    destruct (advance R m st d lib fc g Rx mx sx dx libx fx 0 bytes h history change) as (chain & hand1 & mode & file1 & msg & pos & skip & _ & _ & size & noncopy & descend).
    destruct (descend ltac:(discriminate) repeat) as [fj1 [smaller spent]]. cbn [fst snd] in smaller,spent,size.
    pose proof (proj1 repeat) as have.
    assert (low1:GzBoundS.gz_lowU h) by (change (0<=gz_skip h /\ 0<=gz_pos h+gz_have h);change (0<=gz_skip g /\ 0<=gz_pos g+gz_have g) in low;lia).
    assert (sum1:GzBoundS.gz_sum h<=GzBoundS.GZ_BND+GzBoundS.GZ_STEP) by (unfold GzBoundS.gz_sum in *;lia).
    eapply ih;[|exact (include_ h noncopy)|exact regs'].
    split;[exact chain|]. split;[exact hand1|]. split;[exact file1|]. split;[exact fj1|]. split;[exact have|].
    split;[rewrite Nat2Z.inj_succ in measure;lia|]. split;[lia|]. split;[exact low1|]. split;[exact sum1|]. split;[intros;lia|].
    exact (conj saved' (conj locals' (conj geo' foot'))).
Qed.
Lemma gzip : branch (fun g=>gz_how g=GZIP).
Proof. exact (gzip_in (fun _=>True) (fun _ _=>I)). Qed.
Theorem induct allowed :
  (forall h,gz_how h<>COPY -> allowed h) ->
  GzipFetchCycleHeadAU.branch_in resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0 fuel allowed (fun g=>gz_how g=LOOK) ->
  GzipFetchCycleHeadAU.branch_in resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0 fuel allowed (fun g=>gz_how g=COPY /\ allowed g) ->
  forall n,head n allowed.
Proof.
  intros include_ look copy n. induction n as [|n ih].
  - intros R m st d lib g fc previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr
      (_ & _ & _ & fj & _ & measure & _) _ _. exfalso;pose proof (GzReadFuelSPf.fm_nonneg g _ fj);lia.
  - intros R m st d lib g fc previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr active ok regs.
    pose proof active as (_ & _ & _ & ((rh & _) & _) & _).
    destruct (proj1 (proj2 rh)) as [raw|[direct|compressed]].
    + eapply (look n ih);eassumption.
    + eapply (copy n ih);first [eassumption|exact (conj direct ok)].
    + eapply (gzip_in allowed include_ n ih);eassumption.
Qed.
Theorem run : branch (fun g=>gz_how g=LOOK) -> branch (fun g=>gz_how g=COPY) -> forall n,head n (fun _=>True).
Proof.
  intros look copy;eapply induct;[exact (fun _ _=>I)|exact look|].
  intros n ih R m st d lib g fc previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr ready [direct _] regs.
  eapply (copy n ih);eassumption.
Qed.
Theorem run_noncopy :
  GzipFetchCycleHeadAU.branch_in resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 pad R0 m0 d0 lib0 g0 fuel (fun h=>gz_how h<>COPY) (fun g=>gz_how g=LOOK) ->
  forall n,head n (fun h=>gz_how h<>COPY).
Proof.
  intros look;eapply induct;[exact (fun _ nc=>nc)|exact look|].
  intros n ih R m st d lib g fc previous t0 t1 t2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 fr ready [direct nc] regs;contradiction.
Qed.
End Cycle.
