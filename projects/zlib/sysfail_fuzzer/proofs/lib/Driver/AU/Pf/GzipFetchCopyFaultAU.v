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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipFetchCyclePublicAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module S:=GzipFetchCycleStateAU. Module F:=S.F. Module Base:=S.Base. Module W:=GzReadSAUW2.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation DS:=(DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Section Public.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:Base.alayout) (lb:list block) (fk:list Base.ablock) (lo B p:Z)
 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word)
 (R:footprint) (m:word->option byte) (d:DS) (st:ModelA.PStateA) (lib:list block) (g:gzst) (fc:bv 32).
Local Notation ticks:=GzReadPW2.GZFETCH_TICKS_W.
Local Notation window:=(fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.no_buf a).

Theorem finish sx dx Rx mx libx fcx h code u0 u1 u2 y1 y2 y3 y4 y5 y6 y7 u3 u4 u5 u6 fr :
  F.pre resv D ticks L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  F.post D sp tp L R lb lib fk (fun a=>GzStateBlkA.gzfpA (table d lib) p g a \/ GzReadP.in_buf AddrAUS.d_sc_io 0 a)
    lo m sx dx mx libx fcx B Rx ->
  GzCallAU.gz_bkeepA d dx lib (GzStateBlkA.gzfpA (table d lib) p g) -> GzCallAU.gz_lkeepA d dx lib libx ->
  gz_self h=gz_self g -> (forall id,In id (gz_blks h) -> In id (gz_blks g) \/ DState.d_alloc_n d<=Z.of_N id) ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> S.Chain.Blocks.fresh_blocks d dx ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
  hand mx dx libx p h -> gz_mode h=GZ_READ -> W.rd_f2sA h dx ->
  GzipFetchCyclePublicAU.result D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d lib g
    (code,h) dx sx Rx (MS (mkR ra sp gp tp u0 u1 u2 s0 s1 (wz code) y1 y2 y3 y4 y5 y6 y7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
      fr (ret_pc ra) fcx None mx (seg_rom img)).
Proof.
  intros parent initial after kept lists self ids clocks fresh sch cfg final mode file.
  apply (GzipFetchCyclePublicAU.publish resv D L lb fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 R m d st lib g fc parent initial).
  do 17 eexists;exists libx;split;[reflexivity|]. split.
  - split.
    + split;[now exists fcx|]. split.
      * intros id obj old. destruct (kept id obj old) as [same|hit];[now left|right;intros;left;eapply hit;eassumption].
      * exact (conj lists (conj self (conj ids clocks))).
    + exact (conj fresh (conj sch (conj cfg (proj1 (proj2 after))))).
  - exact (conj final (conj mode (conj file (GzipGetcInvokeAU.msgok mx dx libx p h final)))).
Qed.
End Public.
