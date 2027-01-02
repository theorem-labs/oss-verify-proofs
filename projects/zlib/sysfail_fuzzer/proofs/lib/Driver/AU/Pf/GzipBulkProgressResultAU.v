(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipReadFileModel GzipReadTurnProgress GzBoundS DslZlibS ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzDpostMonoAU GzDpostSeqAU GzWriteSAU GzReadSAUW2 GzReadSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkProgressJoinAU GzipBulkProgressAU GzipBulkReadLoopAU GzipReadPrefixOutputAU
  GzipAvailFrameAU GzipReadBufferLoopFrameAU GzipGetcInvokeAU GzipRuntimePinAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module P:=GzipBulkProgressAU. Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU.
Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io. Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation tab d lib:=(bmapA (d_blocks d) lib). Local Notation step:=GzipReadFileModel.advance.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=AU.D6A.ImplA.implMDA. Local Notation W:=GzReadSAUW2.blk_mkeepA.
Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type.
Section Result.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (f:nat) (L:AU.AsanW.ABase.alayout) (orig:footprint)
  (entry:word->option byte) (d0:DS) (lb lib0:list block) (fk:list AU.AsanW.ABase.ablock) (lo B p n:Z) (g0:gzst)
  (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation fp:=(gzfpA (tab d0 lib0) p g0).
Local Notation window:=(fun a=>fp a \/ GzReadP.in_buf io n a).
Local Notation exit_:=(Loop.exit D L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Local Notation holds:=(Loop.holds resv D f L orig entry d0 lb lib0 fk lo B p io n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 exit_).
Definition continuing:=GzipBulkProgressJoinAU.continuing f d0 n g0.

Theorem run fuel R m st d lib fc g acc (bytes:list Z) code ms :
  let got:=len acc in let remain:=n-got in let k:=len bytes in let out:=acc++bytes in let T:=Loop.budget d0 d in
  4368<=D -> 0<remain<=32768 -> k<=remain -> n<=32768 -> holds fuel ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> hand m d lib p g ->
  F.post D sp tp L orig lb lib0 fk window lo entry st d m lib fc B R ->
  GzCallAU.gz_lkeepA d0 d lib0 lib -> GzCallAU.gz_bkeepA d0 d lib0 fp -> W g0 g (tab d0 lib0) (tab d lib) ->
  GzReadSAU.buf_bytesA io out m -> (exists suffix,rw_cells img m (io+len out) [CB (Z.to_nat (n-len out)) suffix]) ->
  (P.stopped remain k code=false -> continuing fuel acc bytes g d) ->
  evtF img R (P.outcome resv D T L R m st d lb lib fk lo B p g (io+got) got remain k code ra sp gp tp
    s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc) ms ->
  impl R (lift (GzReadLoopInvP.PROG f fuel remain acc k bytes (code=? -1) g) d) st exit_ ms.
Proof.
  intros got remain k out T depth width fits max ih pre held previous lists blocks maps data tail continues native.
  destruct (GzipReadBufferLoopFrameAU.bounds resv D T L R m st d lb lib fk ra sp tp fc lo B p g depth pre held) as (above & _).
  assert (hi:io+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  eapply (GzipBulkProgressJoinAU.run resv D f L orig entry d0 lb lib0 fk lo B p n g0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    fuel R m st d lib fc g acc bytes code ms [(p+16,p+24);(p+92,p+96)]);first [eassumption|idtac].
  - intros a w lower cap;cbn [disjoint_from];intuition lia.
  - eapply evtF_mono;[exact native|]. intros last (effect & after & strong & writes & mono & route).
    unfold GzipBulkProgressJoinAU.outcome;cbv zeta. split.
    + eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact effect|intros a hit;change (p+16<=a<p+96) in hit;change (p<=a<p+96);lia].
    + exact (conj after (conj strong (conj writes (conj mono route)))).
Qed.
End Result.
