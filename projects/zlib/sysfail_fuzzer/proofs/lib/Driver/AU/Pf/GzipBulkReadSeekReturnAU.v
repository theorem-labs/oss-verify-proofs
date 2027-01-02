(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM ZHooksS DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadSkipW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require gzgets_siteP_prefix GzReadComposeP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU GzReadSAUW2 GzReadSAU GzCallAU ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadSeekFrameAU GzipBulkReadReturnAU
  GzipBulkReadInitialAU GzipGetcRefillModelAU.
Import ListNotations. Local Open Scope Z_scope.
Module Seek:=GzipBulkReadSeekModelAU. Module Frame:=GzipBulkReadSeekFrameAU. Module Loop:=GzipBulkReadLoopAU.
Module Head:=GzipBulkReadHeadAU. Module Init:=GzipBulkReadInitialAU. Module F:=GzipAvailFrameAU.
Module End:=GzipBulkReadReturnAU. Module W:=GzReadSAUW2. Module C:=GzCallAU.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64). Local Notation len xs:=(Z.of_nat (length xs)).
Local Notation block:=(AsanCtrl.aptr*Z*Z)%type. Local Notation DS:=(dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation sk:=gzgets_siteP_prefix.skl.
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Section Return.
Context {rc:runConstT} (resv:list (Z*Z)) (D:Z) (L:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout)
  (R:footprint) (m:word->option byte) (d:DS) (lb lib:list block) (fk:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock)
  (lo B p base n:Z) (g:gzst) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation original:= (gzfpA (bmapA (d_blocks d) lib) p g).
Local Notation tail:= (Loop.exit D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
Definition abi value fc mx last := exists i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 fr,
  last=MS (mkR ra sp gp tp i0 i1 i2 s0 s1 (wz value) b1 b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 i3 i4 i5 i6)
    fr (ret_pc ra) fc None mx (seg_rom img).
Definition result (v:list Z*gzst*DS) sx Rx last :=
  let '(bytes,h,dx):=v in exists mx libx fcx,abi (len bytes) fcx mx last /\
    F.post D sp tp L R lb lib fk (fun a=>original a \/ GzReadP.in_buf base n a) lo m sx dx mx libx fcx B Rx /\
    C.gz_lkeepA d dx lib libx /\ hand mx dx libx p h /\ C.gz_bkeepA d dx lib original /\
    GzReadSAU.buf_bytesA base bytes mx /\ W.blk_mkeepA g h (bmapA (d_blocks d) lib) (bmapA (d_blocks dx) libx) /\
    (exists junk,rw_cells img mx base [CB (Z.to_nat n) junk]) /\ len bytes<=n.
Definition native (v:Z*gzst*DS) sx Rx last :=
  let '(code,h,dx):=v in exists mx libx fcx, Frame.current resv D L R m d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h /\
    ((code= -1 /\ abi 0 fcx mx last) \/ (code=0 /\ gz_skip h=0 /\
      Head.at_head Rx mx lo p base 0 n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fcx last)).
Lemma finish_loop bytes h dx sx Rx last : tail ((bytes,h),dx) sx Rx last ->
  result ((bytes,Loop.finish n bytes h),dx) sx Rx last.
Proof.
  intros (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & fr & fc & mx & libx & machine & frame).
  exists mx,libx,fc. split;[do 15 eexists;exact machine|exact frame].
Qed.
Theorem bind f sf st ms : 0<n<=32768 -> 0<gz_skip g -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  hand m d lib p g -> gz_mode g=GZ_READ -> W.rd_f2sA g d -> GzBoundS.gz_bndU g ->
  impl R (lift (sk f sf g) d) st (fun '((code,h),dx) sx Rx last=>native ((code,h),dx) sx Rx last /\ Seek.facts f d n g code h dx) ms ->
  Loop.holds resv D f L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 tail f ->
  impl R (lift (Seek.Read.read_n n g f sf) d) st result ms.
Proof.
  intros width pending fuel held mode files bounded entered loops.
  eapply (Seek.bind resv R f sf n g d st ms result _ m lib p);[lia|exact pending|exact held|exact mode|exact files|exact entered|].
  intros [code h] dx sx Rx last [(mx & libx & fcx & cur & [[-> failed]|[-> [clear head]]]) facts].
  - apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZliftSKitA.zliftS_idleA (ModelA.amallocD resv) ModelA.afreeD Rx _ ZHooksD.G0 _ ([],h) dx sx);
      [reflexivity|apply evtF_done].
    destruct cur as (_ & _ & held1 & _ & [data suffix] & post & listing & kept & maps).
    cbn [length Z.of_nat] in suffix;rewrite Z.add_0_r,Z.sub_0_r in suffix.
    exists mx,libx,fcx. repeat first [solve [eassumption]|solve [cbn;lia]|split].
  - pose proof cur as (_ & _ & held1 & files1 & _). pose proof facts as (_ & _ & mode1 & _).
    assert (have:0<=gz_have g) by (apply GzReadSkipW.INVW_have_nonneg;exact (Init.read_inputs d lib m p g held mode)).
    destruct (Frame.contents resv D f L R m d lb lib fk lo B p base n g ra sp tp Rx mx sx dx libx fcx h width bounded have clear facts cur)
      as (resources & ticks).
    specialize (loops Rx mx sx dx libx fcx h [] last). cbn [length Z.of_nat] in loops;rewrite Z.sub_0_r in loops.
    assert (site:Loop.ready resv D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 Rx mx sx dx libx fcx h [] last).
    { unfold Loop.ready;cbn [length Z.of_nat];rewrite Z.add_0_r,Z.sub_0_r;exact (conj head resources). }
    specialize (loops width (Init.progress f n dx libx mx p h width fuel held1 mode1 files1) site ticks).
    unfold Seek.remainder. change (0=? -1) with false;cbv beta iota.
    eapply (GzipGetcRefillModelAU.map_result resv Rx _ _ (End.value n) (fun v=>GzReadComposeP.TAIL n v (ZHooksS.hooksS ZHooksD.G0)) (Loop.model f f n [] h) dx sx last result).
    + intros [bytes out] gh;reflexivity.
    + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono;[exact loops|].
      intros [[bytes out] dy] sy Ry machine done;exact (finish_loop bytes out dy sy Ry machine done).
Qed.
End Return.
