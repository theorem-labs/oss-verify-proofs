(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Walk Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU GzReadSAUW2 GzCallInstSAU GzCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadLoopAU GzipBulkReadStartAU GzipBulkReadInitialAU GzipBulkReadReturnAU
  GzipGetcInvokeAU GzipGetcByteBufferAU GzipBulkReadDestinationAU GzipFetchLayoutAU.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.GzipGetcIndexedInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Init:=GzipBulkReadInitialAU. Module Result:=GzipBulkReadReturnAU.
Module F:=GzipAvailFrameAU. Module W:=GzReadSAUW2. Module Dst:=GzipBulkReadDestinationAU.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module Invoke:=GzipGetcIndexedInvokeAU.
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation fake fb:=(B.mkABlock (B.ABFake 0) fb 64). Local Notation wz:=(Z_to_bv 64).
Section Byte.
Context {rc:runConstT} (resv:list (Z*Z)).
Definition service D : Prop := forall g f L R m d st lb lib fk lo B p fb ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc,
  (GzReadM.GZ_RD_FUEL<=f)%nat -> GzipFetchLayoutAU.required L (fake fb::fk) -> Dst.placed m (fake fb::fk) B (fb+32) 1 ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L R m st d lb lib (fake fb::fk) ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g -> GzBoundS.gz_bndU g -> W.rd_f2sA g d ->
  forall fuel,Loop.holds resv D f L R m d lb lib (fake fb::fk) lo B p (fb+32) 1 g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L R m d lb lib (fake fb::fk) lo B p (fb+32) 1 g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fuel.
Lemma buffer D L R m st d lb lib fk lo B p g fb ra sp tp fc :
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L R m st d lb lib (fake fb::fk) ra sp tp fc lo B -> hand m d lib p g ->
  0<fb -> fb mod 64=0 -> B.ablk fb (fb+64) -> GzipGetcByteBufferAU.marked m fb -> ATOP<=bv_unsigned sp-D -> ATOP<=B ->
  Dst.placed m (fake fb::fk) B (fb+32) 1 /\ (exists junk,rw_cells psegsAUS m (fb+32) [CB 1 junk]) /\ fb+32+1<=lo.
Proof.
  intros parent held live aligned geo shadow floor limit.
  split;[right;exists fb,fk;do 7 (split;[solve [assumption|reflexivity]|]);exact shadow|].
  destruct (GzipGetcByteBufferAU.ready resv D _ L R m st d lb lib fk ra sp tp fc lo B p g fb parent held live aligned geo shadow floor limit)
    as (((junk & byte) & _) & _). split;[now exists junk|].
  pose proof parent as [(_ & _ & _ & _ & _ & _ & _ & _ & above & _) _]. change (ATOP+4096<=lo) in above.
  assert (listed:In (fake fb) (GzCallAU.gz_blocksA lb lib (fake fb::fk))) by (apply in_or_app;right;now left).
  pose proof (GzCallInstSAU.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ (proj1 (proj1 parent)) listed) as (_ & _ & ceiling).
  change (fb+64<=ATOP) in ceiling;lia.
Qed.

Theorem no_skip D : 4368<=D -> service D -> Invoke.service resv D (fun g=>GzipGetcInvokeAU.conditions g /\ gz_skip g=0).
Proof.
  intros depth loops L R m st d lb lib fk lo B fb q tp fc p g f sf gp t0 t1 t2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q
    base ra layout parent pinned held live aligned geo shadow floor limit unsigned ptr mode [cond clear] bounded dpre f_ok sf_ok next.
  destruct (buffer D L R m st d lb lib fk lo B p g fb ra (wz q) tp fc parent held live aligned geo shadow ltac:(now rewrite unsigned) limit)
    as (placed & [junk byte] & below). fold base in placed,byte,below.
  pose proof parent as [(_ & _ & unique & _) (_ & _ & _ & _ & _ & _ & _ & low & room & _)].
  change (DState.d_alloc_n d+17<2^31) in room.
  set (exit:=Loop.exit D L R m d lb lib (fake fb::fk) lo B p base 1 g ra (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  set (finished:=fun (v:list Z*gzst*_) sx Rx mx=>exists h,snd (fst v)=Loop.finish 1 (fst (fst v)) h /\ exit ((fst (fst v),h),snd v) sx Rx mx).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Result.mode resv 1 R m d lib p g f sf st _ finished);[lia|exact held|exact mode|exact dpre|exact low|lia|exact unique|].
    apply Result.no_skip;[lia|exact clear|]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    eapply (GzipBulkReadStartAU.clear resv D GzReadPW2.GZREAD_TICKS_W);[exact depth|lia|exact clear|apply wa_unsigned;lia|exact parent|exact pinned|exact held|now left|exact byte|].
    intros mid ms head parent1 pin1 held1 dst1 first. apply evtF_done.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + pose proof (loops g f L R m d st lb lib fk lo B p fb ra (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
        f_ok layout placed parent pinned held mode cond bounded dpre f) as native.
      specialize (native R mid st d lib fc g [] ms). cbn [length Z.of_nat] in native;rewrite Z.sub_0_r in native.
      apply native;[lia|exact (Init.progress f 1 d lib mid p g ltac:(lia) f_ok held1 mode dpre)|
        exact (Init.ready resv D L R m d st lb lib (fake fb::fk) lo B p base 1 g ra (wz q) gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc mid ms junk
         ltac:(lia) mode clear bounded cond dpre head parent1 pin1 held1 dst1 first)|
        exact (Init.ticks f 1 d lib mid p g ltac:(lia) held1 mode dpre low ltac:(lia))].
    + intros [[bytes h] dx] sx Rx mx done. exists h;exact (conj eq_refl done).
  - intros [[bytes out] dx] sx Rx mx [(h & equal & done) read]. cbn [fst snd] in equal,read;subst out.
    destruct done as (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & fx & fcx & final & libx &
      -> & post & listing & held2 & keeps & data & maps & whole & count).
    replace (ret_pc ra) with ra by (apply bv_eq;reflexivity).
    exact (next bytes _ dx sx Rx i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 fx fcx final libx post listing (proj2 held2) keeps
       (Result.public_handle dx libx final p bytes _ held2 read) data maps whole count).
Qed.
Lemma cases D (eligible:gzst->Prop) :
  (forall g,eligible g -> GzipGetcInvokeAU.conditions g) ->
  Invoke.service resv D (fun g=>GzipGetcInvokeAU.conditions g /\ gz_skip g=0) ->
  Invoke.service resv D (fun g=>GzipGetcInvokeAU.conditions g /\ 0<gz_skip g) ->
  Invoke.service resv D eligible.
Proof.
  intros conditions empty pending L R m st d lb lib fk lo B fb q tp fc p g f sf gp t0 t1 t2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q
    base ra layout parent pinned held live aligned geo shadow floor limit unsigned ptr mode allowed bounded dpre f_ok sf_ok next.
  pose proof (conditions g allowed) as cond. pose proof (proj1 (proj1 bounded)) as lower.
  destruct (Z.eq_dec (gz_skip g) 0) as [clear|active].
  - exact (empty L R m st d lb lib fk lo B fb q tp fc p g f sf gp t0 t1 t2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q layout parent pinned held live aligned geo shadow floor limit unsigned ptr mode (conj cond clear) bounded dpre f_ok sf_ok next).
  - change (0<=gz_skip g) in lower. assert (positive:0<gz_skip g) by lia.
    exact (pending L R m st d lb lib fk lo B fb q tp fc p g f sf gp t0 t1 t2 a3 a4 a5 a6 a7 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q layout parent pinned held live aligned geo shadow floor limit unsigned ptr mode (conj cond positive) bounded dpre f_ok sf_ok next).
Qed.
End Byte.
