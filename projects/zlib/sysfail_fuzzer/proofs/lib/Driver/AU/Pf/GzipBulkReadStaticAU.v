(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU GzRepsCAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipReadStaticIndexedAU GzipBulkReadLoopAU GzipBulkReadStartAU
  GzipBulkReadInitialAU GzipBulkReadReturnAU GzipFetchLayoutAU GzipGetcInvokeAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Init:=GzipBulkReadInitialAU. Module Result:=GzipBulkReadReturnAU.
Module F:=GzipAvailFrameAU. Module W:=GzReadSAUW2. Local Notation base:=AddrAUS.d_sc_io.
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Section Static.
Context {rc:runConstT} (resv:list (Z*Z)).

Definition service D g n : Prop := forall f L R m d st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc,
  0<n<=32768 -> (GzReadM.GZ_RD_FUEL<=f)%nat -> GzipFetchLayoutAU.required L fk ->
  F.pre resv D GzReadPW2.GZREAD_TICKS_W L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  gz_mode g=GZ_READ -> GzipGetcInvokeAU.conditions g -> GzBoundS.gz_bndU g -> W.rd_f2sA g d ->
  forall fuel, Loop.holds resv D f L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    (Loop.exit D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) fuel.

Theorem no_skip D g n : 4368<=D -> 0<n<=32768 -> gz_skip g=0 -> service D g n ->
  GzipReadStaticIndexedAU.specification resv D g n.
Proof.
  intros depth extent skip loops p address count width f sf fuel sfuel L R d st lb lib fk m layout
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    runtime (file & -> & ->) pre represented owned hp dpre buf frame client.
  let h:=type of hp in let normal:=eval hnf in h in lazymatch normal with
  | 0<p /\ _ => destruct hp as (_ & rh & wq & ui & msg & wb & copy & eof & bounded & fresh);destruct buf as (_ & ([junk dst] & _) & _)
  | _ => destruct hp as (rh & wq & ui & msg & wb & copy & eof & bounded & fresh);destruct buf as (([junk dst] & _) & _)
  end.
  pose proof (Init.handle d lb lib m p g (conj (conj represented rh) (conj wq (conj ui copy))) owned wb) as held.
  pose proof (proj1 rh) as mode. assert (cond:GzipGetcInvokeAU.conditions g) by (exact (conj eof fresh)).
  pose proof pre as [(_ & _ & unique & _ & _ & _ & _ & _ & floor & _) (_ & _ & _ & _ & _ & _ & _ & low & room & _)].
  change (ATOP+4096<=lo) in floor. assert (base+32768<=ATOP_MIN) by (apply Z.leb_le;reflexivity).
  assert (away:base+n<=lo \/ bv_unsigned sp<=base) by (left;pose proof (@ATOP_lo rc);lia).
  change (d_alloc_n d+17<2^31) in room.
  set (exit:=Loop.exit D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
  set (finished:=fun (v:list Z*gzst*_) sx Rx mx=>exists h, snd (fst v)=Loop.finish n (fst (fst v)) h /\
    exit ((fst (fst v),h),snd v) sx Rx mx).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Result.mode resv n R m d lib p g f sf st _ finished);[lia|exact held|exact mode|exact dpre|exact low|lia|exact unique|].
    apply Result.no_skip;[lia|exact skip|]. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix.
    eapply (GzipBulkReadStartAU.clear resv D GzReadPW2.GZREAD_TICKS_W);[exact depth|exact extent|exact skip|exact file|
      exact pre|exact runtime|exact held|exact away|exact dst|].
    intros mid ms head parent pinned held1 dst1 first. apply evtF_done.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + pose proof (loops f L R m d st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
        extent fuel layout pre runtime held mode cond bounded dpre f) as native.
      specialize (native R mid st d lib fc g [] ms). cbn [length Z.of_nat] in native. rewrite Z.sub_0_r in native.
      apply native;[exact extent|exact (Init.progress f n d lib mid p g extent fuel held1 mode dpre)|
        exact (Init.ready resv D L R m d st lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc mid ms junk
          extent mode skip bounded cond dpre head parent pinned held1 dst1 first)|exact (Init.ticks f n d lib mid p g ltac:(lia) held1 mode dpre low ltac:(lia))].
    + intros [[bytes h] dx] sx Rx mx done. exists h;exact (conj eq_refl done).
  - intros [[bytes out] dx] sx Rx mx [(h & same & done) opened]. cbn [fst snd] in same,opened;subst out.
    destruct done as (i0 & i1 & i2 & y1 & y2 & y3 & y4 & y5 & y6 & y7 & i3 & i4 & i5 & i6 & fx & fcx & final & live &
      machine & post & listing & held2 & keeps & data & maps & suffix & size).
    exists i0,i1,i2,y1,y2,y3,y4,y5,y6,y7,i3,i4,i5,i6,fx,fcx,final,live.
    exact (conj machine (conj post (conj listing (conj (proj2 held2) (conj keeps
      (conj (Result.public_handle dx live final p bytes _ held2 opened) (conj data (conj maps (conj suffix size))))))))).
Qed.
End Static.
