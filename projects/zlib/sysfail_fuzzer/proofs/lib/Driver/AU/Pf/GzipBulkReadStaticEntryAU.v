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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkReadStaticAU GzipBulkReadSeekCallAU GzipBulkReadSeekReturnAU GzipBulkReadComposeAU GzipFetchIndexedAU GzipReadStaticIndexedAU GzipBulkReadLoopAU GzipBulkReadStartAU
  GzipBulkReadInitialAU GzipBulkReadReturnAU GzipFetchLayoutAU GzipGetcInvokeAU GzipAvailFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSkipLayoutNativeAU.
Import ListNotations. Local Open Scope Z_scope.
Module Loop:=GzipBulkReadLoopAU. Module Init:=GzipBulkReadInitialAU. Module Result:=GzipBulkReadReturnAU.
Module F:=GzipAvailFrameAU. Module W:=GzReadSAUW2. Local Notation base:=AddrAUS.d_sc_io.
Local Notation pin:=(GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Module Native:=GzipBulkReadSeekCallAU. Module Seek:=GzipBulkReadSeekReturnAU. Module Static:=GzipBulkReadStaticAU.
Definition fetch_depth D := D-240-144.
Section Static.
Context {rc:runConstT} (resv:list (Z*Z)).

Theorem read D g n : 4368<=D -> D mod 8=0 -> GzStackDepthsSA.GZERROR_STACK_SA<=fetch_depth D -> 0<n<=32768 ->
  GzipFetchIndexedAU.specification resv (fetch_depth D) -> Static.service resv D g n -> GzipReadStaticIndexedAU.specification resv D g n.
Proof.
  intros deep align diagnostic extent fetch loops. destruct (Z.eq_dec (gz_skip g) 0) as [clear|needed].
  { exact (Static.no_skip resv D g n deep extent clear loops). }
  intros p address count width f sf fuel sfuel L R d st lb lib fk m layout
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
  change (d_alloc_n d+17<2^31) in room. unfold fetch_depth in diagnostic,fetch.
  pose proof (proj1 (proj1 bounded)) as low_skip. assert (pending:0<gz_skip g) by lia.
  assert (apart:GzipBulkReadComposeAU.disjoint lib (GzReadP.in_buf base n)).
  { eapply GzipBulkReadComposeAU.static;[exact (proj1 (proj1 pre))|]. assert (base+32768<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity);lia. }
  assert (aligned:forall k,k mod 8=0 -> (D-k) mod 8=0) by (intros k zero;rewrite Zminus_mod,align,zero;reflexivity).
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (Result.mode resv n R m d lib p g f sf st _ (Seek.result D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11));
      [lia|exact held|exact mode|exact dpre|exact low|lia|exact unique|].
    eapply (Seek.bind resv D L R m d lb lib fk lo B p base n g ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
      [exact extent|exact pending|exact fuel|exact held|exact mode|exact dpre|exact bounded| |].
    + eapply (Native.call resv D (D-240) L R m d st lb lib fk lo B p base n g ra sp gp tp t0 t1 t2 s0 s1 a0 a3 a4 a5 a6 a7
        s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc f sf junk (GzipSkipLayoutNativeAU.call resv (D-240) ltac:(lia) diagnostic (ltac:(replace (D-240-144) with (D-384) by ring;apply aligned;reflexivity)) fetch));
        first [eassumption|solve [apply aligned;reflexivity]|solve [left;reflexivity]|lia].
    + exact (loops f L R m d st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
        extent fuel layout pre runtime held mode cond bounded dpre f).
  - intros [[bytes out] dx] sx Rx last [(mx & libx & fcx & (i0 & i1 & i2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & i3 & i4 & i5 & i6 & fx & machine)
       & post & listing & held2 & kept & data & maps & suffix & size) opened].
    exists i0,i1,i2,b1,b2,b3,b4,b5,b6,b7,i3,i4,i5,i6,fx,fcx,mx,libx.
    exact (conj machine (conj post (conj listing (conj (proj2 held2) (conj kept
      (conj (Result.public_handle dx libx mx p bytes out held2 opened) (conj data (conj maps (conj suffix size))))))))).
Qed.
End Static.
