(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF SysStepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzReadM StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzLeafStateAU GzCallAU GzCallInstSAU GzRepsCAU GzDpostMonoAU GzOpenSAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileDiagnoseAU GzipBulkFileErrorReturnAU GzipBulkFileLoadStopAU
  GzipBulkFileEntryAU GzipAvailFrameAU GzipRuntimePinAU GzLoadWalkPfAU GzipReadRetryInputAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module K:=GzipBulkFileDiagnoseAU. Module Return:=GzipBulkFileErrorReturnAU. Module F:=GzipAvailFrameAU.
Module Sys:=GzipReadRetryInputAU. Module C:=GzCallInstSAU. Module Stop:=GzipBulkFileLoadStopAU. Module Z:=GzipBulkFileEntryAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS. Local Notation ticks:=GzOpenS.GZERROR_TICKS.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=AU.D6A.ImplA.implMDA.
Section Report.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem run D T L R m st d lb lib fk lo B p g cap base total remain parent sp gp tp temp f fc er ms :
  let top:=bv_unsigned sp in let inner:=top-240 in let H:=top-108 in
  33136<=D -> ticks<=T -> F.pre resv D T L R m st d lb lib fk parent sp tp fc lo B ->
  pin m tp -> handle m d lib p g -> gz_mode g=GZ_READ -> 0<p<2^64 -> 0<=er<2^31 -> er=DslZlibS.zt_errno (DState.d_t d) ->
  Stop.diagnostic p H base cap inner gp tp f fc m er ms ->
  rw_cells img m (inner-128) (GzLoadWalkPfAU.gld_spillAU p H++GzLoadWalkPfAU.gld_savedAU (wz base) temp (wz (p+16)) (wz 4294967295)
    (wz SHB) (wz (p+8)) (wz (p+72)) (wz (p+120)) (wz remain) (wz (shadow_of p)) (wz total) (wz p) Z.link) ->
  impl R (GzOpenSAU.gz_error_zA resv g (-1) (Some (StrError.strerror_m er)) d) st
    (fun v sx Rx last=>Return.outcome D L R m d lb lib fk p g lo B sp gp tp temp base total remain (fst v) (snd v) sx Rx last /\
      LazyCallRegion.agrees img Sys.scratch m (ms_mem last)) ms.
Proof.
  intros top inner H deep enough pre pinned hand mode place width -> state frame.
  pose proof pre as [(_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _)
                     (thread & _ & even & _)].
  pose proof (Sys.restrict resv D T D ticks L R m st d lb lib fk parent parent sp tp fc lo B ltac:(lia) enough even pre) as short.
  pose proof ((proj1 (proj2 (proj1 hand))) mode) as (rh & _).
  pose proof (K.call resv D L R m st d lb lib fk p g lo B parent sp gp tp f fc base cap ms ltac:(change (33136<=D);lia)
    short pinned (proj1 (proj1 hand)) (proj2 hand) rh place width state) as child.
  unfold AU.D6A.ImplA.implMDA in child |- *. eapply SysStepF.implF_epost_evtF;[exact child|].
  intros [[h dx] sx] Rx returned diagnostic. eapply evtF_mono.
  - eapply (Return.call resv D L R m st d lb lib fk parent sp gp tp total remain temp f fc lo B p g base cap _ h dx sx Rx returned);
     first [eassumption|exact (proj1 (proj1 hand))|exact (proj2 hand)|change (33136<=D);lia].
  - intros last result. split;[exact result|].
    destruct result as (fx & fcx & libx & route & effect & saved & blocks & lists & represented & owned & lookup).
    intros a at_byte. eapply (Sys.scratch_kept D L R m (ModelA.psa_m st) d lb lib fk p g sp tp lo sx dx (ms_mem last) libx fcx B Rx
      (proj1 (proj1 pre)) hand thread);[|exact at_byte].
    eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact effect|].
    intros x touched. eapply PublicWriteFrameAU.w0_errx_fpA;[exact (proj1 (proj2 hand))|exact touched].
Qed.
End Report.
