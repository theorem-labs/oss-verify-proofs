(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame MState Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM GzReadRun GzReadFuel GzErrorS StrError ZHooksS GzStateBlkA GzipBulkDecompProgress.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzInflCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkDecompBindAU GzipBulkDecompStoresAU
  GzipDecompUserAU GzipFetchLayoutAU GzipGetcInvokeAU.
Import ListNotations. Local Open Scope Z_scope.
Module U:=GzipDecompUserAU. Module F:=GzipAvailFrameAU. Module Base:=U.Base.
Module Bind:=GzipBulkDecompBindAU. Module W:=GzReadSAUW2.
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation pin:=(GzipRuntimePinAU.pin img AciLocaleSAU.LOCP_SAU).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Section Turn.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run D L R m mf st d lb lib fk ra sp gp tp fc lo B p g dst n f fuel acc
    t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr Q :
  0<D -> U.Iter.Native.INFZ_STACK_A<=D-160 -> 208+GzStackDepthsSA.GZERROR_STACK_SA<=D-160 ->
  GzipFetchLayoutAU.required L fk -> In [Base.AMALLOC_PC; GzInflCallSAU.GZI_UPW_MRA_SAU] (Base.al_U L) ->
  F.pre resv D GzReadPW2.GZDECOMP_TICKS_W L R m st d lb lib fk ra sp tp fc lo B -> pin m tp -> hand m d lib p g ->
  0<p<2^64 -> gz_mode g=GZ_READ -> gz_have g=0 -> W.rd_f2sA g d -> (GzReadM.GZ_RD_FUEL<=f)%nat ->
  0<n<=32768 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=GZIP -> 2*gz_size g<=n ->
  GzipDecompStaticOutputAU.inside dst n -> munch (GzipFetchGzipDispatchAU.writes p) m mf ->
  wmono img m mf -> mem_inv img mf -> rw_cells img mf (p+160) [C8 (wz dst)] -> rw_cells img mf (p+168) [C4 (wz n)] ->
  (forall v dx sx Rx last,
    F.post D sp tp L R lb lib fk (fun a=>p+160<=a<p+172) lo m st d mf lib fc B R ->
    U.result D L R d lb lib fk mf ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo B p dst n g v dx sx Rx last ->
    W.rd_f2sA (snd v) dx -> GzipBulkDecompProgress.observed f n d g v dx -> impl Rx (lift (Bind.progress f fuel n acc v) dx) sx Q last) ->
  impl R (lift (loop f (S fuel) n acc g) d) st Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     fr (wz AddrAUS.f_gz_decomp) fc None mf (seg_rom img)).
Proof.
  intros depth infdepth errdepth [free singleton] unwind parent pinned held ptr mode empty file enough width live gzip large
     buffer changed mono valid next count tail.
  destruct ((proj1 (proj2 (proj1 held))) mode) as (rh & wq & ui & wb & cp).
  destruct (GzipBulkDecompStoresAU.ready resv D GzReadPW2.GZDECOMP_TICKS_W L R m mf st d lb lib fk ra sp tp fc lo B p g dst n
    depth parent pinned (proj1 (proj1 held)) rh gzip changed mono valid next count) as (child & pin1 & physical & entry_effect).
  assert (owned:GzStateBlkA.gz_in_heapA (bmapA (DState.d_blocks d) lib) g (lb++lib)).
  { destruct (proj2 held) as (ids & members & distinct). split;[exact ids|]. split;[|exact distinct].
    intros id hit;destruct (members id hit) as (obj & mapped & member);exists obj;split;[exact mapped|apply in_or_app;now right]. }
  eapply (Bind.run resv R m d lib p g f fuel n acc st);try eassumption.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - eapply (GzipGetcReadTraceAU.observe R (lift (fun hk=>GzReadFuel.rd_decomp StrError.strerror_m f hk g GzReadM.GzToUser n)) d st
      _ _ (GzipBulkDecompProgress.observed f n d g)).
    + pose proof parent as [_ (_ & _ & _ & _ & _ & _ & _ & lower & room & _)].
      eapply GzipBulkDecompProgress.observe;[exact width| |exact (conj wb (conj wq ui))|exact gzip|exact (proj1 (proj2 file))|lia|].
      * exact (conj (conj rh empty) (GzipGetcInvokeAU.msgok m d lib p g held)).
      * change (DState.d_alloc_n d+4<2^31) in room;lia.
    + eapply (U.call resv D L R d st lb lib fk mf ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 a4 a5 a6 a7
      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B p dst n g f);
      first [eassumption|exact (conj rh empty)|exact (GzipGetcInvokeAU.msgok m d lib p g held)|
        exact (conj wb (conj wq ui))|apply wa_unsigned;lia|unfold GzReadM.GZ_RD_LEN_MAX;lia].
  - intros [v dx] sx Rx last [[result file1] observed]. exact (tail v dx sx Rx last entry_effect result file1 observed).
Qed.
End Turn.
