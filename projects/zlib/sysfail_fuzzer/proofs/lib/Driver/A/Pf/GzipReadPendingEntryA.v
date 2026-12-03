(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia FunctionalExtensionality.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS GzReadM GzRdSFuel ZHooksS GzipReadPendingSkipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcReadTraceA GzipReadFileReportedReturnA
  GzipReadStaticCallA GzipReadAtFileA GzipReadSkipLoopA GzipReadPendingSkipContractsA
  GzipReadFileLoopRunA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadPendingSkipModel.
Module Contract := GzipReadPendingSkipContractsA.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation tc := GzReadPW2.GZREAD_TICKS_W.

Definition framed {rc:runConstT} resv D g n := forall f sf,
  (GzReadM.GZ_RD_FUEL<=f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g<=sf)%nat ->
  forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d junk fc ms,
  GzReadM.gz_rhinv g -> (gz_how g=COPY -> gz_avail_in g=0) -> Contract.margin g n -> Model.turn_bound g<=Z.of_nat sf ->
  GzipReadSkipLoopA.frame resv D tc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    m d g junk fc ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (Model.program sf f f n g) d) st
    (GzipReadFileLoopRunA.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.

Theorem from_frame {rc:runConstT} resv D g n : 272<=D -> 0<n<=32768 -> 0<gz_skip g ->
  framed resv D g n -> GzipReadStaticCallA.at_handle_pinned resv D g n.
Proof.
  intros depth width positive native p addr count extent f sf fuel sfuel L R d
    st lb lib fk m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 fr fc lo B
    runtime (file & -> & ->) pre rep owned (rh & wq & ui & _ & wb & copy & _ & bound & _) wf
    (([junk dst] & _) & _ & _ & _ & _) separate client.
  pose proof (GzipReadAtFileA.entry_handle m d lb lib p g (conj (conj rep rh) (conj wq (conj ui copy))) owned wb) as hand.
  assert (margin:Contract.margin g n).
  { pose proof rh as (_ & _ & _ & have & _). unfold Contract.margin,GzBoundS.gz_bndU,GzBoundS.gz_sum,GzBoundS.GZ_BND,GZ_OFF_MAX in *;intuition lia. }
  assert (read:GzipGetcReadTraceA.read_n n g f sf=Model.program sf f f n g)
    by (extensionality hk;apply Model.entry;lia).
  lazymatch goal with |- ?impl R (?lift ?prog d) st ?Q ?ms =>
    change (impl R (lift (GzipGetcReadTraceA.read_n n g f sf) d) st Q ms)
  end. rewrite read. apply A_zallocA.implMDA_prefix.
  eapply evtF_mono;[eapply (GzipReadSkipLoopA.start resv D tc);first [eassumption|lia]|].
  intros cut (mid & framed & first). eapply ImplAKit.implMDA_mono.
  - apply (native f sf fuel sfuel L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        mid d junk fc cut);[exact rh|exact copy|exact margin|apply Model.entry_fuel;assumption|exact framed].
  - intros [[out h] dx] sx Rx mx final. eapply GzipReadFileReportedReturnA.prefix
      with (di:=d)(gi:=g)(first:=mid)(fc:=fc);
      [reflexivity|reflexivity|reflexivity|exact first|exact final].
Qed.
