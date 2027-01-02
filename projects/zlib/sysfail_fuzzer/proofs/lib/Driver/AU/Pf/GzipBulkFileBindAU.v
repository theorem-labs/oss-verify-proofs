(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzReadRunL GzReadRunPd GzRunFacts GzReadM GzReadFuel
  GzReadFacts GzReadRunPf GzErrorS GzReadDecompBPf GzReadLfrS StrError ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadReadW GzReadSkipW ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzReadTurnGzipP GzReadProgFactsP GzReadLoopInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzLiftSeqA GzReadSAUW2 GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcInvokeAU.
Local Open Scope Z_scope.
Local Notation hand:=(GzWriteSAU.gz_ahandleAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA).
Local Notation impl:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation load n g:=(fun hk=>GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g n).
Definition progress f fuel n acc (v:Z*list Z*gzst) :=
  fun hk=>let '(code,bytes,h):=v in GzReadLoopInvP.PROG f fuel n acc (Z.of_nat (length bytes)) bytes (code=? -1) h hk.
Local Notation loop f fuel n acc g:=(fun hk=>GzReadM.gz_read_loop StrError.strerror_m (@GzErrorS.gz_error_h)
  (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f) hk fuel f n acc g).
Section Bind.
Context {rc:runConstT} (resv:list (Z*Z)).
Local Notation lift:=(ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Theorem run R m d lib p g f fuel n acc st ms Q :
  hand m d lib p g -> gz_mode g=GZ_READ -> gz_have g=0 -> GzReadSAUW2.rd_f2sA g d ->
  0<n<=32768 -> (gz_eof g=0 \/ gz_avail_in g<>0) -> gz_how g=COPY -> 2*gz_size g<=n ->
  impl R (lift (load n g) d) st
    (fun '(v,dx) sx Rx last=>impl Rx (lift (progress f fuel n acc v) dx) sx Q last) ms ->
  impl R (lift (loop f (S fuel) n acc g) d) st Q ms.
Proof.
  intros held mode empty file width live how large native.
  pose proof (proj1 (proj2 file)) as wf.
  destruct ((proj1 (proj2 (proj1 held))) mode) as (rh & wq & ui & wb & cp).
  assert (rhe:GzReadRun.gz_rhinvE g) by (split;[exact rh|exact (GzipGetcInvokeAU.msgok m d lib p g held)]).
  assert (rdw:GzReadRun.gz_rdW g) by exact (conj wb (conj wq ui)).
  pose proof (GzReadRunPf.gz_load_runL2 ZHooksD.G0 g n (gz_blks g) ltac:(lia) (proj2 rhe) (GzReadM.gz_rhinv_path _ rh) ltac:(reflexivity)) as runs.
  set (k:=progress f fuel n acc) in *.
  set (seq:=fun hk=>ZIface.sbind (load n g hk) (fun a=>k a hk)).
  assert (same:lift (loop f (S fuel) n acc g) d=lift seq d).
  { rewrite !ZliftSKitP.zliftS_gs0. unfold seq,k.
    assert (available:(negb (gz_eof g=?0) && (gz_avail_in g=?0))%bool=false).
    { destruct live as [eof|pending];[rewrite eof,Z.eqb_refl;reflexivity|rewrite (proj2 (Z.eqb_neq _ _) pending);apply Bool.andb_false_r]. }
    cbn [GzReadM.gz_read_loop]. rewrite empty,Z.eqb_refl,available,how,(Z.min_l n 4294967295 ltac:(lia)).
    change (COPY=?LOOK) with false. rewrite (proj2 (Z.ltb_ge n _) large),Z.eqb_refl. reflexivity. }
  rewrite same;unfold seq.
  eapply (GzLiftSeqA.gzl_seqA (ModelA.amallocD resv) ModelA.afreeD R _ _ ZHooksD.G0 (load n g) k d
    1 1 8 8 (gz_blks g) (fun v kept=>GzReadRun.gz_rhinvE (snd v) /\ GzReadRun.gz_rdW (snd v) /\ Z.of_nat (length (snd (fst v)))<=n)
    (fun v=>gz_blks (snd v)) (fun v r kept=>GzReadRun.rrelW (snd v) r kept));
    [exact wf| | | |exact native|easy].
  - intros gh valid. destruct (runs gh valid) as ([[code bytes] h] & gh1 & es & run & log & sch & cfg & ev & ticks & count & req & peak & wf1 & ordered & msg & core & bound).
    exists (code,bytes,h),gh1,es. do 10 (split;[assumption|]).
    pose proof (GzReadFacts.gz_load_m_keeps StrError.strerror_m _ _ g n gh code bytes h gh1 run) as (_ & input & _ & _ & _ & _ & preserve).
    destruct core as (_ & _ & _ & _ & _ & _ & _ & stream & _). change (gz_strm h=gz_strm g) in stream.
    split;[exact (conj (preserve rh) msg)|]. split;[|exact bound].
    unfold GzReadRun.gz_rdW,GzReadRun.gz_rdWB,GzReadRun.gz_wq,GzReadRun.gz_ui;cbn [snd];rewrite stream,input;exact rdw.
  - intros [[code bytes] h] kept [inv [bounds length]]. apply (GzReadProgFactsP.rp_prog_run
      GzReadDecompBPf.gz_decomp_user_runPdL_B GzReadDecompBPf.gz_decomp_user_runPdS_B);
      [cbn in length;lia|exact inv|exact bounds].
  - intros [[code bytes] h]. apply GzReadProgFactsP.rp_prog_lfr.
Qed.
End Bind.
