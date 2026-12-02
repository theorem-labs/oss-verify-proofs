(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadAfterErrorBudgetA.
 
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst FP Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzReadM
  GzipReadPendingSkipModel GzipReadFileErrorModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLoadKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadSkipLoopA AfterErrorReadFileLoopRunA.
Import ListNotations. Local Open Scope Z_scope.
Module Model := GzipReadPendingSkipModel.
Module Skip := GzipReadSkipLoopA.
Module Run := AfterErrorReadFileLoopRunA.
Local Notation tc := GzipReadAfterErrorBudgetA.remaining.
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Local Notation sy d := (DslZlibS.zt_sys (DState.d_t d)).

Definition margin g n := gz_pos g+gz_skip g+n+262144<=GZ_OFF_MAX.
Definition pending g := gz_mode g=GZ_READ /\ gz_how g=COPY /\ 0<gz_size g /\ 0<gz_skip g.

Section Contracts.
Context {rc:runConstT} (resv:list (Z*Z)) (D n:Z) (f ff:nat).
Definition at_frame sf := forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms,
  pending g -> margin g n -> Model.turn_bound g<=Z.of_nat sf ->
  Skip.frame resv D tc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (Model.program sf f ff n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.

Definition at_call sf (gated:bool) :=
  forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms,
  pending g -> gz_have g=0 -> gz_eof g=0 -> margin g n -> Model.turn_bound g<=Z.of_nat (S sf) ->
  (GzReadM.gz_serious g && (gz_again g=?0))%bool=gated ->
  (if gated then True else exists r bytes next err,
    GzLoadKitP.load_run (S (Z.to_nat (2*gz_size g))) (gz_fd g) (2*gz_size g) [] (sy d) 0=(r,bytes,next,err) /\
    r<0 /\ GzipReadFileErrorModel.report err bytes) ->
  Skip.call resv D tc L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g junk fc ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (Model.program (S sf) f ff n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.

Definition guarded := forall sf, at_call sf true.
Definition reported := forall sf, at_frame sf -> at_call sf false.

Definition read_serious :=
  forall L R st lb lib fk lo B p ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g ms,
  gz_mode g=GZ_READ -> gz_how g=COPY -> 0<gz_size g -> gz_skip g=0 -> gz_have g=0 -> gz_eof g=0 ->
  GzReadM.gz_serious g=true -> margin g n ->
  Run.frame resv D L R st lb lib fk lo B p n ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m d g [] ms ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (lift resv (Model.read f ff n g) d) st
    (Run.result D L R m d lb lib fk p g n lo B ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11) ms.

Definition services := guarded /\ reported /\ read_serious.
End Contracts.
