(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Frame Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShzBandSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipReadFileEntryA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Lemma after_flag p E R top m mx ev :
  gz_blkA m p -> GzipReadFileEntryA.grd_errnoA p E m R top -> rw_cells psegsAS m E [C4 (wz ev)] ->
  munch [(p+76,p+80)] m mx -> wmono psegsAS m mx ->
  GzipReadFileEntryA.grd_errnoA p E mx R top /\ rw_cells psegsAS mx E [C4 (wz ev)].
Proof.
  intros (_ & _ & object) (shadow & alg & area & away & apart & range & shade) old changed wm.
  split.
  - split;[|exact (conj alg (conj area (conj away (conj apart (conj range shade)))))].
    eapply ShzBandSA.shz_munch_bandSA;[exact shadow|exact changed| | |lia|].
    + constructor;[|constructor]. unfold amem_rng in *;cbn [fst snd];intuition lia.
    + unfold amem_rng,HIGHMEM_LO,SHB in area;lia.
    + unfold amem_rng,SHB in area;lia.
  - eapply rw_cells_transport;[exact old|exact changed|exact wm|].
    change ((E+4<=p+76 \/ p+80<=E) /\ True);intuition lia.
Qed.
