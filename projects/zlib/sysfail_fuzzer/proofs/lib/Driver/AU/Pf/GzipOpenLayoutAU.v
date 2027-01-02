(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Step InitMem Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzOpenWalkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenFdStoreAU.
Import ListNotations.
Module U := GzOpenWalkU.
Module Store := GzipOpenFdStoreAU.
#[local] Abbreviation wz := (Z_to_bv 64).

Lemma installed m p gm fd dest j0 j48 j68 j104 j124 j136 :
  rw_cells psegsAUS m p (Store.fields gm fd dest j0 j48 j68 j104 j124 j136) ->
  exists J, length J=248%nat /\ rw_cells psegsAUS m p (U.ocells gm fd dest J).
Proof.
  intros cells. pose proof (proj1 (proj1 cells)) as wf.
  cbn [Store.fields cells_wf cell_wf] in wf.
  destruct wf as (sz0 & _ & _ & _ & _ & _ & sz48 & _ & sz68 & _ & _ & sz104 & _ & sz124 & _ & sz136 & _).
  set (J:=j0 ++ le4 (wz (gm_mode gm)) ++ le4 (wz fd) ++ le8 (wz dest) ++ le4 (wz 0) ++ le4 (wz 8192) ++
    j48 ++ le4 (wz (gm_direct gm)) ++ j68 ++ le4 (wz (gm_level gm)) ++ le4 (wz (gm_strategy gm)) ++
    j104 ++ le4 (wz 0) ++ j124 ++ le8 (wz 0) ++ j136).
  assert (sz : length J=248%nat) by (unfold J;rewrite !length_app,!length_le4,!length_le8;lia).
  exists J. split;[exact sz|]. eapply rw_cells_recast;[exact cells| | |reflexivity].
  - cbn [U.ocells cells_wf cell_wf]. repeat split;apply U.jsl_length;lia.
  - assert (eqp : cells_bytes (U.pcells gm dest J)=J).
    { apply U.pcells_bytes;[exact sz|unfold J;U.jslv ..]. }
    assert (f : U.jsl 28 4 J=le4 (wz fd)) by (unfold J;U.jslv).
    cbn [Store.fields cells_bytes cbytes]. rewrite app_nil_r. change (cells_bytes (U.ocells gm fd dest J)=J).
    rewrite <-eqp at 2. cbn [U.ocells U.pcells cells_bytes cbytes]. now rewrite f.
Qed.
