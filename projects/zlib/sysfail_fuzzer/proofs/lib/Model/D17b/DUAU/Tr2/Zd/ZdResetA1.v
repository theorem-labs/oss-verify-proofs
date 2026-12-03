(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 DeflateLz Trees
  TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DUAU.Tr2.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetRawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd Require ZdResetU.
Import ListNotations.
Open Scope Z_scope.

 
Lemma rk_fin_invA : forall ds z S p,
  ZdRepA.dsk_rangesA ds -> ZdRepA.dsizesA ds -> ZdRepA.dsk_bytesA ds -> ZdRepA.dsk_invA ds S p ->
  let d := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end ds z in
  ZdRepA.dsk_rangesA d /\ ZdRepA.dsizesA d /\ ZdRepA.dsk_bytesA d /\ ZdRepA.dsk_invA d S p.
Proof.
  intros ds z S p RG DZ DB DI. cbv zeta.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_fin ds z) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16
                                      & E17 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & _).
  cbv zeta in *. pose proof DI as (WR & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_wrap_range _ WR) as RW.
  assert (EIN : ds_insert (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetU.rk_end ds z) = ds_insert ds) by reflexivity.
  unfold ZdRepA.dsk_rangesA, ZdRepA.dsizesA, ZdRepA.dsk_bytesA, ZdRepA.dsk_invA in *.
  rewrite E1, E2, E3, E4, E6, E7, E8, E9, E10, E11, E12, E13, E14, E15, E16, E17, E18, E19, E20, E21, E22, E23, E24, E25,
    EIN.
  destruct RG as (R1 & R2 & R3 & R4 & R5 & R6 & R7 & R8).
  split; [destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.DU.Zd.ZdResetRawU.rk_wrap (ds_wrap ds) =? 2); repeat split; lia|].
  split; [exact DZ|]. split; [exact DB|].
  destruct DI as (_ & LV & BV & BB & PO & POP & SS0 & LA & rest).
  split; [lia|]. split; [exact LV|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
  split; [exact SS0|]. split; [lia|].
  exact rest.
Qed.
