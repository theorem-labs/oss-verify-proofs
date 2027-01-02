(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step CellBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzRepInP.
Import ListNotations.
Open Scope Z_scope.

 
Lemma hv_cell_swrap : forall (m : word -> option byte) (hv n : Z), 0 <= n < 2 ^ 32 ->
  rw_cells psegsUS m hv [C4 (Z_to_bv 64 (bv_swrap 32 n))] -> rw_cells psegsUS m hv [C4 (Z_to_bv 64 n)].
Proof.
  intros m hv n Hn H.
  assert (E : cbytes (C4 (Z_to_bv 64 n)) = cbytes (C4 (Z_to_bv 64 (bv_swrap 32 n)))).
  { cbn [cbytes]. rewrite !le4_Z_to_bv.
    rewrite <- (Z_to_le_bytes_mod 4 n 32) by lia. rewrite <- (Z_to_le_bytes_mod 4 (bv_swrap 32 n) 32) by lia.
    f_equal. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N].
    change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648.
    Z.div_mod_to_equations. lia. }
  apply (GzRepInP.rw_cells_rebytes_P psegsUS m hv _ _ H).
  - cbn [cells_wf cell_wf]. split; exact I.
  - cbn [cells_bytes]. rewrite E. reflexivity.
Qed.
