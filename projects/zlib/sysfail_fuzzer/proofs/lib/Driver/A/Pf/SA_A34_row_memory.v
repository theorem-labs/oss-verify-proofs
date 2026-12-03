(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA.
Import ListNotations. Open Scope Z_scope.



Lemma sa34_row_effects B p n stk m mk m' :
  AddrAS.img_hi <= B -> munch [(B,B+4)] m mk ->
  rw_cells DASImg.psegsAS mk B (hcell (0,p,n)) ->
  MemRel.agree_out ((B+8,16)::stk) mk m' -> (forall x, mk x <> None -> m' x <> None) ->
  MemRel.agree_out ((B,24)::stk) m m' /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros HI STORE CELL CALL GROW. split.
  - intros x OUT. cbn [MemRel.in_franges] in OUT. rewrite (CALL x).
    + apply STORE. cbn [outside]. split; [intro H; apply OUT; left; lia|exact I].
    + cbn [MemRel.in_franges]. intros [I|S]; apply OUT; [left; lia|now right].
  - intros x LIVE. apply GROW. destruct (Z_le_dec B (bv_unsigned x)), (Z_lt_dec (bv_unsigned x) (B+4));
      try solve [rewrite (STORE x); [exact LIVE|cbn [outside]; split; [lia|exact I]]].
    pose proof (A_hclearA.cells_mapped mk B _ CELL HI) as MAP.
    change (MemRel.mapped mk B 24) in MAP. apply MAP. lia.
Qed.
