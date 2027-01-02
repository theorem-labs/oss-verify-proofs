(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Import ADslRanges.
Import ListNotations.
Open Scope Z_scope.

 
Definition cell_in (R : list (Z * Z)) (a n : Z) : Prop :=
  exists iv, In iv R /\ fst iv <= a /\ a + n <= snd iv.

#[local] Ltac try_row L :=
  lazymatch L with
  | ?x :: ?T =>
      first [ solve [ exists x; split;
                      [ unfold drv_img_ranges; repeat first [ left; reflexivity | right ]
                      | vm_compute; split; discriminate ] ]
            | try_row T ]
  end.
#[local] Ltac cell_tac :=
  unfold cell_in; let L := eval unfold drv_img_ranges in drv_img_ranges in try_row L.

 
Lemma cell_rauxvSA : cell_in drv_img_ranges DASImg.RAUXV_CELL 8.
Proof. cell_tac. Qed.

 
Lemma cell_sched_blockSA : cell_in drv_img_ranges DASImg.PAEF_BLOCK 24.
Proof. cell_tac. Qed.
Lemma cell_sched_extSA : cell_in drv_img_ranges DASImg.PAEF_EXT 4096.
Proof. cell_tac. Qed.

 
Lemma cell_sysSA :
  cell_in drv_img_ranges (TrampSysStmt.PLAN_TAB AddrAS.d_fabsent)
          (TrampSysStmt.SYS_END AddrAS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAS.d_fabsent).
Proof. cell_tac. Qed.

 
Lemma cell_errnoSA : cell_in drv_img_ranges RTlsA.RERRNO_A 4.
Proof. cell_tac. Qed.
