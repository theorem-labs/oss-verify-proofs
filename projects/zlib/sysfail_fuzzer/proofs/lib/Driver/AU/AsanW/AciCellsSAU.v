(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ADslRanges.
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

 
Lemma cell_rauxvSAU : cell_in drv_img_ranges DAUSImg.RAUXV_CELL 8.
Proof. cell_tac. Qed.

 
Lemma cell_sched_blockSAU : cell_in drv_img_ranges DAUSImg.PAEF_BLOCK 24.
Proof. cell_tac. Qed.
Lemma cell_sched_extSAU : cell_in drv_img_ranges DAUSImg.PAEF_EXT 4096.
Proof. cell_tac. Qed.

 
Lemma cell_sysSAU :
  cell_in drv_img_ranges (TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent)
          (TrampSysStmt.SYS_END AddrAUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrAUS.d_fabsent).
Proof. cell_tac. Qed.

 
Lemma cell_errnoSAU : cell_in drv_img_ranges RTlsA.RERRNO_A 4.
Proof. cell_tac. Qed.
