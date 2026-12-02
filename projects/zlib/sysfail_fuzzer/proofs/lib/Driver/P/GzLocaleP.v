(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

Section GzLocale.
  Variable psegsS : list Segment.

   
  Definition LOCALE_OK (m : mem) (tp : word) : Prop :=
    48 <= bv_unsigned tp
    /\ exists L c : word, ro_cells psegsS m (bv_unsigned tp - 48) [C8 L] /\ ro_cells psegsS m (bv_unsigned L + 40) [C8 c]
       /\ (forall i, 0 <= i < 8 -> seg_rom psegsS (Mem.wa (bv_unsigned L + 40 + i)) <> None).

   
  Definition STRSLACK_OK (m : mem) (a : Z) (str : list byte) : Prop :=
    exists slack : list byte,
      bytes_at psegsS m a (str ++ Z_to_bv 8 0 :: slack)
      /\ (- (a + Z.of_nat (length str) + 1)) mod 8 <= Z.of_nat (length slack).
End GzLocale.
