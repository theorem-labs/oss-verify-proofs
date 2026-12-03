(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA ZSerDI ZSerS ZSerErrnoS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ErrnoNI ErrnoNISA
  ErrnoNIDSA ErrnoNIASA ErrnoNIQSA ErrnoNIRSA ErrnoNIWSA ErrnoNIKillSA ZArmsModelSA.

Section Driver.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Variable sc : Z.
  Local Notation step := (ZArmsModelSA.ZSTEPSA resv sc).

  Lemma operation : forall k, (k < 59)%N -> k <> 27%N -> ErrnoNISA.md_errno_okA (step k).
  Proof.
    intros k bound live.
    assert (cases : In k (map N.of_nat (seq 0 59))).
    { apply in_map_iff. exists (N.to_nat k). split; [apply N2Nat.id | apply in_seq; lia]. }
    vm_compute in cases.
    repeat match type of cases with
    | _ \/ _ => destruct cases as [<- | cases]
    | False => destruct cases
    end.
    all: lazymatch goal with |- ErrnoNISA.md_errno_okA (ZArmsModelSA.ZSTEPSA _ _ ?i) =>
      let k := eval vm_compute in i in lazymatch k with
      | 27%N => contradiction live; reflexivity
      | 0%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_0A resv sc)
      | 1%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_1A resv sc)
      | 2%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_2A resv sc)
      | 3%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_3A resv sc)
      | 4%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_4A resv sc)
      | 5%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_5A resv sc)
      | 6%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_6A resv sc)
      | 7%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_7A resv sc)
      | 8%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_8A resv sc)
      | 9%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_9A resv sc)
      | 10%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_10A resv sc)
      | 11%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_11A resv sc)
      | 12%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_12A resv sc)
      | 13%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_13A resv sc)
      | 14%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_14A resv sc)
      | 15%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_15A resv sc)
      | 16%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_16A resv sc)
      | 17%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_17A resv sc)
      | 18%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_18A resv sc)
      | 19%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_19A resv sc)
      | 20%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_20A resv sc)
      | 21%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_21A resv sc)
      | 22%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_22A resv sc)
      | 23%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_23A resv sc)
      | 24%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_24A resv sc)
      | 25%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_25A resv sc)
      | 26%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_26A resv sc)
      | 28%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_28A resv sc)
      | 29%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_29A resv sc)
      | 30%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_30A resv sc)
      | 31%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_31A resv sc)
      | 32%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_32A resv sc)
      | 33%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_33A resv sc)
      | 34%N => exact (ErrnoNIASA.ZSTEPS_errno_ok_34A resv sc)
      | 35%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_35A resv sc)
      | 36%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_36A resv sc)
      | 37%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_37A resv sc)
      | 38%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_38A resv sc)
      | 39%N => exact (ErrnoNIRSA.ZSTEPS_errno_ok_39A resv sc)
      | 40%N => exact (ErrnoNIRSA.ZSTEPS_errno_ok_40A resv sc)
      | 41%N => exact (ErrnoNIRSA.ZSTEPS_errno_ok_41A resv sc)
      | 42%N => exact (ErrnoNIRSA.ZSTEPS_errno_ok_42A resv sc)
      | 43%N => exact (ErrnoNIRSA.ZSTEPS_errno_ok_43A resv sc)
      | 44%N => exact (ErrnoNIWSA.ZSTEPS_errno_ok_44A resv sc)
      | 45%N => exact (ErrnoNIWSA.ZSTEPS_errno_ok_45A resv sc)
      | 46%N => exact (ErrnoNIWSA.ZSTEPS_errno_ok_46A resv sc)
      | 47%N => exact (ErrnoNIWSA.ZSTEPS_errno_ok_47A resv sc)
      | 48%N => exact (ErrnoNIWSA.ZSTEPS_errno_ok_48A resv sc)
      | 49%N => exact (ErrnoNIWSA.ZSTEPS_errno_ok_49A resv sc)
      | 50%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_50A resv sc)
      | 51%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_51A resv sc)
      | 52%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_52A resv sc)
      | 53%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_53A resv sc)
      | 54%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_54A resv sc)
      | 55%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_55A resv sc)
      | 56%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_56A resv sc)
      | 57%N => exact (ErrnoNIQSA.ZSTEPS_errno_ok_57A resv sc)
      | 58%N => exact (ErrnoNIWSA.ZSTEPS_errno_ok_58A resv sc)
      end
    end.
  Qed.

  Local Notation run := (DslZlibDSA.runD_zlibSA_e resv step (ZArmsModelSA.ZKDA resv)
    (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)
    ZSerDI.zser_defS ZSerDI.zser_infS ZSerS.ser_gzS ZSerS.ser_fdS).

  Theorem independent : forall err err' bitmap config payload state,
    ErrnoNI.teq (run err bitmap config payload state) (run err' bitmap config payload state).
  Proof.
    apply (ErrnoNIDSA.runD_errno_ni_of_stepsA resv step (ZArmsModelSA.ZKDA resv)
      (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv) operation
      (ErrnoNIKillSA.zkill_def_errno_okA _ _) (ErrnoNIKillSA.zkill_inf_errno_okA _ _)
      (ErrnoNIKillSA.zkill_gz_errno_okA _ _)); apply ZSerErrnoS.zser_defS_errno
      || apply ZSerErrnoS.zser_infS_errno || apply ZSerErrnoS.ser_gzS_errno || apply ZSerErrnoS.ser_fdS_errno.
  Qed.
End Driver.
