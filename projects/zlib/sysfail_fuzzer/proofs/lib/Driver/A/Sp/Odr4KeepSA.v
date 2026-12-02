(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section Odr4KeepSA.
Context {rc : runConstT}.

   
  Definition odr4_keepSA (m m' : mem) : Prop :=
    forall a, 0 <= a < 2^64 ->
            In a [AddrAS.d___odr_asan_gen_fa_n; AddrAS.d___odr_asan_gen__dist_code;
                  AddrAS.d___odr_asan_gen__length_code; AddrAS.d___odr_asan_gen_z_errmsg] ->
            m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a)
            /\ (wview psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None ->
                wview psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None).

  Lemma odr4_keepSA_refl : forall m, odr4_keepSA m m.
  Proof. intros m a _ _. split; [reflexivity| intros H; exact H]. Qed.

  Lemma odr4_keepSA_trans : forall m1 m2 m3, odr4_keepSA m1 m2 -> odr4_keepSA m2 m3 -> odr4_keepSA m1 m3.
  Proof.
    intros m1 m2 m3 H12 H23 a Ha Hin.
    destruct (H12 a Ha Hin) as (E12 & W12). destruct (H23 a Ha Hin) as (E23 & W23).
    split; [rewrite E23; exact E12| intros W; exact (W23 (W12 W))].
  Qed.
End Odr4KeepSA.
