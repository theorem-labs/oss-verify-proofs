(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PublicWriteBindingA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require EntryAsan.
Local Open Scope Z_scope.

Section Entry.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Theorem call (service : GzipWrite.Spec.contract (GzipWrite.Asan.image resv)) (errors:PublicWriteBindingA.error_spec resv) : EntryAsan.entry resv.
  Proof.
    intros until B. intros P P0 BUF LN W H SRC origin POS SIZE PREFIX PIN PRE.
    pose proof (GzipRuntimePinA.make_pin _ _ _ _ PIN PREFIX) as runtime.
    destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [MODE|MODE].
    2:{ eapply (PublicWriteBindingA.wrong_mode resv);eassumption. }
    destruct (Z.eq_dec (gz_again g) 0) as [AG|AG].
    1:destruct (Z.eq_dec (gz_err g) ZIface.Z_OK) as [E|E].
    2:{ eapply (PublicWriteBindingA.sticky resv);eassumption. }
    1:assert (GO:gz_err g=ZIface.Z_OK \/ gz_again g<>0) by (now left).
    2:assert (GO:gz_err g=ZIface.Z_OK \/ gz_again g<>0) by (now right).
    all:destruct (Z_lt_ge_dec len (2^31)) as [LOW|HIGH].
    all:try (eapply (PublicWriteBindingA.sentinel resv errors);eassumption || lia).
    all:unfold GzWriteSA.sext32uA in W;rewrite (proj2 (Z.ltb_lt _ _) LOW) in W.
    all:destruct (Z.eq_dec len 0) as [->|NZ].
    all:try (eapply (PublicWriteBindingA.zero resv);eassumption).
    all:assert (R:0<len<2^31) by lia;destruct (SRC MODE R) as (BP & BY & LS & BS & KEPT & HULL & BA & SEP);
      eapply (PublicWriteBindingA.positive resv service);first [eassumption|exact (origin R)|exact (POS MODE R)].
  Qed.
End Entry.
