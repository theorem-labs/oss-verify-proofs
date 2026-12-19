(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteBindingAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipWrite Require Spec Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPublic Require EntryCombined.
Local Open Scope Z_scope.

Section Entry.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Theorem call (service : GzipWrite.Spec.contract (GzipWrite.Combined.image resv)) (errors:PublicWriteBindingAU.error_spec resv) : EntryCombined.entry resv.
  Proof.
    intros until B. intros P P0 BUF LN W H SRC origin POS SIZE INTERCEPTOR PREFIX PIN PRE.
    pose proof (GzipRuntimePinAU.make_pin _ _ _ _ PIN PREFIX INTERCEPTOR) as runtime.
    destruct (Z.eq_dec (gz_mode g) GZ_WRITE) as [MODE|MODE].
    2:{ eapply (PublicWriteBindingAU.wrong_mode resv);eassumption. }
    destruct (Z.eq_dec (gz_again g) 0) as [AG|AG].
    1:destruct (Z.eq_dec (gz_err g) ZIface.Z_OK) as [E|E].
    2:{ eapply (PublicWriteBindingAU.sticky resv);eassumption. }
    1:assert (GO:gz_err g=ZIface.Z_OK \/ gz_again g<>0) by (now left).
    2:assert (GO:gz_err g=ZIface.Z_OK \/ gz_again g<>0) by (now right).
    all:destruct (Z_lt_ge_dec len (2^31)) as [LOW|HIGH].
    all:try (eapply (PublicWriteBindingAU.sentinel resv errors);eassumption || lia).
    all:unfold GzWriteSAU.sext32uAU in W;rewrite (proj2 (Z.ltb_lt _ _) LOW) in W.
    all:destruct (Z.eq_dec len 0) as [->|NZ].
    all:try (eapply (PublicWriteBindingAU.zero resv);eassumption).
    all:assert (R:0<len<2^31) by lia;destruct (SRC MODE R) as (BP & BY & LS & BS & KEPT & HULL & BA & SEP);
      eapply (PublicWriteBindingAU.positive resv service);first [eassumption|exact (origin R)|exact (POS MODE R)].
  Qed.
End Entry.
