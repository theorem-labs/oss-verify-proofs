(** * W5U.U.GSwitchFileGU - the U twin (UBSan round-trip image RtImageU) of plain live                    (unit-d's RT-form compress
    family), drafted by                                        imports to the U kits and W5U/U/Zc_ifaceR, psegs ->
    usegs, the names U Zc_iface also defines -> their R forms, addresses by the per-function map; every proof
    kept verbatim (the ones that fail on the UBSan code become G units).  NEW. *)

(* mmap-port            (           the one "G switch" package): DRAFT.  The file-mode deflate arm (unit-d's
   M0J/IDcFileRTG,            86c6ce0f) closed by application of             's ZL2D6/OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_closedGU.deflate_in_gG.
   NEW (draft). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.P Require Import Rnd.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Zlib_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_closedGU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDcFileRTGU.
(* kitfix4 alias stage: Module D6C := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_closedGU expanded *)
(* kitfix4 alias stage: Module IDcF := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDcFileRTGU expanded *)
Open Scope Z_scope.

Section GSFF.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable dcstk : Z.
Hypothesis DCSTK : dcstk = Z_DEFLATE_STACK.

Theorem rt_deflate_file_brGS : OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDcFileRTGU.rt_deflate_spec_fileUG cu u2win dcstk.
Proof using CE__ RN__ cu u2win dcstk DCSTK. exact (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.M0J.IDcFileRTGU.rt_deflate_file_brG cu u2win dcstk DCSTK OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2D6.Dp6_closedGU.deflate_in_gG). Qed.
End GSFF.
