(* mmap-port            (           the one "G switch" package, coordinated by mmap-port): DRAFT.  The init arm
   (M0J/IDiRTG) and the end arm (M0J/IDeRTG) at the CONCRETE G stream rep ZL2W/RtM0DRepG (dsrG / dsownG): every rep
   hypothesis of the two arms is discharged, by definition or by RtM0DRepG.dsrG_init / dsrG_elim.  The one premise left
   is DJunk6G.DFG_DD_ALL (dm0G_init's;          's dfg_dd_all discharges it after the widening).  The call arm joins
   at             's Dp6_closedG.  NEW (draft). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Rnd.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDiRTG.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDeRTG.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5P.P.Zlib_iface.
Module RMSp := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2.RtMSpec.
Module RG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2W.RtM0DRepG.
Module DJ6G := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.DJunk6G.
Module IDiG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDiRTG.
Module IDeG := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.M0J.IDeRTG.
Import ListNotations.
Open Scope Z_scope.

Section GS.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable distk destk : Z.
Hypothesis DISTK : distk = Z_DEFLATEINIT_STACK.
Hypothesis DESTK : destk = Z_DEFLATEEND_STACK.
Hypothesis HDD : DJ6G.DFG_DD_ALL.

Local Notation dsrR := (RG.dsrG RMSp.gptr RMSp.gaddr).
Local Notation dsownR := (RG.dsownG RMSp.gptr).

(** the init arm at the concrete G rep *)
Theorem rt_dinit_brGS : IDiG.rt_dinit_specUG cu u2win distk dsrR dsownR.
Proof using CE__ RN__ cu u2win distk DISTK HDD.
  apply (IDiG.rt_dinit_brG cu u2win distk DISTK dsrR dsownR).
  - intros w G lv st wb ml b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hm Hbl Hr Hc.
    exact (RG.dsrG_init RMSp.gptr RMSp.gaddr HDD w G lv st wb ml b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hm Hbl Hr Hc).
  - intros. reflexivity.
Qed.

(** the end arm at the concrete G rep *)
Theorem rt_dend_brGS : IDeG.rt_dend_specUG cu u2win destk dsrR dsownR.
Proof using CE__ RN__ cu u2win destk DESTK.
  apply (IDeG.rt_dend_brG cu u2win destk DESTK dsrR dsownR).
  - intros. reflexivity.
  - intros ob t m S H.
    destruct (RG.dsrG_elim RMSp.gptr RMSp.gaddr ob t m S H) as (b & L & sa & E & Hb & HS & Hr & _ & Hz & Hd & Hi).
    exists b, L, sa.
    split; [exact E|]. split; [exact Hb|]. split; [exact HS|]. split; [exact Hr|]. split; [exact Hz|].
    split; [exact Hd | exact Hi].
Qed.
End GS.
