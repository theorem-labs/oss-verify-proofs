(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* mmap-port            (           the one "G switch" package, coordinated by mmap-port): DRAFT.  The init arm
   (M0J/IDiRTG) and the end arm (M0J/IDeRTG) at the CONCRETE G stream rep ZL2W/RtM0DRepG (dsrG / dsownG): every rep
   hypothesis of the two arms is discharged, by definition or by RtM0DRepG.dsrG_init / dsrG_elim.  The one premise left
   is DJunk6G.DFG_DD_ALL (dm0G_init's;          's dfg_dd_all discharges it after the widening).  The call arm joins
   at             's Dp6_closedG.  NEW (draft). *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.ZL2.RtMSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2W.RtM0DRepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.DJunk6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.M0J.IDiRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require NoAsan.M0J.IDeRTG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
Import ListNotations.
Open Scope Z_scope.

Section GS.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable cu : list Z -> Z -> Z * list Z * Z.
Variable u2win : list Z -> Z -> bool.
Variable distk destk : Z.
Hypothesis DISTK : distk = Z_DEFLATEINIT_STACK.
Hypothesis DESTK : destk = Z_DEFLATEEND_STACK.
Hypothesis HDD : DJunk6G.DFG_DD_ALL.

Local Notation dsrR := (RtM0DRepG.dsrG NoAsan.ZL2.RtMSpec.gptr NoAsan.ZL2.RtMSpec.gaddr).
Local Notation dsownR := (RtM0DRepG.dsownG NoAsan.ZL2.RtMSpec.gptr).

(** the init arm at the concrete G rep *)
Theorem rt_dinit_brGS : NoAsan.M0J.IDiRTG.rt_dinit_specUG cu u2win distk dsrR dsownR.
Proof using CE__ RN__ cu u2win distk DISTK HDD.
  apply (NoAsan.M0J.IDiRTG.rt_dinit_brG cu u2win distk DISTK dsrR dsownR).
  - intros w G lv st wb ml b S As Aw Ap Ah Ab m Hw Hl Hs Hb Hm Hbl Hr Hc.
    exact (RtM0DRepG.dsrG_init NoAsan.ZL2.RtMSpec.gptr NoAsan.ZL2.RtMSpec.gaddr HDD w G lv st wb ml b S As Aw Ap Ah Ab m
      Hw Hl Hs Hb Hm Hbl Hr Hc).
  - intros. reflexivity.
Qed.

(** the end arm at the concrete G rep *)
Theorem rt_dend_brGS : NoAsan.M0J.IDeRTG.rt_dend_specUG cu u2win destk dsrR dsownR.
Proof using CE__ RN__ cu u2win destk DESTK.
  apply (NoAsan.M0J.IDeRTG.rt_dend_brG cu u2win destk DESTK dsrR dsownR).
  - intros. reflexivity.
  - intros ob t m S H.
    destruct (RtM0DRepG.dsrG_elim NoAsan.ZL2.RtMSpec.gptr NoAsan.ZL2.RtMSpec.gaddr ob t m S H) as (b & L & sa & E & Hb &
      HS & Hr & _ & Hz & Hd & Hi).
    exists b, L, sa.
    split; [exact E|]. split; [exact Hb|]. split; [exact HS|]. split; [exact Hr|]. split; [exact Hz|].
    split; [exact Hd | exact Hi].
Qed.
End GS.
