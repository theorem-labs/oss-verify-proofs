                                                  
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/example_small_fuzzer. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_TopA_iodefs () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accI47Corelib4Init5Logic3and00C46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;TopA_iodefs5io_rwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;TopA_iodefs5io_roc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libIasan_ubsan_halts_any_exit1B;TopA_iodefs6io_acc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xbfa50, [C8 (Z_to_bv 64 0xbc524); C8 (Z_to_bv 64 0xb33d4)])
  ; (0xc45f0, [C8 (Z_to_bv 64 0)]) ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbd578, [C8 (Z_to_bv 64 0x85680); C8 (Z_to_bv 64 0x34a18)])
  ; (0xbdc08, [C8 (Z_to_bv 64 0xc22d0)])
  ; (0xbdce0, [C8 (Z_to_bv 64 0xad4ec); C8 (Z_to_bv 64 0)])
  ; (0xbe970, [C8 (Z_to_bv 64 0xbdc08); C8 (Z_to_bv 64 0)])
  ; (0xbe990, [C8 (Z_to_bv 64 0xc25d0); C8 (Z_to_bv 64 0xc3650)])
  ; (0xbe9d0, [C8 (Z_to_bv 64 0xbd588); C8 (Z_to_bv 64 0xbd578)])
  ; (0xbfa10, [C8 (Z_to_bv 64 0xbfa10)])
  ; (0xbfa70, [C8 (Z_to_bv 64 0xb676c); C8 (Z_to_bv 64 0xb365c); C8 (Z_to_bv 64 0xb6788)])
  ; (0xc4550, [C4 (Z_to_bv 64 1)])
  ; (0x1588bc, [C1 (Z_to_bv 8 1)])
  ; (0x158be0, [C1 (Z_to_bv 8 0)])
  ; (0xbfa30, [C8 (Z_to_bv 64 0xb6df0); C8 (Z_to_bv 64 0xb6d20)])
  ; (0x158966, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b6c, 10)
  ; (0x1483e, 4)
  ; (0x158c7, 17)
  ; (0x158c0, 128)
  ; (0x1978d, 33)
  ; (0x1d83c, 21)
  ; (0x1d851, 23)
  ; (0x1f9c0, 128)
  ; (0x207a4, 7)
  ; (0x26168, 16)
  ; (0x5e9380, 16)
  ; (0xbdc08, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc bsegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xbfa50, 0xbfa60); (0xc45f0, 0xc45f8);
    (0xbd578, 0xbd588); (0xbdc08, 0xbdc10); (0xbdce0, 0xbdcf0); (0xbe970, 0xbe980); (0xbe990, 0xbe9a0); (0xbe9d0, 0xbe9e0);
    (0xbfa10, 0xbfa18); (0xbfa70, 0xbfa88); (0xc4550, 0xc4554); (0x1588bc, 0x1588bd); (0x158be0, 0x158be1);
    (0xbfa30, 0xbfa40); (0x158966, 0x158968) ].

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells bsegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6p-1R0g0000R1p4p710p8P0g000QR2p4p710p8P0P2p4p7210p8g000nj1<Tg001Nj27Tg001nj43Tg002Nj32TP2j36Tg002ej34Tg003Bj40TP1j31Tg004_j4;Tg006<j4:Tg007TR1j25Tg007oj38Tg008Qj69Tg008lR2g009J#<R01720R3P2P0f1R4f0R5C3g00:fR632p,1Hg00<ER7p,1mR8A6205R9A4205R:C0X03R;=136R<P7P8P9P:C;X03g00=a513R:1722R9P7P8A6225A4225C:X99g00?@31R9'5R='5P1P<P=P7P8f4f3C0P5P1P:P9P7P8f8f7C0P5A2356P;P4O1[^:3R8\<P<\8A83;6f5P2P0f;f:C3f9E9X59X4:P4P5O2n2001000000120000000X1=X3<P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells bsegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6g000nj1<Tg001Nj24Tg001nj43Tg002Nj36Tg000Qj37Tg002ej35Tg003Bj4;Tg0000j30Tg004_j41Tg006<j49Tg007TR0j22Tg007oj38Tg008Qj6:Tg008lR1g009J#<R21412R3P1P2f1R4f0R5C3g00=aR636p,1Hg00<ER7p,1mR8A7125R9A5125R:C;X03g00:f503R;P7P8P9P:C1X03R:=036R91411R<P7P8A7115A5115C9X9<g00?@30R<'2R='2P0P;P=P7P8f4f3C1P5P0P9P<P7P8f8f7C1P5A6356P:P4O1[^:3R8\9P9\8A83:6P4P1P2f;f:C3f9E:X5<X39P4P5O2n2001000000120000000X1=X4;P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc bsegs m a n.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah71ih81nh91rh:1xp;2p;4p;3p;1p;6g001Nj27Tg001nj43Tg002Nj32Tg000nj18Tg000Qj36Tg002ej34Tg003Bj4<Tg0000j31Tg004_j4;Tg006<j40Tg007TR0j25Tg007oj39Tg008Qj6:Tg008lR11711R2P1P1f1R3f0R4C3g00?@R532p,1Hg009J#8R6,71R7g00<ER8p,1mR9A6164R:A4164R6C<X07g00:f31R;P8P9P:P6C;X07g00=a517R7P8P9A6114A4114C0X92R6=125R:'5R<'5P0P;P<P8P9f4f3C0P4P0P7P:P8P9f8f7C0P4A2245P6P3O1[^:2R9\:P:\9A9265P4P1P1f;f:C3f9E:X3:X57P3P4O2n2001000000120000000X1<X4;P3P4O2n2001000000121000000b7W2X81W6o"). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
