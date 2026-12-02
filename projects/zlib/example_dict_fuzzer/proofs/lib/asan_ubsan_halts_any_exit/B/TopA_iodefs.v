(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_TopA_iodefs () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1A6Shadow3accI47Corelib4Init5Logic3and00C46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib5Cells4cell00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;TopA_iodefs5io_rwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit3Lib6ImageA5bsegsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;TopA_iodefs5io_roc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libIasan_ubsan_halts_any_exit1B;TopA_iodefs6io_acc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xc1090, [C8 (Z_to_bv 64 0xbdb70); C8 (Z_to_bv 64 0xb4a20)])
  ; (0xc5cf0, [C8 (Z_to_bv 64 0)]) ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbebc8, [C8 (Z_to_bv 64 0x85a2c); C8 (Z_to_bv 64 0x34bc8)])
  ; (0xbf248, [C8 (Z_to_bv 64 0xc3910)])
  ; (0xbf320, [C8 (Z_to_bv 64 0xaeb38); C8 (Z_to_bv 64 0)])
  ; (0xbffb0, [C8 (Z_to_bv 64 0xbf248); C8 (Z_to_bv 64 0)])
  ; (0xbffd0, [C8 (Z_to_bv 64 0xc3c10); C8 (Z_to_bv 64 0xc4d50)])
  ; (0xc0010, [C8 (Z_to_bv 64 0xbebd8); C8 (Z_to_bv 64 0xbebc8)])
  ; (0xc1050, [C8 (Z_to_bv 64 0xc1050)])
  ; (0xc10b0, [C8 (Z_to_bv 64 0xb7db8); C8 (Z_to_bv 64 0xb4ca8); C8 (Z_to_bv 64 0xb7dd4)])
  ; (0xc5c50, [C4 (Z_to_bv 64 1)])
  ; (0x159fbc, [C1 (Z_to_bv 8 1)])
  ; (0x15a2e0, [C1 (Z_to_bv 8 0)])
  ; (0xc1070, [C8 (Z_to_bv 64 0xb843c); C8 (Z_to_bv 64 0xb836c)])
  ; (0x15a066, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b6c, 10)
  ; (0x14826, 4)
  ; (0x158af, 17)
  ; (0x158c0, 128)
  ; (0x1977c, 33)
  ; (0x1d843, 21)
  ; (0x1d858, 23)
  ; (0x1f9c0, 128)
  ; (0x207b9, 7)
  ; (0x26268, 16)
  ; (0x5eaa80, 16)
  ; (0xbf248, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells bsegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells bsegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc bsegs m (fst r) (snd r)) io_acc.

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells bsegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6p-1R0g0000R1p4p710p8P0g000QR2p4p710p8P0P2p4p7210p8g000nj1<Tg001Nj27Tg001nj43Tg002Nj32TP2j36Tg002ej34Tg003Bj40TP1j31Tg004^j4;Tg006:j4:Tg007QR1j25Tg007lj38Tg008Nj69Tg008iR2g009G#<R01720R3P2P0f1R4f0R5C3g00:bR632p,1Hg00<@R7p,1mR8A6205R9A4205R:C0X03R;=136R<P7P8P9P:C;X03g00=[513R:1722R9P7P8A6225A4225C:X99g00?931R9'5R='5P1P<P=P7P8f4f3C0P5P1P:P9P7P8f8f7C0P5A2356P;P4O1[^:3R8\<P<\8A83;6f5P2P0f;f:C3f9E9X59X4:P4P5O2n2001000000120000000X1=X3<P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells bsegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6g000nj1<Tg001Nj24Tg001nj43Tg002Nj36Tg000Qj37Tg002ej35Tg003Bj4;Tg0000j30Tg004^j41Tg006:j49Tg007QR0j22Tg007lj38Tg008Nj6:Tg008iR1g009G#<R21412R3P1P2f1R4f0R5C3g00=[R636p,1Hg00<@R7p,1mR8A7125R9A5125R:C;X03g00:b503R;P7P8P9P:C1X03R:=036R91411R<P7P8A7115A5115C9X9<g00?930R<'2R='2P0P;P=P7P8f4f3C1P5P0P9P<P7P8f8f7C1P5A6356P:P4O1[^:3R8\9P9\8A83:6P4P1P2f;f:C3f9E:X5<X39P4P5O2n2001000000120000000X1=X4;P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc bsegs m a n.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah71ih81nh91rh:1xp;2p;4p;3p;1p;6g001Nj27Tg001nj43Tg002Nj32Tg000nj18Tg000Qj36Tg002ej34Tg003Bj4<Tg0000j31Tg004^j4;Tg006:j40Tg007QR0j25Tg007lj39Tg008Nj6:Tg008iR11711R2P1P1f1R3f0R4C3g00?9R532p,1Hg009G#8R6,71R7g00<@R8p,1mR9A6164R:A4164R6C<X07g00:b31R;P8P9P:P6C;X07g00=[517R7P8P9A6114A4114C0X92R6=125R:'5R<'5P0P;P<P8P9f4f3C0P4P0P7P:P8P9f8f7C0P4A2245P6P3O1[^:2R9\:P:\9A9265P4P1P1f;f:C3f9E:X3:X57P3P4O2n2001000000120000000X1<X4;P3P4O2n2001000000121000000b7W2X81W6o"). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
