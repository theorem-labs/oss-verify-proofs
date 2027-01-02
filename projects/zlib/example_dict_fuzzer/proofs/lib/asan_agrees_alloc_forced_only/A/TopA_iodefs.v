(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to the release binaries of zlib/example_dict_fuzzer; module paths for zlib/example_dict_fuzzer. *)
                                                  

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TopA_iodefs () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accI47Corelib4Init5Logic3and00C46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00c99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;TopA_iodefs5io_rwC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;TopA_iodefs5io_roc99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A;TopA_iodefs6io_acc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xbe590, [C8 (Z_to_bv 64 0xbb068); C8 (Z_to_bv 64 0xb1f18)])
  ; (0xc31f0, [C8 (Z_to_bv 64 0)]) ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbc0c0, [C8 (Z_to_bv 64 0x85874); C8 (Z_to_bv 64 0x34a34)])
  ; (0xbc748, [C8 (Z_to_bv 64 0xc0e10)])
  ; (0xbc820, [C8 (Z_to_bv 64 0xac030); C8 (Z_to_bv 64 0)])
  ; (0xbd4b0, [C8 (Z_to_bv 64 0xbc748); C8 (Z_to_bv 64 0)])
  ; (0xbd4d0, [C8 (Z_to_bv 64 0xc1110); C8 (Z_to_bv 64 0xc2250)])
  ; (0xbd510, [C8 (Z_to_bv 64 0xbc0d0); C8 (Z_to_bv 64 0xbc0c0)])
  ; (0xbe550, [C8 (Z_to_bv 64 0xbe550)])
  ; (0xbe5b0, [C8 (Z_to_bv 64 0xb52b0); C8 (Z_to_bv 64 0xb21a0); C8 (Z_to_bv 64 0xb52cc)])
  ; (0xc3150, [C4 (Z_to_bv 64 1)])
  ; (0x1574bc, [C1 (Z_to_bv 8 1)])
  ; (0x1577e0, [C1 (Z_to_bv 8 0)])
  ; (0xbe570, [C8 (Z_to_bv 64 0xb5934); C8 (Z_to_bv 64 0xb5864)])
  ; (0x157566, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) ].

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
  ; (0x5e7f80, 16)
  ; (0xbc748, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xbe590, 0xbe5a0); (0xc31f0, 0xc31f8);
    (0xbc0c0, 0xbc0d0); (0xbc748, 0xbc750); (0xbc820, 0xbc830); (0xbd4b0, 0xbd4c0); (0xbd4d0, 0xbd4e0); (0xbd510, 0xbd520);
    (0xbe550, 0xbe558); (0xbe5b0, 0xbe5c8); (0xc3150, 0xc3154); (0x1574bc, 0x1574bd); (0x1577e0, 0x1577e1);
    (0xbe570, 0xbe580); (0x157566, 0x157568) ].

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells asegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6p-1R0g0000R1p4p710p8P0g000QR2p4p710p8P0P2p4p7210p8g000nj1<Tg001Nj27Tg001nj43Tg002Nj32TP2j36Tg002ej34Tg003Bj40TP1j31Tg004bj4;Tg006Bj4:Tg007]R1j25Tg0088j38Tg008Zj69Tg0095R2g009S#<R01720R3P2P0f1R4f0R5C3g00;2R632p,1Hg00<TR7p,1mR8A6205R9A4205R:C0X03R;=136R<P7P8P9P:C;X03g00>3513R:1722R9P7P8A6225A4225C:X99g00?U31R9'5R='5P1P<P=P7P8f4f3C0P5P1P:P9P7P8f8f7C0P5A2356P;P4O1[^:3R8\<P<\8A83;6f5P2P0f;f:C3f9E9X59X4:P4P5O2n2001000000120000000X1=X3<P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells asegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6g000nj1<Tg001Nj24Tg001nj43Tg002Nj36Tg000Qj37Tg002ej35Tg003Bj4;Tg0000j30Tg004bj41Tg006Bj49Tg007]R0j22Tg0088j38Tg008Zj6:Tg0095R1g009S#<R21412R3P1P2f1R4f0R5C3g00>3R636p,1Hg00<TR7p,1mR8A7125R9A5125R:C;X03g00;2503R;P7P8P9P:C1X03R:=036R91411R<P7P8A7115A5115C9X9<g00?U30R<'2R='2P0P;P=P7P8f4f3C1P5P0P9P<P7P8f8f7C1P5A6356P:P4O1[^:3R8\9P9\8A83:6P4P1P2f;f:C3f9E:X5<X39P4P5O2n2001000000120000000X1=X4;P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc asegs m a n.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah71ih81nh91rh:1xp;2p;4p;3p;1p;6g001Nj27Tg001nj43Tg002Nj32Tg000nj18Tg000Qj36Tg002ej34Tg003Bj4<Tg0000j31Tg004bj4;Tg006Bj40Tg007]R0j25Tg0088j39Tg008Zj6:Tg0095R11711R2P1P1f1R3f0R4C3g00?UR532p,1Hg009S#8R6,71R7g00<TR8p,1mR9A6164R:A4164R6C<X07g00;231R;P8P9P:P6C;X07g00>3517R7P8P9A6114A4114C0X92R6=125R:'5R<'5P0P;P<P8P9f4f3C0P4P0P7P:P8P9f8f7C0P4A2245P6P3O1[^:2R9\:P:\9A9265P4P1P1f;f:C3f9E:X3:X57P3P4O2n2001000000120000000X1<X4;P3P4O2n2001000000121000000b7W2X81W6o"). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
