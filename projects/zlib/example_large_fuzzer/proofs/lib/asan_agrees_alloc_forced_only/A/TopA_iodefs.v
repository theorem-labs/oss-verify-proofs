(* reloc-zl14c 10a7c8405463ecc8743910681912e30e *)
(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_TopA_iodefs () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4prod00I47Corelib4Init9Datatypes4list00C47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells:cells_sizeC56Stdlib6ZArith6BinInt1Z6of_natC56Stdlib6ZArith6BinInt1Z3addK47Corelib4Init9Datatypes4prod01C47Corelib4Init9Datatypes3appC47Corelib5Lists7ListDef3mapK47Corelib4Init5Logic2eq01I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib5Cells4cell00c99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;TopA_iodefs5io_rwc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;TopA_iodefs5io_roC46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accI47Corelib4Init5Logic3and00C46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsc99OSSVerify6Proofs4zlibDexample_large_fuzzer3libMasan_agrees_alloc_forced_only1A;TopA_iodefs6io_acc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xbd908, [C8 (Z_to_bv 64 0xba3d8); C8 (Z_to_bv 64 0xb128c)])
  ; (0xc2530, [C8 (Z_to_bv 64 0)]) ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbb430, [C8 (Z_to_bv 64 0x855d0); C8 (Z_to_bv 64 0x3495c)])
  ; (0xbbac8, [C8 (Z_to_bv 64 0xc0188)])
  ; (0xbbba0, [C8 (Z_to_bv 64 0xab3a4); C8 (Z_to_bv 64 0)])
  ; (0xbc830, [C8 (Z_to_bv 64 0xbbac8); C8 (Z_to_bv 64 0)])
  ; (0xbc850, [C8 (Z_to_bv 64 0xc0480); C8 (Z_to_bv 64 0xc15c0)])
  ; (0xbc890, [C8 (Z_to_bv 64 0xbb440); C8 (Z_to_bv 64 0xbb430)])
  ; (0xbd8d0, [C8 (Z_to_bv 64 0xbd8d0)])
  ; (0xbd928, [C8 (Z_to_bv 64 0xb4624); C8 (Z_to_bv 64 0xb1514); C8 (Z_to_bv 64 0xb4640)])
  ; (0xc2490, [C4 (Z_to_bv 64 1)])
  ; (0x1567fc, [C1 (Z_to_bv 8 1)])
  ; (0x156b20, [C1 (Z_to_bv 8 0)])
  ; (0x1568a6, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) ].

Definition io_acc : list (Z * Z) :=
  [ (0x10b6c, 10)
  ; (0x1483e, 4)
  ; (0x158c2, 17)
  ; (0x158c0, 128)
  ; (0x19785, 33)
  ; (0x1d834, 21)
  ; (0x1d849, 23)
  ; (0x1f9c0, 128)
  ; (0x2079c, 7)
  ; (0x26248, 16)
  ; (0x5e72c0, 16)
  ; (0xbbac8, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xbd908, 0xbd918); (0xc2530, 0xc2538);
    (0xbb430, 0xbb440); (0xbbac8, 0xbbad0); (0xbbba0, 0xbbbb0); (0xbc830, 0xbc840); (0xbc850, 0xbc860); (0xbc890, 0xbc8a0);
    (0xbd8d0, 0xbd8d8); (0xbd928, 0xbd940); (0xc2490, 0xc2494); (0x1567fc, 0x1567fd); (0x156b20, 0x156b21);
    (0x1568a6, 0x1568a8) ].

Lemma io_rngs_of : io_rngs = map (fun p => (fst p, fst p + Z.of_nat (cells_size (snd p)))) (io_rw ++ io_ro).
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) [] "h01pp;2p;1p;3p;4p-1R0p10000p4p710p8P0g000QR1p4p710p8P0P1p4p7210p8g000nj20Tg001Nj11TP1j33Tg001nj32Tg002Kj1:Tg003oj19Tg004Oj28Tg004lj44Tg005Lj35Tg005ij46Tg006Ej27Tg006_R1/01R0#1g007=#1R2,01R3P0P1P1f0R09312R4A2120#:#9,84C4X03g008]g00:@553C6'7o"). Qed.

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells asegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6g001Nj1<Tg000nj27Tg004lj43Tg00;cj32Tg000Qj36Tg001nj34Tg00<:j40Tg0000j31Tg00=[j4;Tg00?<j4:Tg00@XR0j25Tg00A3j38Tg00AUj69Tg006_R1g007=#<R21712R3P1P2f1R4f0R5C3g008]R632p,1Hg00B0R7p,1mR8A6125R9A4125R:C0X03R;=136R<P7P8P9P:C;X03g00:@513R:1711R9P7P8A6115A4115C:X99g00CP31R9'5R='5P0P<P=P7P8f4f3C0P5P0P:P9P7P8f8f7C0P5A2356P;P4O1[^:3R8\<P<\8A83;6f5P1P2f;f:C3f9E9X59X4:P4P5O2n2001000000120000000X1=X3<P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells asegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6g001Nj1<Tg000nj24Tg004lj43Tg00;cj36Tg000Qj37Tg001nj35Tg00<:j4;Tg0000j30Tg00=[j41Tg00?<j49Tg00@XR0j22Tg00A3j38Tg00AUj6:Tg006_R1g007=#<R21412R3P1P2f1R4f0R5C3g00:@R636p,1Hg00B0R7p,1mR8A7125R9A5125R:C;X03g008]503R;P7P8P9P:C1X03R:=036R91411R<P7P8A7115A5115C9X9<g00CP30R<'2R='2P0P;P=P7P8f4f3C1P5P0P9P<P7P8f8f7C1P5A6356P:P4O1[^:3R8\9P9\8A83:6P4P1P2f;f:C3f9E:X5<X39P4P5O2n2001000000120000000X1=X4;P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc asegs m a n.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah71ih81nh91rh:1xp;2p;4p;3p;1p;6g000nj27Tg004lj43Tg00;cj32Tg001Nj18Tg000Qj36Tg001nj34Tg00<:j4<Tg0000j31Tg00=[j4;Tg00?<j40Tg00@XR0j25Tg00A3j39Tg00AUj6:Tg006_R11711R2P1P1f1R3f0R4C3g00CPR532p,1Hg007=#8R6,71R7g00B0R8p,1mR9A6164R:A4164R6C<X07g008]31R;P8P9P:P6C;X07g00:@517R7P8P9A6114A4114C0X92R6=125R:'5R<'5P0P;P<P8P9f4f3C0P4P0P7P:P8P9f8f7C0P4A2245P6P3O1[^:2R9\:P:\9A9265P4P1P1f;f:C3f9E:X3:X57P3P4O2n2001000000120000000X1<X4;P3P4O2n2001000000121000000b7W2X81W6o"). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
