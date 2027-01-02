(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_dump/proofs/lib/A/TopA_iodefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 11 of its 63 lines of code are new or changed and 80 lines of the source are left out. *)



From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step ImageA.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit.A Require Import Shadow.
From OSSVerify.Proofs.zlib.example_small_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_TopA_iodefs () := "I47Corelib5Lists7ListDef6Forall00C47Corelib4Init9Datatypes3fstI47Corelib4Init9Datatypes4list00I47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C46Stdlib5Lists4List2InC47Corelib4Init9Datatypes3sndC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8rw_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib4Step8ro_cellsC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A6Shadow3accI47Corelib4Init5Logic3and00C46Stdlib5Lists4List=Forall_forallC47Corelib4Init5Logic5proj1I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib5Cells4cell00c99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;TopA_iodefs5io_rwC99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit3Lib6ImageA5asegsc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;TopA_iodefs5io_roc99OSSVerify6Proofs4zlibDexample_small_fuzzer3libCasan_halts_any_exit1A;TopA_iodefs6io_acc".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xbd030, [C8 (Z_to_bv 64 0xb9afc); C8 (Z_to_bv 64 0xb09ac)])
  ; (0xc1bb0, [C8 (Z_to_bv 64 0)]) ].

Definition io_ro : list (Z * list cell) :=
  [ (0xbab50, [C8 (Z_to_bv 64 0x854ec); C8 (Z_to_bv 64 0x34884)])
  ; (0xbb1e8, [C8 (Z_to_bv 64 0xbf8b0)])
  ; (0xbb2c0, [C8 (Z_to_bv 64 0xaaac4); C8 (Z_to_bv 64 0)])
  ; (0xbbf50, [C8 (Z_to_bv 64 0xbb1e8); C8 (Z_to_bv 64 0)])
  ; (0xbbf70, [C8 (Z_to_bv 64 0xbfbb0); C8 (Z_to_bv 64 0xc0c30)])
  ; (0xbbfb0, [C8 (Z_to_bv 64 0xbab60); C8 (Z_to_bv 64 0xbab50)])
  ; (0xbcff0, [C8 (Z_to_bv 64 0xbcff0)])
  ; (0xbd050, [C8 (Z_to_bv 64 0xb3d44); C8 (Z_to_bv 64 0xb0c34); C8 (Z_to_bv 64 0xb3d60)])
  ; (0xc1b10, [C4 (Z_to_bv 64 1)])
  ; (0x155e7c, [C1 (Z_to_bv 8 1)])
  ; (0x1561a0, [C1 (Z_to_bv 8 0)])
  ; (0xbd010, [C8 (Z_to_bv 64 0xb43c8); C8 (Z_to_bv 64 0xb42f8)])
  ; (0x155f26, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]) ].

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
  ; (0x5e6940, 16)
  ; (0xbb1e8, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xbd030, 0xbd040); (0xc1bb0, 0xc1bb8);
    (0xbab50, 0xbab60); (0xbb1e8, 0xbb1f0); (0xbb2c0, 0xbb2d0); (0xbbf50, 0xbbf60); (0xbbf70, 0xbbf80); (0xbbfb0, 0xbbfc0);
    (0xbcff0, 0xbcff8); (0xbd050, 0xbd068); (0xc1b10, 0xc1b14); (0x155e7c, 0x155e7d); (0x1561a0, 0x1561a1);
    (0xbd010, 0xbd020); (0x155f26, 0x155f28) ].

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells asegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6p-1R0g0000R1p4p710p8P0g000QR2p4p710p8P0P2p4p7210p8g000nj1<Tg001Nj27Tg001nj43Tg002Nj32TP2j36Tg002ej34Tg003Bj40TP1j31Tg004Yj4;Tg0060j4:Tg007BR1j25Tg007]j38Tg008?j69Tg008ZR2g0098#<R01720R3P2P0f1R4f0R5C3g00:NR632p,1Hg00;gR7p,1mR8A6205R9A4205R:C0X03R;=136R<P7P8P9P:C;X03g00==513R:1722R9P7P8A6225A4225C:X99g00>V31R9'5R='5P1P<P=P7P8f4f3C0P5P1P:P9P7P8f8f7C0P5A2356P;P4O1[^:3R8\<P<\8A83;6f5P2P0f;f:C3f9E9X59X4:P4P5O2n2001000000120000000X1=X3<P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells asegs m a cs.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah72csh81ih91rh:1xp;1p;2p;4p;3p;6g000nj1<Tg001Nj24Tg001nj43Tg002Nj36Tg000Qj37Tg002ej35Tg003Bj4;Tg0000j30Tg004Yj41Tg0060j49Tg007BR0j22Tg007]j38Tg008?j6:Tg008ZR1g0098#<R21412R3P1P2f1R4f0R5C3g00==R636p,1Hg00;gR7p,1mR8A7125R9A5125R:C;X03g00:N503R;P7P8P9P:C1X03R:=036R91411R<P7P8A7115A5115C9X9<g00>V30R<'2R='2P0P;P=P7P8f4f3C1P5P0P9P<P7P8f8f7C1P5A6356P:P4O1[^:3R8\9P9\8A83:6P4P1P2f;f:C3f9E:X5<X39P4P5O2n2001000000120000000X1=X4;P4P5O2n2001000000121000000b8W2W7W6o"). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc asegs m a n.
Proof.
ltac2:(KReplay.run1 (kr_t_TopA_iodefs ()) ["Get"] "h01ph12H0h23Hinh31Xh42_Hh53_H0h61ah71ih81nh91rh:1xp;2p;4p;3p;1p;6g001Nj27Tg001nj43Tg002Nj32Tg000nj18Tg000Qj36Tg002ej34Tg003Bj4<Tg0000j31Tg004Yj4;Tg0060j40Tg007BR0j25Tg007]j39Tg008?j6:Tg008ZR11711R2P1P1f1R3f0R4C3g00>VR532p,1Hg0098#8R6,71R7g00;gR8p,1mR9A6164R:A4164R6C<X07g00:N31R;P8P9P:P6C;X07g00==517R7P8P9A6114A4114C0X92R6=125R:'5R<'5P0P;P<P8P9f4f3C0P4P0P7P:P8P9f8f7C0P4A2245P6P3O1[^:2R9\:P:\9A9265P4P1P1f;f:C3f9E:X3:X57P3P4O2n2001000000120000000X1<X4;P3P4O2n2001000000121000000b7W2X81W6o"). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
