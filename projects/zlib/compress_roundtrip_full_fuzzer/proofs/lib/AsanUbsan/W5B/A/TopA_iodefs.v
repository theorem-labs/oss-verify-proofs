(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* w5b-carry (          ): A/TopA_iodefs.v, from W5A md5                                  *)
(* reloc_lits: moved to the unpatched link (b14-asanubsan-dry) *)
(* w5a-carry (            ): A/TopA_iodefs.v, source md5                                 , mover md5                                  *)
(* reloc-w5rta 00ba8ef7f1349b3d66bb1b0b2ad766f6 *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Cells ubsan_halts.Lib.Step Asan.Lib.ImageA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.A.Shadow.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB. From
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtSymsB. Local Notation symaddr x :=
  ltac:(let v := eval vm_compute in (x)%Z in exact v) (only parsing).
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Notation mem := (word -> option byte).

Definition io_rw : list (Z * list cell) :=
  [ (0xc2f70, [C8 (Z_to_bv 64 0xbfa48)]); (0xc2f78, [C8 (Z_to_bv 64 0xb67f8)])
  ; (0xc7a30, [C8 (Z_to_bv 64 0)])
  ; (0xc2fe8, [C8 (Z_to_bv 64 0xb628c)])
  ; (0xc2fd0, [C8 (Z_to_bv 64 0xbf85c)])
  ; (0xc99c0, [C8 (Z_to_bv 64 0xc99c8)])
  ; (0x15bcf2, [C1 (Z_to_bv 8 0)])     ].

Definition io_ro : list (Z * list cell) :=
  [ (0xc0aa0, [C8 (Z_to_bv 64 0x87d9c); C8 (Z_to_bv 64 0x34f4c)])
  ; (0xc1128, [C8 (Z_to_bv 64 0xc57f8)])
  ; (0xc1200, [C8 (Z_to_bv 64 0xb0910); C8 (Z_to_bv 64 0)])
  ; (0xc1e90, [C8 (Z_to_bv 64 0xc1128); C8 (Z_to_bv 64 0)])
  ; (0xc1eb0, [C8 (Z_to_bv 64 (symaddr RtSymsB.sec_asan_globals)); C8 (Z_to_bv 64 (symaddr (RtSymsB.sec_asan_globals + RtSymsB.secsz_asan_globals)))])
  ; (0xc1ef0, [C8 (Z_to_bv 64 0xc0ab0); C8 (Z_to_bv 64 0xc0aa0)])
  ; (0xc2f30, [C8 (Z_to_bv 64 0xc2f30)])
  ; (0xc2f90, [C8 (Z_to_bv 64 0xb9b90); C8 (Z_to_bv 64 0xb6a80); C8 (Z_to_bv 64 0xb9bac)])
  ; (0xc7990, [C4 (Z_to_bv 64 1)])
  ; (0x15bcfc, [C1 (Z_to_bv 8 1)])
  ; (0x15c020, [C1 (Z_to_bv 8 0)])
  ; (0xc2f50, [C8 (Z_to_bv 64 0xba214)])
  ; (0x15bda6, [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)])
  ; (0xc1ea0, [C8 (Z_to_bv 64 0xc1130)])
  ; (0xc1130, [C8 (Z_to_bv 64 0xc58e8)])
  ; (0xc2f68, [C8 (Z_to_bv 64 0xb2ecc)])
  ; (0x15bda5, [C1 (Z_to_bv 8 1)])
  ; (0xc2fc8, [C8 (Z_to_bv 64 0xb072c)])
    (* REAL(getcwd): the image's word at this cell is musl's getcwd + 0; the getcwd interceptor loads it and jumps
       to it (the getcwd walk at J reads this row) *)
    ; ((symaddr (RtSymsB.s__ZN14__interception11real_getcwdE + 0x0)), [C8 (Z_to_bv 64 (symaddr (RtSymsB.s_getcwd + 0x0)))]) ].
(*         (gzio k1r RT edition,           item 3, HSE): REAL(strerror), set by the interceptors' start-up to musl's
   strerror        ; read by the strerror interceptor that gz_error reaches (I_strerrorL's serr_rt_cells). *)

Definition io_acc : list (Z * Z) :=
  [ (0x10b74, 10)
  ; (0x147c8, 4)
  ; (0x15864, 17)
  ; (0x15840, 128)
  ; (0x1971f, 33)
  ; (0x1d7ed, 21)
  ; (0x1d802, 23)
  ; ((symaddr (RtSymsB.sec_rodata + 0xf6a0)), 128)
  ; (0x2081c, 7)
  ; (0x26368, 16)
  ; (0x5ec7c0, 16)
  ; (0xc1128, 8)       ].

Definition io_consts (m : mem) : Prop :=
  Forall (fun p => rw_cells asegs m (fst p) (snd p)) io_rw
  /\ Forall (fun p => ro_cells asegs m (fst p) (snd p)) io_ro
  /\ Forall (fun r => acc asegs m (fst r) (snd r)) io_acc.

Definition io_rngs : list (Z * Z) :=
  [ (0xc2f70, 0xc2f80); (0xc7a30, 0xc7a38); (0xc2fe8, 0xc2ff0); (0xc2fd0, 0xc2fd8); (0xc99c0, 0xc99c8); (0x15bcf2, 0x15bcf3);
    (0xc0aa0, 0xc0ab0); (0xc1128, 0xc1130); (0xc1200, 0xc1210); (0xc1e90, 0xc1ea0); (0xc1eb0, 0xc1ec0); (0xc1ef0, 0xc1f00);
    (0xc2f30, 0xc2f38); (0xc2f90, 0xc2fa8); (0xc7990, 0xc7994); (0x15bcfc, 0x15bcfd); (0x15c020, 0x15c021);
    (*                    (combined B row; the ASan W5A TopA_iodefs 1.4 edit,       ): the io cell's range at 1.4 is
       (       ,        ); the carried (       ,        ) was a half-moved 1.3.1 row end, reversed and so empty *)
    (0xc2f50, 0xc2f60); (0x15bda6, 0x15bda8); (0xc1ea0, 0xc1ea8); (0xc1130, 0xc1138); (0xc2f68, 0xc2f70); (0x15bda5, 0x15bda6);
    (0xc2fc8, 0xc2fd0) ].

Section Get.
Variable m : mem.
Hypothesis H : io_consts m.
Lemma io_rw_at : forall a cs, In (a, cs) io_rw -> rw_cells asegs m a cs.
Proof. intros a cs Hin. destruct H as (X & _ & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_ro_at : forall a cs, In (a, cs) io_ro -> ro_cells asegs m a cs.
Proof. intros a cs Hin. destruct H as (_ & X & _). exact (proj1 (Forall_forall _ _) X (a, cs) Hin). Qed.
Lemma io_acc_at : forall a n, In (a, n) io_acc -> acc asegs m a n.
Proof. intros a n Hin. destruct H as (_ & _ & X). exact (proj1 (Forall_forall _ _) X (a, n) Hin). Qed.
End Get.

Ltac io_in := cbn [io_rw io_ro io_acc In]; repeat (first [ left; reflexivity | right ]).
