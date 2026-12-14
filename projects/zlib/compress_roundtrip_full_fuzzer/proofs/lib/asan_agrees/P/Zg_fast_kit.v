(* reloc-zl14g5 4b00071cbb0fe1d095a133d105416cdb *)
(* [comment removed for export] *)
(* reloc_lits: moved to the unpatched link *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.P.InitMem plain_halts.P.Z_kit plain_halts.P.Z_dview asan_agrees.P.Z_drep asan_agrees.P.Z_dkit asan_agrees.P.Z_trees_iface asan_agrees.P.Z_defl_iface asan_agrees.P.Z_slow_kit asan_agrees.P.Z_tr_rod.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Z Require Import ZIface DeflateState DeflateLz DeflateBlk FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition Z_FAST_AOUT : Z := 0x1ba14.
Definition Z_FAST_HEAD : Z := 0x1ba24.
Definition Z_FAST_HASH : Z := 0x1ba50.
Definition Z_FAST_MTEST : Z := 0x1bacc.
Definition Z_FAST_DIST : Z := 0x1bad4.
Definition Z_FAST_LMCALL : Z := 0x1bca0.
Definition Z_FAST_LIT : Z := 0x1bcb0.
Definition Z_FAST_FBA : Z := 0x1bd40.
Definition Z_FAST_TAIL : Z := 0x1be08.
Definition Z_FAST_FBB : Z := 0x1be2c.
Definition Z_FAST_FBC : Z := 0x1be50.
Definition Z_FAST_EPI : Z := 0x1bfd8.

(* 1.4 (zl14-cmp): sp+0 is never written (junk), 0xffffffff moves to sp+8, &dyn_dtree lives in s9 (no frame slot),
   _length_code / _dist_code are pc-relative in s4 / s8 (1.3.1: GOT loads into s9 / s4), 0xffff moves s8 -> s11. *)
Definition fast_frame (j0 : list byte) (flush : Z) (r : sregs) : list cell :=
  [CB 8 j0; C8 (wz 4294967295); C8 (wz flush); C8 (r_s11 r); C8 (r_s10 r); C8 (r_s9 r); C8 (r_s8 r); C8 (r_s7 r); C8 (r_s6 r);
   C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition fastR (L : dlay) (r : sregs) (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31 : word) : bvmap 5 word :=
  mkR x1 (wz (bv_unsigned (r_sp r) + -128)) (r_gp r) (r_tp r) x5 x6 x7 (wz (dl_As L)) (wz 261) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
      (wz Z_LENGTH_CODE) (wz (-1)) (wz (dl_As L + 212)) (wz (dl_As L + 5888)) (wz Z_DIST_CODE) (wz (dl_As L + 2504)) (wz 3) (wz 65535) x28 x29 x30 x31.









Lemma fst_prf : forall {A B} (a : A) (b : B), fst (a, b) = a. Proof. reflexivity. Qed.
Lemma snd_prf : forall {A B} (a : A) (b : B), snd (a, b) = b. Proof. reflexivity. Qed.

Section KIT.
Variables (L : dlay) (flush : Z) (inp : list Z) (rest0 : list byte) (lo : Z) (r : sregs) (F : bvmap 5 word) (fc : bv 32) (me : mem).

End KIT.
