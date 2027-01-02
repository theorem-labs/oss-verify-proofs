(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* p2u-reloc (       ): W5P/P/F_extenddftf2.v                                  -> W5U/UR/F_extenddftf2.v; code numerals relocated to RtImageU (comments keep the plain values) *)
(* reloc_lits: moved to the unpatched link (v14-ubsan-dry) *)
(* w5-carry r2 (unit-d): P/F_extenddftf2.v, source md5                                 , mover md5                                  *)
(* reloc-w5rt 1c474102019ffc13ecb14cb1aa0fb294 *)
(* gzio c3: musl's __extenddftf2 (double -> binary128, gzio        ) in submission 5's vocabulary.  The proof is
   submission 13's (S13/Plain/F_extenddftf2, the IDENTICAL code moved to gzio's image by              ), carried
   over the framework bridge (                          ): msteps are isomorphic, submission 5's mem_inv implies
   submission 13's, and an empty footprint keeps submission 5's. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.PropExec
  ubsan_halts.Lib.MState ubsan_halts.Lib.Mem ubsan_halts.Lib.Exec ubsan_halts.Lib.Frame ubsan_halts.Lib.Image.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Common.PropExec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Common.SoftFloat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.S13.Lib.Exec Core.S13.Lib.Mem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Ubsan.W5U.UR.S13.Plain.F_extenddftf2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation psegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.

Definition extenddftf2_entry := (symaddr Symbols.Ubsan.s___extenddftf2)%Z.

Definition extenddftf2_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (R : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (SoftFloat.lo64 R)) (Z_to_bv 64 (SoftFloat.hi64 R))
                  a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ munch [] m m' /\ wmono psegs m m' /\ mem_inv psegs m'.

Lemma msteps_13_5 : forall segs a b,
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.S13.Lib.Exec.msteps segs a b -> msteps segs a b.
Proof.
  intros segs a b H. induction H as [ms | ms ms1 ms2 Hs _ IH].
  - apply msteps_refl.
  - eapply msteps_cons; [exact Hs | exact IH].
Qed.

Lemma mem_inv_5_13 : forall segs m, mem_inv segs m ->
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.S13.Lib.Mem.mem_inv segs m.
Proof. intros segs m H a b E. exact (mem_inv_ro segs m a b H E). Qed.

Lemma mem_inv_munch_nil : forall segs m m', mem_inv segs m -> munch [] m m' -> mem_inv segs m'.
Proof.
  intros segs m m' H MU a. specialize (H a). unfold mem_ok_at in *.
  rewrite (MU a I). exact H.
Qed.

Lemma extenddftf2_spec : forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte),
  mem_inv psegs m ->
  evt psegs (extenddftf2_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (SoftFloat.f128_of_d (bv_unsigned (reg_get F 10))) m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (symaddr Symbols.Ubsan.s___extenddftf2)) fc None m (seg_rom psegs)).
Proof.
  intros until m. intros MI.
  pose proof
    (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Ubsan.W5U.UR.S13.Plain.F_extenddftf2.extenddftf2_spec
                ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                F fc m (mem_inv_5_13 _ _ MI)) as E.
  destruct E as (ms' & HS & HQ).
  exists ms'. split; [exact (msteps_13_5 _ _ _ HS)|].
  destruct HQ as (b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & b8 & b9 & b10 & b11 & b12 & m' & E & MU & WM & _).
  exists b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, m'.
  split; [exact E|]. split; [exact MU|]. split; [exact WM|].
  exact (mem_inv_munch_nil _ _ _ MI MU).
Qed.
