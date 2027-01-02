(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Zlib_iface Zh_kit Z_ikit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZF_ISY_ENTRY : Z := 0x1eefc.    (* inflateSync *)
Definition ZF_ISY_B : Z := 0x1ef78.        (* cut B: the parameter checks passed *)
Definition ZF_ISY_DR : Z := 0x1efcc.       (* the drain loop's head *)
Definition ZF_ISY_S1 : Z := 0x1eff8.       (* the head of the search over buf *)
Definition ZF_ISY_J : Z := 0x1f040.        (* the join after the search over buf: have := got *)
Definition ZF_ISY_E : Z := 0x1f048.        (* cut E: the first-time drain is done *)
Definition ZF_ISY_S2 : Z := 0x1f074.       (* the head of the search over next_in *)
Definition ZF_ISY_G : Z := 0x1f0b8.        (* cut G: the input search is done *)
Definition ZF_ISY_RST_RA : Z := 0x1f100.   (* the return site of `jal inflateReset` at 0x1f0fc *)
Definition ZF_ISY_X : Z := 0x1f160.        (* the exit: a1 = the return code *)

(* [the 64-byte frame at sp - 64: 4 bytes never written, buf[4], then the saved s5 s4 s3 s2 s1 s0 ra] *)
Definition isy_frame (j0 jb : list byte) (s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 4 j0; CB 4 jb; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(* [what inflateSync may write: its stack window, the z_stream, the state's head and its sane / back words] *)
Definition isy_W (L : ilay) (lo : Z) (sp : word) : list (Z * Z) :=
  [(lo, bv_unsigned sp); (il_S L, il_S L + 112); (il_As L, il_As L + 168); (il_As L + 7160, il_As L + 7168)].

(* [a return of inflateSync with the code rc and the memory m': the callee-saved registers and sp as at entry, memory
    changed inside W] *)
Definition isy_retm (rc : Z) (W : list (Z * Z)) (lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m m' : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegs)
    /\ a0 = wint rc
    /\ munch W m m' /\ wmono psegs m m' /\ mem_inv psegs m'
    /\ stk psegs m' lo (bv_unsigned sp).

Definition isy_ret (rc : Z) (W : list (Z * Z)) (lo : Z)
    (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state -> Prop :=
  fun ms' => exists m', isy_retm rc W lo ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m m' ms'.
