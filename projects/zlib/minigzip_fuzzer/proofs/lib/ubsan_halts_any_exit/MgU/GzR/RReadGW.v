(** * MgU.GzR.RReadGW — gz_read's GZIP arm on MU (zlib 1.4): the x.have read-and-clear after gz_decomp, stated
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      on the head's FIRST WORD only (      , 2026-11-13, for MgU.GzR.PReadG's GZIP arm)

    [RReadG.grz_ret_a] takes the whole head at [A]. After gz_decomp at user = true the handle's relation holds only
    once x.have = 0 is stored (1.4: after both results), so at gz_decomp's return the P level has the word
    [x.have] alone ([PDecompGS.gz_decomp_spec14]'s clause). [grz_ret_aW] is the same two instructions (0x20bd4:
    lw a1,0(s0); sw zero,0(s0)) over that one cell. *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Section ReadGW.
Variables (A lo : Z).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.

(** The register file in gz_read's loop (RRead's): s0 = state, s1 = [got], s2 = [len] left, s3 = [buf], s4 = -1,
    s5 = 2^32 - 1, s6 = 1. *)
Local Notation LR ra' sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6 :=
  (mkR ra' sp gp tp t0 t1 t2 (wz A) (wz got) a0 a1 a2 a3 a4 a5 a6 a7 (wz len) (wz buf) (wz (-1)) (wz 4294967295)
       (wz 1) s7 s8 s9 s10 s11 t3 t4 t5 t6).

(** gz_decomp returned [r]: a1 = x.have, x.have = 0; at n's store. Only the head's first word is read and
    written. *)
Lemma grz_ret_aW : forall (len buf got r have : Z)
    (sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem),
  rw_cells usegs m A [C4 (wz have)] -> 0 <= have < 2^31 -> mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (LR (wz PC_GRZ_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) (wz have)
                            a2 a3 a4 a5 a6 a7 len buf got s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GRZ_N) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A [C4 (wz 0)]
               /\ munch [(A, A + 4)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (LR (wz PC_GRZ_RET) (wz (bv_unsigned sp + -80)) gp tp t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 len buf got
            s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz PC_GRZ_RET) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH HH MI.
  pose proof (munch_refl [(A, A + 4)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  unfold GZ_STATE_SIZE in HAlo.
  unfold PC_GRZ_RET, PC_GRZ_N. do 2 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [exact GH|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

End ReadGW.
