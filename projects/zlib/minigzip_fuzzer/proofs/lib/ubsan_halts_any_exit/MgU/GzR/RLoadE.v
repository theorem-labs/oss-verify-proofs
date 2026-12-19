(** * MgU.GzR.RLoadE — gz_load's entry on MU (zlib 1.4, 0x21240) in TWO halves (      , 2026-11-13, for
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      MgU.GzR.PReadG's COPY arm)

    [RLoad.gzl_entry] pushes gz_load's frame AND stores [again] := 0 into the head in one segment, so its memory
    step writes the stack and the state block together. gz_read's COPY arm keeps a handle relation that is carried
    over stack writes by one lemma (writes away from the handle) and over head writes by another (the kit's
    [pr_rel_hd], which takes the state block as the only write). The two halves here give it one memory step for
    each:
    - [gzl_entry_a]: 0x21240 .. 0x2126c: the frame pushed, s0 = state (8-aligned: UBSan's check), nothing else stored;
    - [gzl_entry_b]: 0x2126c .. the call of __errno_location: s1 = have, s3 = len, s4 = buf, [again] := 0.
    Together they are [RLoad.gzl_entry]; the registers and the pcs are read from the same listing
    (                                   ). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Tac ZBridge Arr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzHead14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import RLoad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** After the frame push and the state pointer's alignment check: s1 = have comes next. *)
Definition PC_GZL_ENTRY_B : Z := (symaddr (Symbols.Ubsan.s_gz_load + 0x2c)%Z).

Section LoadE.
Variables (A lo : Z).
Variables (have nxt pos mode fd path size want inp outp direct how start past level strategy reset skip seek msg : Z).
Variables (pad1 : list byte).

Local Notation hdp p0 eof err := (gz_head have nxt pos mode fd path size want inp outp direct how start eof past
                                         level strategy reset skip seek err msg p0 pad1).

Hypothesis HA : 0 < A.
Hypothesis HAlo : A + GZ_STATE_SIZE <= lo.
Hypothesis Hlo : (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo.
Hypothesis HAal : A mod 8 = 0.

Local Notation frl j s5 s4 s3 s2 s1 s0 ra := [CB 8 j; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** Entry, first half: the frame pushed, s0 = state; only the stack is written. *)
Lemma gzl_entry_a : forall (B L H : Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 64 -> bv_unsigned sp < 2^63 ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists a0' m' j,
               ms' = MS (mkR ra (wz (bv_unsigned sp + -64)) gp tp t0 t1 t2 (wz A) s1 a0'
                             (wz B) (wz L) (wz H) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz PC_GZL_ENTRY_B) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' (bv_unsigned sp + -64) (frl j s5 s4 s3 s2 s1 s0 ra)
               /\ stk usegs m' lo (bv_unsigned sp + -64)
               /\ munch [(bv_unsigned sp - 64, bv_unsigned sp)] m m' /\ wmono usegs m m'
               /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz A) (wz B) (wz L) (wz H) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz GZ_LOAD) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros STK LO1 SP63 MI.
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp)] m) as MU.
  pose proof (wmono_refl usegs m) as WM.
  pose proof (gzl_land7 A HAal) as HAl7.
  unfold GZ_STATE_SIZE in HAlo. unfold GZ_LOAD, PC_GZL_ENTRY_B.
  carve_frame 64%nat STK.
  do 11 zs. rewrite ?HAl7. br_false.
  apply evt_done. do 3 eexists. split; [reflexivity|].
  split; [exact FR|]. split; [exact STK|]. split; [exact MU|]. split; [exact WM| eassumption].
Qed.

(** Entry, second half: s1 = have, s3 = len, s4 = buf, [again] := 0, to __errno_location; only the head is
    written. *)
Lemma gzl_entry_b : forall (p0 : list byte) (eof err B L H : Z)
    (ra sp gp tp t0 t1 t2 s1 a0 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word)
    (fc : bv 32) (m : mem),
  rw_cells usegs m A (hdp p0 eof err) ->
  mem_inv usegs m ->
  evt usegs (fun ms' => exists m',
               ms' = MS (mkR (wz PC_GZL_ERRNO_RET) sp gp tp t0 t1 t2 (wz A) (wz H) a0
                             (wz B) (wz L) (wz H) a4 a5 a6 a7 s2 (wz L) (wz B) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (wz GZL_ERRNO) fc None m' (seg_rom usegs)
               /\ rw_cells usegs m' A (hdp (pad0_ag 0 p0) eof err)
               /\ munch [(A, A + 136)] m m' /\ wmono usegs m m' /\ mem_inv usegs m')
    (MS (mkR ra sp gp tp t0 t1 t2 (wz A) s1 a0 (wz B) (wz L) (wz H) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (wz PC_GZL_ENTRY_B) fc None m (seg_rom usegs)).
Proof.
  intros until m. intros GH MI.
  pose proof (munch_refl [(A, A + 136)] m) as MU. pose proof (wmono_refl usegs m) as WM.
  assert (L12 : (12 <= length p0)%nat) by (eapply gz_head_pad0_len; exact GH).
  unfold gz_head in GH. unfold GZ_STATE_SIZE in HAlo. unfold PC_GZL_ENTRY_B, GZL_ERRNO, PC_GZL_ERRNO_RET.
  do 5 zs.
  apply evt_done. eexists. split; [reflexivity|].
  split; [apply head_again_set; [exact L12| exact GH]|].
  split; [exact MU|]. split; [exact WM| eassumption].
Qed.

End LoadE.
