(* SPDX-License-Identifier: MIT *)
(** * GzInst.GzBridgesC1 — gzclose_w's close on the instance

    [br_close_wr]: c2w's [GzC2W.PGzCloseW.close_wr_spec] (close(fd) of the write handle's fd, 0 or -1), written out
    at GzEnv's [genv] / [gframe], since GzInst does not import the c2w overlay.  In the c3 tree, which carries c2w,
    [br_close_wr] at a stack budget is [close_wr_spec] by conversion.  The proof is GzBridgesF's [br_close_rd]
    without the read side's empty file: musl's close at fd -1 or a real fd ([close_core]), the model's munr below
    3, the post by [close_gz_post] and [close_res]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Image Ceiling
  SysStep Nodes ITree Exec Decode Tac.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.P Require Import Rnd Layout.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzP Require Import GzCall.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes MuslSys.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzEnv GzGhost GzBrLib GzBridgesF.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Section WithCeiling.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Context {DS IS : Type}.
Variable strerror : Z -> list Z.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable d_init2 : Z -> Z -> M GSt (DS + Z).
Variable d_deflate : DS -> list Z -> Z -> Z -> (DS * Z * list Z * Z).
Variable d_reset : DS -> DS.
Variable d_params : DS -> Z -> Z -> Z -> (DS * list Z * Z).
Variable d_end : DS -> M GSt Z.
Variable i_init2 : M GSt (IS + Z).
Variable i_inflate : IS -> list Z -> Z -> M GSt (IS * Z * list Z * Z * option (list Z)).
Variable i_reset : IS -> IS.
Variable i_end : IS -> M GSt Z.
Local Notation gops := (gzops strerror vsnprintf d_init2 d_deflate d_reset d_params d_end i_init2 i_inflate i_reset
                                i_end).

(** musl's close and its __syscall_ret take 32 bytes. *)
Variable cstk : gz_callee -> Z.
Hypothesis CSTK_CLOSE : 32 <= cstk CClose.

Lemma br_close_wr : forall (O : list (gptr * Z)) (fd : Z), in_int fd ->
  call_contract psegs genv gframe (gzio_callee_pc CClose) (cstk CClose) O (c_close gops fd) [] (fp_of gaddr O)
    (fun _ => O) (fun _ _ _ _ a0 _ _ _ _ _ _ _ => a0 = gzw fd)
    (fun r _ _ a0' => match r with inl v => v = 0 /\ a0' = wz 0 | inr _ => a0' = gzw (-1) end).
Proof.
  intros O fd Hfd0 ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    F fc m c s lo Henv Ha0 Hlo Hsp Hfc. subst a0. rewrite (gzw_wz fd). unfold in_int in Hfd0.
  destruct (Z_lt_le_dec fd 3) as [Hlt | Hge]; [destruct (Z.eq_dec fd (-1)) as [Em | Hne]|].
  2: { (* an fd below 3 but -1: the model's munr *)
    unfold c_close. cbn [gsys_close gbind gret gzops]. unfold g_sys_close. cbv zeta.
    replace ((fd =? -1) || fd_rangeb fd) with false
      by (unfold fd_rangeb; symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; lia|];
          apply andb_false_iff; left; apply Z.leb_gt; lia).
    apply implM_bind with (Q1 := fun _ _ _ => False); [apply implM_unr| intros _ _ _ []]. }
  all: assert (Hfd : fd = -1 \/ 3 <= fd < 2 ^ 32) by lia.
  all: pose proof Henv as (HP & RC & AUX & SPB & B62 & ST & LOSP & LOC & LOG & (errv & ERR) & TP & MI & _).
  all: destruct (genv_errno c s m O sp tp lo Henv) as [TPv TP164].
  all: assert (Hlo32 : lo <= bv_unsigned sp - 32) by lia.
  all: change (gzio_callee_pc CClose) with close_entry.
  all: unfold c_close; cbn [gsys_close gbind gret gzops].
  all: apply (close_core fd _ s _ ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
                s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m errv lo);
         [exact Hfd | exact ST | exact ERR | exact MI | exact Hlo32
         | rewrite TPv; unfold RERRNO, GLOBALS_TOP in *; lia | exact TP164 |].
  all: intros a ms1 OK POST; cbv beta zeta; apply implM_ret; apply evt_done.
  all: apply (close_gz_post _ O [] (fp_of gaddr O) (fun _ => O) _ c s _ m lo fd (sret_z a) a
                ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc errv ms1 Henv Hlo32 Hfc eq_refl eq_refl
                (or_intror eq_refl) eq_refl POST).
  all: intros m'; destruct (close_res a OK) as [E1 E2]; rewrite E1, E2.
  all: destruct a as [e|v]; [destruct (e =? EINTR)|]; first [split; reflexivity | rewrite gzw_wz; reflexivity].
Qed.

End WithCeiling.
