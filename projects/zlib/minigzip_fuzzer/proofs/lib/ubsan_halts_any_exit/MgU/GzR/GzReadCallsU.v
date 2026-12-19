(** * MgU.GzR.GzReadCallsU — the callee facts the UBSan read walks take beyond [MgU.GzR.GzReadCallsG]
      (       , H-ubsan U5 (a), 2026-11-04). NEW.

    - [errno_spec4]: [GzReadCallsG.errno_spec] with the errno cell nonnull and 4-aligned in the post. UBSan's gz_load
      checks both before it loads errno (`beqz a0` and `and a1, a0, 3; bnez a1` to `unimp`, MU 0x20de0). musl's cell is
      at tp - 164 ([GzReadCallsG.errno_at]), so the instance's proof needs tp 4-aligned. [errno_spec4_spec] gives the
      plain form back. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls GzReadCallsG.
Import ListNotations.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ReadCallsU.
Variable segs : list Segment.
Context {St ptr DS IS Cl : Type}.
Variable gops : gz_ops (@M St) ptr DS IS.
Variable errno_stack : Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable errno_at : St -> mem -> Z -> Prop.

Local Notation call := (call_contract segs env frame).
Local Notation ret := (gret gops).

(** __errno_location(): a0 points at the errno cell (nonnull, 4-aligned, below 2^63), which holds [e]. *)
Definition errno_spec4 : Prop :=
  forall (O : list (ptr * Z)) (Kx : list (Z * Z)) (e : Z),
  call GZC_ERRNO errno_stack O (ret tt) [] Kx (fun _ => O)
    (fun _ s m _ _ _ _ _ _ _ _ _ => errno_at s m e)
    (fun _ s' m' a0' => exists P, a0' = wz P /\ rw_cells segs m' P [C4 (wz e)] /\ errno_at s' m' e
                                  /\ 0 < P < 2 ^ 63 /\ P mod 4 = 0).

Lemma errno_spec4_spec : errno_spec4 -> errno_spec segs gops errno_stack env frame errno_at.
Proof.
  intros H O Kx e. unfold call_contract in *. intros.
  eapply implM_mono; [eapply H; eassumption|].
  intros r s' ms' Hp. unfold gz_post in Hp |- *.
  destruct Hp as (q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & q8 & q9 & q10 & q11 & q12 & q13 & q14 & q15 & q16 & q17 &
                  E1 & E2 & E3 & E4 & E5 & (P & EP & HC & HE & _)).
  exists q0, q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14, q15, q16, q17.
  repeat (split; [eassumption|]). exists P. split; [exact EP|]. split; [exact HC| exact HE].
Qed.

End ReadCallsU.
