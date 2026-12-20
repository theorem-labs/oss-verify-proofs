(** * Mg3.MgIStep — one inflate call of the gz layer as a function of the allocator's answer (       , minigzip S3,
      2026-11-03)

    GzI/IRealS's [gi_inflate_of] calls malloc (and reads fresh bytes) only for the window, at the first call that
    needs one.  [i_step i inb ao a]: its result when that malloc answers [a] ([Some (pw, jw)]: the block and its junk;
    [None]: NULL, the binary's MEM return).  [gi_inflate_step]: every result of [gi_inflate_of] at the instance is
    [i_step] at some answer, and the ghost's files are kept.  The read side's session (Mg3.MgRSess) is a list of such
    steps; the decode bridge R2 is stated over [i_step]. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWInit.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** One inflate call at the allocator's answer [a] for the window (read only at the first call that needs one). *)
Definition i_step (i : istate gptr) (inb : list Z) (ao : Z) (a : option (gptr * list Z))
    : istate gptr * Z * list Z * Z * option (list Z) :=
  if negb (izc_ok inb ao) then (i, 0, [], Z_STREAM_ERROR, None) else
  let zc := izc i inb ao in
  let r0 := inflate_p ivar_ref None (ii_x i) zc Z_NO_FLUSH in
  match ii_w i with
  | Some _ => ifin i (ii_w i) (fst r0)
  | None =>
      match snd r0 with
      | Some n =>
          match a with
          | Some (pw, jw) => ifin i (Some pw) (fst (inflate_p ivar_ref (Some (IB_WINDOW, jorc jw)) (ii_x i) zc Z_NO_FLUSH))
          | None => ifin i None (inflate_den ivar_ref (ii_x i) zc Z_NO_FLUSH)
          end
      | None => ifin i None (fst r0)
      end
  end.

Section IStep.
Context {CE__ : Ceiling}.

Theorem gi_inflate_step : forall (s0 : GSt) (i : istate gptr) (inb : list Z) (ao : Z),
  SALL (gq s0) (gr_i_inflate i inb ao) (fun r s => gq s0 s /\ exists a, r = i_step i inb ao a).
Proof.
  intros s0 i inb ao. unfold gr_i_inflate, gi_inflate_of, i_step.
  destruct (negb (izc_ok inb ao)).
  { apply SALL_ret. intros s Hs. split; [exact Hs|]. exists None. reflexivity. }
  cbv zeta. destruct (ii_w i) as [w|].
  { apply SALL_ret. intros s Hs. split; [exact Hs|]. exists None. reflexivity. }
  destruct (snd (inflate_p ivar_ref None (ii_x i) (izc i inb ao) Z_NO_FLUSH)) as [n|].
  2:{ apply SALL_ret. intros s Hs. split; [exact Hs|]. exists None. reflexivity. }
  eapply SALL_bind; [apply g_malloc_gq|]. intros [pw|].
  2:{ apply SALL_ret. intros s Hs. split; [exact Hs|]. exists None. reflexivity. }
  eapply SALL_bind; [apply g_fresh_gq'|]. intros jw.
  apply SALL_ret. intros s Hs. split; [exact Hs|]. exists (Some (pw, jw)). reflexivity.
Qed.

End IStep.
