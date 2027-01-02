(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 23 lemmas that no proof uses are taken out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Monad Prog ProgDetIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Definition Pn (n : node) (mo : Model) : Prop := nsafe n mo /\ no_enomem n mo /\ minv mo /\ m_halted mo = None.

Definition ans_ok (n : node) (rsp : resp) : Prop :=
  match n with
  | NMmap _ _ _ flags => Z.land flags MAP_FIXED_Z = 0%Z -> errno_of (eff_ret rsp) = None
  | NMprotect _ _ _ => errno_of (eff_ret rsp) = None
  | _ => True
  end.

Definition openable_b (p : list byte) (fs : Fs) : bool :=
  if (path_max <=? length p)%nat then false
  else match p with
       | [] => false
       | _ :: _ => if path_eqb p dot_path then true
                   else match fs_lookup fs p with None => false | Some _ => true end
       end.

Definition fd_free_b (fds : list (word * FdEntry)) : bool :=
  match fd_lookup fds (alloc_fd fds) with None => true | Some _ => false end.

Definition open_admits (p : list byte) (mo : Model) : bool := openable_b p (m_fs mo) && fd_free_b (m_fds mo).

Definition osel (sel : option bool) (n : node) (mo : Model) (rsp : resp) : Prop :=
  match sel, n with
  | Some b, NOpen p =>
      if b && open_admits p mo then errno_of (eff_ret rsp) = None else errno_of (eff_ret rsp) <> None
  | _, _ => True
  end.

Definition stepR (sel : option bool) (n : node) (mo : Model) (rsp : resp) (mo' : Model) (evs : list event) : Prop :=
  Pn n mo /\ nstep n mo rsp mo' evs /\ osel sel n mo rsp.

Definition nprog (sel : option bool) (n : node) (mo : Model) : Prop :=
  Pn n mo -> (exists rsp mo' evs, stepR sel n mo rsp mo' evs) \/ (exists code mo', nexit n mo code mo').

Section Logic.
Variable sel : option bool.
Variable X : list event -> Prop.

Fixpoint twfE {R} (t : itree node (exc R)) (mo : Model) (tr : list event)
    (P : R -> Model -> list event -> Prop) : Prop :=
  match t with
  | Ret r => match r with Unr => True | Ok a => P a mo tr end
  | Vis n k => nprog sel n mo
             /\ (forall code mo', nexit n mo code mo' -> X (tr ++ [ExitEv code (m_fs mo')]))
             /\ (forall rsp mo' evs, stepR sel n mo rsp mo' evs -> twfE (k rsp) mo' (tr ++ evs) P)
  end.

Section MSpecE.
Context {St : Type}.

Definition assnE : Type := St -> Model -> list event -> Prop.

Definition mspecE {A} (P : assnE) (m : M St A) (Q : A -> assnE) : Prop :=
  forall s mo tr, P s mo tr -> twfE (m s) mo tr (fun p mo' tr' => Q (fst p) (snd p) mo' tr').

End MSpecE.
End Logic.

Arguments assnE St : clear implicits.
