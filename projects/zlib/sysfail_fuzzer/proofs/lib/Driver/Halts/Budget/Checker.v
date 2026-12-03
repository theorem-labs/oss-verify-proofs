(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Export
  Prelude Dispatch Fs.ReadWrite Fs.Open Kernel.Exit Kernel.Time.PosixTimers.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.

Definition limit_check lim r :=
  match r with CheckOk m evs => CheckOk (set_model_limit lim m) evs
  | CheckReject => CheckReject | CheckUnmodeled => CheckUnmodeled end.

Ltac calc_head e :=
  lazymatch e with ?f _ => calc_head f | _ => e end.

Local Ltac limit_check_step :=
  cbv zeta beta iota;
  first [reflexivity |
    lazymatch goal with
    | |- limit_check _ ?c = ?c' =>
      lazymatch c with
      | match ?d with _ => _ end =>
        lazymatch c' with
        | match ?d' with _ => _ end =>
            change d' with d; destruct d
        | _ => fail 1 "unmatched branch:" c'
        end
      | _ => let f := calc_head c in unfold f
      end
    end].

Local Ltac limit_check_solve := repeat (progress limit_check_step).

Lemma budget_ret_only lim eff ret m es :
  limit_check lim (check_ret_only eff ret m es) = check_ret_only eff ret (set_model_limit lim m) es.
Proof. limit_check_solve. Qed.

Definition check_ignores_budget (c : CheckedArm) := forall i eff m hi,
  limit_check hi (ca_check c i eff m) = ca_check c i eff (set_model_limit hi m).


Lemma budget_sigpipe hi m :
  set_model_limit hi (LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.ReadWrite.raise_sigpipe m) =
  LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.ReadWrite.raise_sigpipe (set_model_limit hi m).
Proof.
  unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.ReadWrite.raise_sigpipe.
  change (m_sigpipe_default (set_model_limit hi m)) with (m_sigpipe_default m).
  change (m_sigmask (set_model_limit hi m)) with (m_sigmask m).
  destruct (negb (m_sigpipe_default m)), (Uapi.sigpipe_blocked (m_sigmask m)); reflexivity.
Qed.

Lemma limit_ok hi m es : limit_check hi (CheckOk m es) = CheckOk (set_model_limit hi m) es.
Proof. reflexivity. Qed.
Lemma limit_reject hi : limit_check hi CheckReject = CheckReject.
Proof. reflexivity. Qed.
Lemma limit_unmodeled hi : limit_check hi CheckUnmodeled = CheckUnmodeled.
Proof. reflexivity. Qed.

Ltac calc_model :=
  cbv beta iota zeta;
  first [reflexivity | apply budget_sigpipe |
    lazymatch goal with
    | |- set_model_limit _ ?c = ?c' =>
      lazymatch c with
      | match ?d with _ => _ end =>
        lazymatch c' with
        | match ?d' with _ => _ end => change d' with d; destruct d; calc_model
        end
      | _ => let f := calc_head c in unfold f; calc_model
      end
    end].

Lemma preserve_copyins hi reads eff c :
  limit_check hi (check_copyins_after reads eff c) =
  check_copyins_after reads eff (limit_check hi c).
Proof.
  destruct c; unfold check_copyins_after, check_copyins;
    destruct (access_ranges_eqb (eff_copyins eff) reads); reflexivity.
Qed.
Lemma preserve_getname hi i pre path eff m c :
  limit_check hi (check_getname_refusals i pre path eff m c) =
  check_getname_refusals i pre path eff (set_model_limit hi m) (limit_check hi c).
Proof.
  destruct c; try reflexivity.
  unfold check_getname_refusals, limit_check.
  destruct eff as [r [|?] [|?] [|?] [|?] ci]; try reflexivity.
  destruct (_ && _)%bool; reflexivity.
Qed.
Local Opaque read_cstr.
Local Lemma walk_limit hi mode i m path :
  walk_reached mode i (set_model_limit hi m) path = walk_reached mode i m path.
Proof.
  unfold walk_reached.
  destruct (read_cstr (in_mem i) path); reflexivity.
Qed.
Lemma preserve_walk hi mode i path eff m c :
  limit_check hi (check_walk_refusals mode i path eff m c) =
  check_walk_refusals mode i path eff (set_model_limit hi m) (limit_check hi c).
Proof.
  destruct c; try reflexivity.
  cbn [limit_check]. unfold check_walk_refusals.
  rewrite walk_limit.
  destruct (walk_reached mode i m path); [|reflexivity].
  destruct eff as [r [|?] [|?] [|?] [|?] [|?]]; try reflexivity.
  destruct (errno_ret_in _ _); reflexivity.
Qed.

Ltac calc_limit :=
  rewrite ?limit_ok, ?limit_reject, ?limit_unmodeled; cbv beta iota zeta;
  first [reflexivity | apply budget_ret_only |
    (rewrite preserve_getname; f_equal; calc_limit) |
    (rewrite preserve_copyins; f_equal; calc_limit) |
    (rewrite preserve_walk; f_equal; calc_limit) |
    lazymatch goal with |- CheckOk _ _ = CheckOk _ _ => f_equal; try calc_model end |
    lazymatch goal with
    | |- limit_check ?hi ?c = ?c' =>
      lazymatch c with
      | match ?d with _ => _ end =>
        lazymatch c' with
        | match ?d' with _ => _ end =>
          first [change d' with d; destruct d |
            let Hd := fresh in assert (Hd : limit_check hi d = d') by solve [calc_limit];
            rewrite <- Hd; clear Hd; destruct d]
        end; try calc_limit
      | _ => let f := calc_head c in unfold f; try calc_limit
      end
    end].

Ltac unbudgeted_checker arm :=
  unfold check_ignores_budget; intros; cbn [arm ca_check]; calc_limit.

 
Definition uses_budget (nr : Z) : Prop := List.In nr (214 :: 216 :: 222 :: 226 :: nil)%Z.
Definition handles c := uses_budget (ca_no c) \/ check_ignores_budget c.
