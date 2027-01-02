(** * RelSpecT: the /tmp names of the minigzip hub, on #2049 (lps e8396b0b;          h1)

    On #2049 lps resolves EVERY name by one walk ([Fs.resolve]): there are no /tmp arms any more, and the hub's
    open and unlink relations ([RelSpecF.orel], [RelSpecF.urel]) already answer a /tmp name as they answer any
    other.  What stays here is the computable NAME TEST the walk proofs use to say "this is      <n>":
    [tmp_okp p] holds when [p] is "     " followed by one component <n> (nonempty, no separator, not "." or "..", at
    most NAME_MAX bytes), and [p] is shorter than PATH_MAX.  [tmp_okp_spec] gives what the open and unlink facts of
    Lib/Nodes need from it.  (The c0dd863a edition of this file reduced the /tmp arms of openat and unlinkat to the
    working-directory arms; that reduction is gone with the arms.) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei Open.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import RelSpec RelSpecF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.


Definition tmp_prefix : path := [Z_to_bv 8 47; Z_to_bv 8 116; Z_to_bv 8 109; Z_to_bv 8 112; Z_to_bv 8 47].

Definition tmp_okp (p : path) : bool :=
  match path_strip_prefix tmp_prefix p with
  | Some n =>
      negb (path_has_slash n) && negb (path_eqb n []) && negb (path_is_dirref n)
      && (length n <=? NAME_MAX)%nat && (length p <? path_max)%nat
  | None => false
  end.

Lemma tmp_okp_spec : forall p, tmp_okp p = true ->
  exists n, p = tmp_prefix ++ n /\ path_has_slash n = false /\ n <> [] /\ path_is_dirref n = false /\
    (length n <= NAME_MAX)%nat /\ (length p < path_max)%nat.
Proof.
  intros p H. unfold tmp_okp in H. destruct (path_strip_prefix tmp_prefix p) as [n|] eqn:E; [|discriminate H].
  apply path_strip_prefix_app in E.
  apply andb_prop in H as [H H5]. apply andb_prop in H as [H H4]. apply andb_prop in H as [H H3].
  apply andb_prop in H as [H1 H2].
  apply negb_true_iff in H1, H2, H3. apply Nat.leb_le in H4. apply Nat.ltb_lt in H5.
  exists n. split; [exact E|]. split; [exact H1|]. split; [|split; [exact H3|split; [exact H4|exact H5]]].
  intros ->. discriminate H2.
Qed.

Lemma tmp_okp_nonempty : forall p, tmp_okp p = true -> p <> [].
Proof. intros p H E. subst p. vm_compute in H. discriminate H. Qed.

(** A /tmp name is not a /proc/self/fd name: the two prefixes differ at their second byte. *)
Lemma tmp_okp_procfd : forall p, tmp_okp p = true -> proc_self_fd p = None.
Proof.
  intros p H. destruct (tmp_okp_spec p H) as (n & -> & _). unfold proc_self_fd. reflexivity.
Qed.

Lemma tmp_okp_len : forall p, tmp_okp p = true -> (length p < path_max)%nat.
Proof. intros p H. destruct (tmp_okp_spec p H) as (n & _ & _ & _ & _ & _ & H5). exact H5. Qed.
