(** * GzM.MOpenFl — gz_open's mode string and open words (         k1, #2049)

    The flag part of GzM/MOpen, in a text of its own: minigzip's gzopen (MgT/TdGzOpen) takes only these lemmas of
    MOpen.  [pm_okp], [mo_mode0], [mo_parse], [mo_lor_lf], [mo_ow_read], [mo_word_ok] are MOpen's word for word.
    #2049: a file fd holds an inode and GzSt's open binds what the name RESOLVES to ([GzSt.open_target]), so
    [mo_rd_fl], [mo_wr_fl], [mo_ap_fl] now say which arm of [open_target] each word takes: the read word opens as
    the word 0 does; the write and append words are write-create words, append only for "a", exclusive with
    'x'.  MOpen's gzopen proof is gzio's (a relative name, kept to [munr] by the #2049 ghost); with this text MOpen
    can leave minigzip's cones. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzLib GzRead GzWrite GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** What gz_open's mode loop keeps: a mode it knows, a level of '0'..'9' or the default, one of the five
    strategies, direct -1 ('G', 1.4), 0 or 1 ('T'). *)
Definition pm_okp (p : gzmode) : Prop :=
  (pm_mode p = GZ_NONE \/ pm_mode p = GZ_READ \/ pm_mode p = GZ_WRITE \/ pm_mode p = GZ_APPEND)
  /\ -1 <= pm_level p <= 9 /\ 0 <= pm_strategy p <= 4 /\ (pm_direct p = -1 \/ pm_direct p = 0 \/ pm_direct p = 1).

Lemma mo_mode0 : pm_okp mode0.
Proof. unfold pm_okp, mode0, GZ_NONE, Z_DEFAULT_COMPRESSION, Z_DEFAULT_STRATEGY. cbn. lia. Qed.

Lemma mo_parse : forall m p pm, pm_okp p -> parse_mode m p = Some pm -> pm_okp pm.
Proof.
  induction m as [|c m IH]; intros p pm Hp E; cbn [parse_mode] in E.
  - injection E as <-. exact Hp.
  - destruct Hp as (Hm & Hl & Hs & Hd).
    repeat match type of E with
           | (if ?b then _ else _) = _ => let Eb := fresh "Eb" in destruct b eqn:Eb
           end;
    first [ discriminate E
          | eapply IH; [| exact E]; unfold pm_okp;
            cbn [pm_mode pm_level pm_strategy pm_direct pm_set_mode pm_set_level pm_set_strategy pm_set_direct
                 pm_set_cloexec pm_set_excl pm_set_nonblock];
            repeat match goal with H : (_ && _) = true |- _ => apply andb_true_iff in H; destruct H end;
            repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H end;
            unfold GZ_NONE, GZ_READ, GZ_WRITE, GZ_APPEND, Z_FILTERED, Z_HUFFMAN_ONLY, Z_RLE, Z_FIXED in *;
            repeat split; lia ].
Qed.

(** 1.4: gz_oflag takes the 'N' flag (O_NONBLOCK), which lps's open ignores on a regular file
    ([open_ignored_flags]), so every word below is the same as without it. *)
Lemma mo_lor_lf : forall m ce ex nb, Z.lor (gz_oflag m ce ex nb) O_LARGEFILE = gz_oflag m ce ex nb.
Proof.
  intros m ce ex nb. unfold gz_oflag. rewrite <- Z.lor_assoc. f_equal.
  rewrite (Z.lor_comm (Z.lor O_LARGEFILE _) O_LARGEFILE), Z.lor_assoc, Z.lor_diag. reflexivity.
Qed.

Lemma mo_ow_read : forall ce ex nb, open_word (gz_oflag GZ_READ ce ex nb) = 0.
Proof. intros [|] [|] [|]; reflexivity. Qed.

(** Each word gz_open opens with is one the nodes cover ("wx" too, since 21a02c9112). *)
Lemma mo_word_ok : forall md ce ex nb, md = GZ_READ \/ md = GZ_WRITE \/ md = GZ_APPEND ->
  oflags_okb (gz_oflag md ce ex nb) = true.
Proof. intros md ce ex nb [-> | [-> | ->]]; destruct ce, ex, nb; reflexivity. Qed.

(** #2049: the read word opens as the word 0 does (the folder, the file's inode or the device the name resolves
    to, the file system as it was). *)
Lemma mo_rd_fl : forall ce ex nb fs P, open_target fs P (gz_oflag GZ_READ ce ex nb) = open_target fs P 0.
Proof. intros ce ex nb fs P. unfold open_target, open_res. rewrite mo_ow_read. reflexivity. Qed.

(** #2049: the write word ("w", "wx") is a write-create word, not an append, exclusive with 'x'. *)
Lemma mo_wr_fl : forall ce ex nb,
  open_word (gz_oflag GZ_WRITE ce ex nb) <> 0 /\ open_appendb (gz_oflag GZ_WRITE ce ex nb) = false
  /\ open_exclb (gz_oflag GZ_WRITE ce ex nb) = ex.
Proof.
  intros [|] [|] [|]; (split; [let H := fresh in intro H; vm_compute in H; discriminate H|]);
    split; reflexivity.
Qed.

(** #2049: the append word ("a", "ax") is a write-create word, an append, exclusive with 'x'. *)
Lemma mo_ap_fl : forall ce ex nb,
  open_word (gz_oflag GZ_APPEND ce ex nb) <> 0 /\ open_appendb (gz_oflag GZ_APPEND ce ex nb) = true
  /\ open_exclb (gz_oflag GZ_APPEND ce ex nb) = ex.
Proof.
  intros [|] [|] [|]; (split; [let H := fresh in intro H; vm_compute in H; discriminate H|]);
    split; reflexivity.
Qed.
