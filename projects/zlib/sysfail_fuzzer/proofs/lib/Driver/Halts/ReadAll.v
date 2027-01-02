(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Nodes NodesEvs Decode RelSpecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Sim MPaths STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ReadFrame ReadOpen ReadLoop ReadBody.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.



Lemma tsafe_mbind_l : forall {A B} (m : Monad.M PState A) (f : A -> Monad.M PState B) s mo,
  tsafe nstep nsafe (mbind m f s) mo ->
  tsafe nstep nsafe (m s) mo /\ (forall tr a s' mo', tpath nstep (m s) mo tr (Ok (a, s')) mo' -> tsafe nstep nsafe (f a s') mo').
Proof.
  intros A B m f s mo H. unfold mbind in H. apply tsafe_ebind in H as [H1 H2]. split; [exact H1|].
  intros tr a s' mo' Hp. exact (H2 _ _ _ Hp).
Qed.

Lemma tpath_mbind_l : forall {A B} (m : Monad.M PState A) (f : A -> Monad.M PState B) s mo tr r mo',
  tpath nstep (mbind m f s) mo tr r mo' ->
  (tpath nstep (m s) mo tr Unr mo' /\ r = Unr)
  \/ exists tr1 a s1 mo1 tr2, tpath nstep (m s) mo tr1 (Ok (a, s1)) mo1 /\ tpath nstep (f a s1) mo1 tr2 r mo' /\ tr = tr1 ++ tr2.
Proof.
  intros A B m f s mo tr r mo' H. unfold mbind in H.
  apply tpath_ebind in H as [H|(tr1 & [a s1] & mo1 & tr2 & H1 & H2 & E)]; [left; exact H| right].
  exists tr1, a, s1, mo1, tr2. auto.
Qed.

Section All.
Context {rc : runConstT}.
Variable rs : Z.

Lemma read_all_content : forall path s mo tr buf content s' mo',
  tsafe nstep nsafe (read_all (St:=PState) Prog.io raw_malloc raw_free rs path s) mo ->
  tpath nstep (read_all (St:=PState) Prog.io raw_malloc raw_free rs path s) mo tr (Ok (RdDone buf content, s')) mo' ->
  exists k ino, ores_of 0 mo (map (Z_to_bv 8) path) = Fs.RFound k (Fs.EFile ino)
                /\ content = map bv_unsigned (Fs.fs_ino_data (m_fs mo) ino).
Proof.
  intros path s mo tr buf content s' mo' HS Hp. unfold read_all in HS, Hp.
  unfold mbind at 1 in HS. apply tsafe_ebind in HS as [_ HS2].
  apply tpath_sys_then' in Hp as (rsp & mo1 & evs & Hst & HC).
  destruct HC as [(E & _ & _ & _)|(a & tr2 & Hd & Hp2 & _)]; [discriminate E|].
  assert (Hm : tpath nstep (msys (St:=PState) (NOpenR (map (Z_to_bv 8) path)) dec_open s) mo evs (Ok (a, s)) mo1)
    by (apply tpath_msys_ok; exists rsp; auto).
  specialize (HS2 _ _ _ Hm). cbn [fst snd] in HS2. cbv beta in Hp2.
  destruct a as [e|fd].
  - pose proof (tpath_seq_ret _ _ _ _ _ _ _ _ Hp2) as E. discriminate E.
  - destruct (nstep_openr_file _ _ _ _ _ _ Hst Hd) as (Efs1 & _ & ent & Hlk1 & Hent).
    unfold mbind at 1 in HS2. apply tsafe_ebind in HS2 as [HSm HSk].
    unfold mbind at 1 in Hp2. apply tpath_ebind in Hp2 as [[_ E]|(tr3 & [b s2] & mo2 & tr4 & Hp3 & Hp4 & _)];
      [discriminate E|].
    pose proof (raw_malloc_frame _ _ _ _ _ _ HSm Hp3) as HV.
    destruct (PTotal.vm_only_tables _ _ HV) as [Efd2 Efs2].
    specialize (HSk _ _ _ Hp3). cbn [fst snd] in HSk, Hp4.
    destruct b as [buf0|].
    2:{ pose proof (tpath_seq_ret _ _ _ _ _ _ _ _ Hp4) as E. discriminate E. }
    apply tsafe_mbind_l in HSk as [HSl _].
    apply tpath_mbind_l in Hp4 as [[_ E]|(tr5 & res & s3 & mo3 & tr6 & Hp5 & Hp6 & _)]; [discriminate E|].
    set (P := fun p => exists k, ores_of 0 mo (map (Z_to_bv 8) path) = Fs.RFound k (Fs.EFile p)).
    assert (HI : RINV (m_fs mo) P fd (mkRd buf0 65536 []) mo2).
    { unfold RINV. cbn [rd_content rd_cap]. split; [rewrite (m_fs_of_fsys _ _ Efs2), (m_fs_of_fsys _ _ Efs1); reflexivity|].
      split; [unfold MAX_INPUT; lia|]. split; [unfold zlength; cbn; lia|].
      intros p off Hl. rewrite Efd2, Hlk1 in Hl. injection Hl as ->.
      destruct (Hent p off eq_refl) as (-> & HP). split; [exact HP|]. split; [reflexivity| reflexivity]. }
    pose proof (loop_content rs (m_fs mo) P READ_FUEL fd path _ _ _ _ _ _ _ HI HSl Hp5) as Hout.
    cbn [fst snd] in Hp6. destruct res as [|b' c'].
    + apply (tpath_mret (st:=nstep)) in Hp6 as (E & _ & _). discriminate E.
    + destruct Hout as (p & (k & Ho) & Ec). exists k, p. split; [exact Ho|].
      apply tpath_sys_then' in Hp6 as (rsp7 & mo7 & evs7 & _ & HC7).
      destruct HC7 as [(E & _ & _ & _)|(a7 & tr7 & _ & Hp7 & _)]; [discriminate E|].
      cbv beta in Hp7. apply (tpath_mret (st:=nstep)) in Hp7 as (E & _ & _). injection E as _ ->.
      exact Ec.
Qed.
End All.
