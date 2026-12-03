(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs Progress.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ITree Nodes NodesEvs Decode RelSpecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Sim MPaths STree Malloc Stdio PState Driver Prog.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import ReadFrame ReadOpen ReadLoop ReadBody ReadAll.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.



Definition counting_requested_fs (fs : Fs.Fs) (cwd : Fs.path) (argv : list (list byte)) : Prop :=
  match argv with
  | [_; name] =>
      match Fs.resolve (Fs.WalkFull true false) fs cwd name with
      | (Fs.RFound _ (Fs.EFile i), _, _) =>
          match Fs.fs_ino_data fs i with
          | _ :: b1 :: _ => Z.testbit (bv_unsigned b1) 7 = true
          | _ => False
          end
      | _ => False
      end
  | _ => False
  end.

Lemma tall_tpath : forall {R} (Q : R -> Prop) (t : itree node (exc R)) mo tr r mo',
  tall Q t -> tpath nstep t mo tr (Ok r) mo' -> Q r.
Proof.
  intros R Q t. induction t as [x|n k IH]; intros mo tr r mo' Ht Hp.
  - cbn in Hp. destruct Hp as (E & _ & _). subst x. exact Ht.
  - cbn in Hp. destruct Hp as (rsp & mo1 & evs & tr' & _ & Hp & _). exact (IH rsp mo1 tr' r mo' (Ht rsp) Hp).
Qed.

Lemma tpath_seq2_ret : forall {A B C} (m1 : Monad.M PState A) (m2 : Monad.M PState B) (c : C) s mo tr x s' mo',
  tpath nstep (mbind m1 (fun _ => mbind m2 (fun _ => mret c)) s) mo tr (Ok (x, s')) mo' -> x = c.
Proof.
  intros A B C m1 m2 c s mo tr x s' mo' Hp.
  apply tpath_mbind_any in Hp as [[_ E]|(tr1 & a & s1 & mo1 & tr2 & _ & Hp & _)]; [discriminate E|].
  cbv beta in Hp. exact (tpath_seq_ret _ _ _ _ _ _ _ _ Hp).
Qed.

Lemma bytes_unsigned_back : forall (l : list byte), map (Z_to_bv 8) (map bv_unsigned l) = l.
Proof.
  intros l. rewrite map_map. induction l as [|b l IH]; cbn; [reflexivity|].
  rewrite (stdpp.bitvector.definitions.Z_to_bv_bv_unsigned 8 b), IH. reflexivity.
Qed.

Lemma testbit15_le16 : forall (b0 b1 : byte) (rest : list Z),
  Z.testbit (le16 (bv_unsigned b0 :: bv_unsigned b1 :: rest)) 15 = Z.testbit (bv_unsigned b1) 7.
Proof.
  intros b0 b1 rest.
  change (le16 (bv_unsigned b0 :: bv_unsigned b1 :: rest)) with (bv_unsigned b0 + bv_unsigned b1 * 256).
  pose proof (bv_unsigned_in_range _ b0) as [H0 H0'].
  pose proof (bv_unsigned_in_range _ b1) as [H1 _].
  change (bv_modulus 8) with 256 in H0'.
  set (x := bv_unsigned b0) in *. set (y := bv_unsigned b1) in *.
  rewrite (Z.mul_comm y 256).
  replace 15 with (7 + 8) by reflexivity.
  rewrite <- (Z.div_pow2_bits (x + 256 * y) 8 7) by lia.
  f_equal. change (2 ^ 8) with 256.
  rewrite (Z.add_comm x), (Z.mul_comm 256), Z.div_add_l by lia.
  rewrite (Z.div_small x) by lia. lia.
Qed.

Section Main.
Context {rc : runConstT}.
Variable rs : Z.
Variable runD : Z -> list Z -> list Z -> Monad.M PState (Z * Z).
Hypothesis RUN_STATUS : forall bitmap config payload s, tall (fun p => fst (fst p) = 0 \/ fst (fst p) = 3) (runD bitmap config payload s).

 
Lemma main_code : forall argv s mo tr code s' mo',
  tsafe nstep nsafe (main_modelD Prog.io raw_malloc raw_free rs runD (argv_Z argv) s) mo ->
  tpath nstep (main_modelD Prog.io raw_malloc raw_free rs runD (argv_Z argv) s) mo tr (Ok (code, s')) mo' ->
  code = 2
  \/ exists a0 a1 k ino status n, argv = [a0; a1]
       /\ ores_of 0 mo a1 = Fs.RFound k (Fs.EFile ino)
       /\ (6 <= length (Fs.fs_ino_data (m_fs mo) ino))%nat
       /\ (status = 0 \/ status = 3)
       /\ code = (if Z.testbit (le16 (map bv_unsigned (Fs.fs_ino_data (m_fs mo) ino))) 15 then count_status n else status).
Proof.
  intros argv s mo tr code s' mo' HS Hp. unfold main_modelD in HS, Hp. unfold argv_Z in HS, Hp.
  rewrite length_map in HS, Hp.
  destruct (negb (Z.of_nat (length argv) =? 2)) eqn:Ea.
  { left. exact (tpath_seq_ret _ _ _ _ _ _ _ _ Hp). }
  apply negb_false_iff, Z.eqb_eq in Ea.
  destruct argv as [|a0 [|a1 [|a2 rest]]]; cbn [length] in Ea; try lia.
  cbn [nth map] in HS, Hp.
  unfold mbind at 1 in HS. apply tsafe_ebind in HS as [HSr _].
  apply tpath_mbind_any in Hp as [[_ E]|(tr1 & ra & s1 & mo1 & tr2 & Hp1 & Hp2 & _)]; [discriminate E|].
  cbv beta in Hp2. destruct ra as [|buf content].
  { left. apply (tpath_mret (st:=nstep)) in Hp2 as (E & _ & _). injection E as -> _. reflexivity. }
  destruct (read_all_content rs _ _ _ _ _ _ _ _ HSr Hp1) as (k & ino & Ho & Ec).
  rewrite bytes_unsigned_back in Ho. cbv zeta in Hp2.
  destruct (zlength content <? HDR_MIN) eqn:E1.
  { left. exact (tpath_seq2_ret _ _ _ _ _ _ _ _ _ Hp2). }
  destruct (zlength content <? HDR_MIN + Z.land (le16 content) 32767) eqn:E2.
  { left. exact (tpath_seq2_ret _ _ _ _ _ _ _ _ _ Hp2). }
  apply tpath_mbind_any in Hp2 as [[_ E]|(tr3 & [status n] & s2 & mo2 & tr4 & Hp3 & Hp4 & _)]; [discriminate E|].
  pose proof (tall_tpath _ _ _ _ _ _ (RUN_STATUS _ _ _ _) Hp3) as Hst. cbn [fst] in Hst.
  cbv beta iota in Hp4. pose proof (tpath_seq_ret _ _ _ _ _ _ _ _ Hp4) as ->.
  right. exists a0, a1, k, ino, status, n. split; [reflexivity|]. split; [exact Ho|].
  split; [| split; [exact Hst| rewrite Ec; reflexivity]].
  apply Z.ltb_ge in E1. rewrite Ec in E1. unfold zlength, HDR_MIN in E1. rewrite length_map in E1. lia.
Qed.

 
Lemma main_code_not_counting : forall argv s mo tr code s' mo',
  ~ counting_requested_fs (m_fs mo) (m_cwd mo) argv ->
  tsafe nstep nsafe (main_modelD Prog.io raw_malloc raw_free rs runD (argv_Z argv) s) mo ->
  tpath nstep (main_modelD Prog.io raw_malloc raw_free rs runD (argv_Z argv) s) mo tr (Ok (code, s')) mo' ->
  code = 0 \/ code = 2 \/ code = 3.
Proof.
  intros argv s mo tr code s' mo' HC HS Hp.
  destruct (main_code argv s mo tr code s' mo' HS Hp) as [->|(a0 & a1 & k & ino & status & n & -> & Ho & Hl & Hst & ->)];
    [right; left; reflexivity|].
  destruct (Fs.fs_ino_data (m_fs mo) ino) as [|b0 [|b1 rest]] eqn:Ed; cbn in Hl; try lia.
  cbn [map]. rewrite testbit15_le16.
  destruct (Z.testbit (bv_unsigned b1) 7) eqn:Eb.
  - exfalso. apply HC. unfold counting_requested_fs, Fs.resolve. unfold ores_of in Ho.
    change (oword_md 0) with (Fs.WalkFull true false) in Ho. rewrite Ho, Ed. exact Eb.
  - destruct Hst as [-> | ->]; [left| right; right]; reflexivity.
Qed.

End Main.
