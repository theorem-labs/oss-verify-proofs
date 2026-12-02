(** * W5D.TsemGoodA —                   (the ASan halts row's core, H3:               /       ;                  (a)).
    NEW.  Good(T) for the model's trace sets: for ANY tree, W5D/ImplJA's tsem at A4's node relation RtPairA.nstep_ok
    and Lib/Nodes' nexit shows no KillEv, and every ExitEv code it shows is a byte (AnyExit.codes), given the same of
    the continuation.  [tsem_good_knil] is the whole-program case (the continuation kexc .. t_nil).
    - a node step's events are WriteEv only ([nstep_ok_writes]: NWritev's writes, every other arm `evs = []`, NOpenF /
      NUnlinkat through RelSpecF's wcreate_res / unlink_res, whose Ok outcomes carry []); NExit has no step;
    - the exit relation's code is `c & 255` (HaltsAllowed.any_exit_covers). *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.EquivalenceDefinition Require Import HaltsAllowed.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.Lib Require Import ITree Nodes NodesRt RelSpecF.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.ImplJA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZL2.RtPairA.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.W5D.RzMustExitA.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.
(* kitfix4 alias stage: Module SA := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg expanded *)
Import ListNotations.

Lemma is_prefix_in : forall {A : Type} (l1 l2 : list A) x, is_prefix l1 l2 -> In x l1 -> In x l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2 x Hp Hin; [destruct Hin|].
  destruct l2 as [|b l2]; [destruct Hp|]. destruct Hp as (-> & Hp).
  destruct Hin as [-> | Hin]; [left; reflexivity| right; exact (IH l2 x Hp Hin)].
Qed.

Ltac kill_outcome H :=
  cbv zeta beta in H;
  repeat match type of H with
         | context [if ?b then _ else _] => destruct b
         | context [match ?x with _ => _ end] => destruct x
         end;
  repeat match goal with
         | H : exists _, _ |- _ => destruct H
         | H : _ /\ _ |- _ => destruct H
         | H : _ \/ _ |- _ => destruct H
         end;
  congruence.

(* lps's outcome constructor (Lib/ITree's exc also has an Ok) *)
Local Notation OkO := LinuxProcessSemantics.LinuxProcessSem.Monad.Ok.

Lemma wcreate_res_nil : forall fl p m eff mo' evs, wcreate_res fl p m (OkO eff mo' evs) -> evs = [].
Proof. intros fl p m eff mo' evs H. unfold wcreate_res, create_res in H. kill_outcome H. Qed.

Lemma unlink_res_nil : forall rmdir p m eff mo' evs, unlink_res rmdir p m (OkO eff mo' evs) -> evs = [].
Proof.
  (* 7706 / #2049: unlink_res's Ok arm states evs = [] first, then the relation urel *)
  intros rmdir p m eff mo' evs H. unfold unlink_res in H.
  destruct rmdir; [destruct H|]. destruct H as [He _]. exact He.
Qed.

(*         (7706 / v6 harness): NFstat's node relation is a check_fstat answer; an Ok answer of it carries no
   event (the same case split as Lib/Nodes' check_fstat_shape). *)
Module CSt := LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Stat.
Module CPr := LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Prelude.

Lemma check_fstat_evs_nil : forall i fd sb eff mo mo' evs,
  CSt.check_fstat i fd sb eff mo = CPr.CheckOk mo' evs -> evs = [].
Proof.
  intros i fd sb eff mo mo' evs H. unfold CSt.check_fstat in H.
  destruct (fd_lookup (m_fds mo) fd) as [e|];
    [|apply CPr.check_ret_only_ok_iff in H as (_ & _ & ->); reflexivity].
  destruct e; try discriminate H;
  unfold CSt.check_fstat_devnull, CSt.check_fstat_urandom, CSt.check_fstat_devfd, CSt.check_fstat_chrdev,
    CSt.check_fstat_pinned, CSt.check_fstat_file, CSt.check_fstat_dir in H;
  repeat match type of H with
    | context [if ?b then _ else _] => destruct b
    | context [match read_bytes_map ?w ?a ?n with _ => _ end] => destruct (read_bytes_map w a n)
    | context [match statpin_lookup ?pins ?id with _ => _ end] => destruct (statpin_lookup pins id)
  end;
  first [ discriminate H
        | apply CPr.check_ret_only_ok_iff in H as (_ & _ & ->); reflexivity
        | apply CSt.check_fstat_deliver_gen_ok in H as (bs & _ & -> & _); reflexivity ].
Qed.

(** a node step emits writes only *)
Lemma nstep_ok_writes : forall n mo rsp mo' evs, RtPairA.nstep_ok n mo rsp mo' evs ->
  forall e, In e evs -> exists fd b, e = WriteEv fd b.
Proof.
  intros n mo rsp mo' evs (H & _) e Hin.
  (*         (7706): one tactic per arm, picked by the arm's form; the old first [...] list ran for minutes on
     the 7706 node relation (NOpen's name-length test, the NFstat / NGetcwd / NOpenR arms) *)
  destruct n; cbn [nstep_rt] in H; try (unfold nstep in H);
    lazymatch type of H with
    | False => destruct H
    | wcreate_res _ _ _ _ => rewrite (wcreate_res_nil _ _ _ _ _ _ H) in Hin; destruct Hin
    | unlink_res _ _ _ _ => rewrite (unlink_res_nil _ _ _ _ _ _ H) in Hin; destruct Hin
    | evs = [] /\ _ => destruct H as (-> & _); destruct Hin
    | (if ?b then _ else _) => destruct b; destruct H as (-> & _); destruct Hin
    | ex _ => destruct H as (? & _ & Hc); rewrite (check_fstat_evs_nil _ _ _ _ _ _ _ Hc) in Hin; destruct Hin
    | mo' = mo /\ _ =>
        destruct H as (_ & [(_ & _ & ->) | (k & _ & _ & ->)]); [destruct Hin|];
        apply in_map_iff in Hin; destruct Hin as (b & <- & _); eexists _, _; reflexivity
    end.
Qed.

Theorem tsem_good : forall {R : Type} (t : itree node R) (mo : Model) (K : R -> Model -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.TSet),
  (forall r mo', no_kill (K r mo') /\ codes_in AnyExit.codes (K r mo')) ->
  no_kill (tsem RtPairA.nstep_ok nexit t mo K) /\ codes_in AnyExit.codes (tsem RtPairA.nstep_ok nexit t mo K).
Proof.
  intros R t. induction t as [r | n k IH | k IH]; intros mo K HK.
  - exact (HK r mo).
  - split.
    + intros tr Htr sig fs Hin. cbn [tsem] in Htr.
      destruct Htr as [(code & mo' & Hx & Hp) | (rsp & mo' & evs & Hs & _ & Hem)].
      * destruct (is_prefix_in _ _ _ Hp Hin) as [E | []]. discriminate E.
      * destruct Hem as [Hp | (tr' & -> & Ht')].
        -- destruct (nstep_ok_writes _ _ _ _ _ Hs _ (is_prefix_in _ _ _ Hp Hin)) as (fd & b & E). discriminate E.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (nstep_ok_writes _ _ _ _ _ Hs _ Hin) as (fd & b & E). discriminate E.
           ++ exact (proj1 (IH rsp mo' K HK) tr' Ht' sig fs Hin).
    + intros tr Htr code fs Hin. cbn [tsem] in Htr.
      destruct Htr as [(code' & mo' & Hx & Hp) | (rsp & mo' & evs & Hs & _ & Hem)].
      * destruct (is_prefix_in _ _ _ Hp Hin) as [E | []].
        assert (Ec : code' = code) by congruence. subst code.
        destruct n; cbn [nexit] in Hx; try contradiction.
        destruct Hx as (-> & _). apply any_exit_covers.
      * destruct Hem as [Hp | (tr' & -> & Ht')].
        -- destruct (nstep_ok_writes _ _ _ _ _ Hs _ (is_prefix_in _ _ _ Hp Hin)) as (fd & b & E). discriminate E.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (nstep_ok_writes _ _ _ _ _ Hs _ Hin) as (fd & b & E). discriminate E.
           ++ exact (proj2 (IH rsp mo' K HK) tr' Ht' code fs Hin).
  - split.
    + intros tr (bs & Ht) sig fs Hin. exact (proj1 (IH bs mo K HK) tr Ht sig fs Hin).
    + intros tr (bs & Ht) code fs Hin. exact (proj2 (IH bs mo K HK) tr Ht code fs Hin).
Qed.

(** the whole program's continuation (kexc .. t_nil) *)
Corollary tsem_good_knil : forall {A St : Type} (t : itree node (Exc.exc (A * St))) (mo : Model),
  no_kill (tsem RtPairA.nstep_ok nexit t mo (kexc (fun (_ : A) (_ : St) (_ : Model) => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_nil)))
  /\ codes_in AnyExit.codes (tsem RtPairA.nstep_ok nexit t mo (kexc (fun (_ : A) (_ : St) (_ : Model) => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_nil))).
Proof.
  intros A St t mo. apply tsem_good. intros r mo'.
  assert (E : forall tr, kexc (fun (_ : A) (_ : St) (_ : Model) => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_nil) r mo' tr -> tr = []).
  { intros tr H. destruct r; exact H. }
  split.
  - intros tr H sig fs Hin. rewrite (E tr H) in Hin. destruct Hin.
  - intros tr H code fs Hin. rewrite (E tr H) in Hin. destruct Hin.
Qed.

(** r2 (unit-d        fit check: the ASan halts row's S is [0; 2], not AnyExit): the same over a node predicate P
    that the tree is safe for (Lib/ITree's tsafe at nstep_rt, the first conjunct of nstep_ok), S any list holding
    every masked status P allows at an exit node.  unit-d supplies P := RtExit02I.P02 for the plain program. *)
Theorem tsem_good_P : forall (P : node -> Prop) (S : list word),
  (forall c, P (NExit c) -> In (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) S) ->
  forall {R : Type} (t : itree node R) (mo : Model) (K : R -> Model -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.TSet),
  tsafe nstep_rt (fun n _ => P n) t mo ->
  (forall r mo', no_kill (K r mo') /\ codes_in S (K r mo')) ->
  no_kill (tsem RtPairA.nstep_ok nexit t mo K) /\ codes_in S (tsem RtPairA.nstep_ok nexit t mo K).
Proof.
  intros P S HS R t. induction t as [r | n k IH | k IH]; intros mo K HT HK.
  - exact (HK r mo).
  - cbn [tsafe] in HT. destruct HT as (HPn & HTk). split.
    + intros tr Htr sig fs Hin. cbn [tsem] in Htr.
      destruct Htr as [(code & mo' & Hx & Hp) | (rsp & mo' & evs & Hs & _ & Hem)].
      * destruct (is_prefix_in _ _ _ Hp Hin) as [E | []]. discriminate E.
      * destruct Hem as [Hp | (tr' & -> & Ht')].
        -- destruct (nstep_ok_writes _ _ _ _ _ Hs _ (is_prefix_in _ _ _ Hp Hin)) as (fd & b & E). discriminate E.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (nstep_ok_writes _ _ _ _ _ Hs _ Hin) as (fd & b & E). discriminate E.
           ++ exact (proj1 (IH rsp mo' K (HTk rsp mo' evs (proj1 Hs)) HK) tr' Ht' sig fs Hin).
    + intros tr Htr code fs Hin. cbn [tsem] in Htr.
      destruct Htr as [(code' & mo' & Hx & Hp) | (rsp & mo' & evs & Hs & _ & Hem)].
      * destruct (is_prefix_in _ _ _ Hp Hin) as [E | []].
        assert (Ec : code' = code) by congruence. subst code.
        destruct n; cbn [nexit] in Hx; try contradiction.
        destruct Hx as (-> & _). exact (HS _ HPn).
      * destruct Hem as [Hp | (tr' & -> & Ht')].
        -- destruct (nstep_ok_writes _ _ _ _ _ Hs _ (is_prefix_in _ _ _ Hp Hin)) as (fd & b & E). discriminate E.
        -- apply in_app_or in Hin. destruct Hin as [Hin | Hin].
           ++ destruct (nstep_ok_writes _ _ _ _ _ Hs _ Hin) as (fd & b & E). discriminate E.
           ++ exact (proj2 (IH rsp mo' K (HTk rsp mo' evs (proj1 Hs)) HK) tr' Ht' code fs Hin).
  - cbn [tsafe] in HT. split.
    + intros tr (bs & Ht) sig fs Hin. exact (proj1 (IH bs mo K (HT bs) HK) tr Ht sig fs Hin).
    + intros tr (bs & Ht) code fs Hin. exact (proj2 (IH bs mo K (HT bs) HK) tr Ht code fs Hin).
Qed.

(** the whole program's continuation, over P *)
Corollary tsem_good_P_knil : forall (P : node -> Prop) (S : list word),
  (forall c, P (NExit c) -> In (bv_and (Z_to_bv 64 c) (Z_to_bv 64 255)) S) ->
  forall {A St : Type} (t : itree node (Exc.exc (A * St))) (mo : Model),
  tsafe nstep_rt (fun n _ => P n) t mo ->
  no_kill (tsem RtPairA.nstep_ok nexit t mo (kexc (fun (_ : A) (_ : St) (_ : Model) => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_nil)))
  /\ codes_in S (tsem RtPairA.nstep_ok nexit t mo (kexc (fun (_ : A) (_ : St) (_ : Model) => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_nil))).
Proof.
  intros P S HS A St t mo HT. apply (tsem_good_P P S HS t mo _ HT). intros r mo'.
  assert (E : forall tr, kexc (fun (_ : A) (_ : St) (_ : Model) => OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.AS.ShapeAlg.t_nil) r mo' tr -> tr = []).
  { intros tr H. destruct r; exact H. }
  split.
  - intros tr H sig fs Hin. rewrite (E tr H) in Hin. destruct Hin.
  - intros tr H code fs Hin. rewrite (E tr H) in Hin. destruct Hin.
Qed.
