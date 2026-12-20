(* SPDX-License-Identifier: MIT *)
(** * OkrModel: every exit that the program model reaches exits with status 0 or 2.

    The program model of this library ([ProgC.progD]) ends only through [Driver.exit_model] with the status that
    [DriverC.main_model] returns.  That status is 2 (bad arguments, a failed read, a short header or config, a
    failed payload copy) or the result of the run: the harness model returns 0 on every path
    ([HarnessC.fuzz_one_m]), so the run's flag stays 0 and the run returns 0; the allocation-count path returns the
    model's count, 0.  No other part of the model reaches an exit node.

    [okG P m]: [m] reaches no exit, and every value it returns satisfies [P]; [okX S m]: every exit [m] reaches exits
    inside [S].  [okCG] / [okCX]: the same for the choice monad, at every resolution. *)
From Stdlib Require Import ZArith List Lia Bool.
From stdpp.bitvector Require Import bitvector.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Core Require Shapes.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Lib Require Import PropExec MState Mem Exec ITree Nodes Decode Image InitMem CTree.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import Prelim Monad CMonad.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import STree.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec Require Import Malloc Stdio PState HarnessC Adapter AdapterC Driver DriverC Prog ProgC MPaths.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.zlib_example_flush_fuzzer_halts_plain.Spec Require PTotal.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan Require Import ExFlushIface.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Local Notation OKR := OSSVerify.Core.Shapes.Exits.ok_or_refused.
Local Notation MM := OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.example_flush_fuzzer_ubsan.Spec.Monad.M (only parsing).

(** ** The monad *)

Definition okG {A} (P : A -> Prop) (m : MM PState A) : Prop :=
  forall s mo,
    (forall tr, ~ texit nstep nexit (m s) mo tr) /\
    (forall tr a s' mo', tpath nstep (m s) mo tr (Ok (a, s')) mo' -> P a).

Lemma okG_ret {A} (P : A -> Prop) (a : A) : P a -> okG P (mret a).
Proof.
  intros Ha s mo. split.
  - intros tr H. exact (texit_mret a s mo tr H).
  - intros tr a' s' mo' Hp. apply (tpath_mret (st:=nstep)) in Hp. destruct Hp as (E & _ & _).
    injection E as Ea Es. subst. exact Ha.
Qed.

Lemma okG_bind {A B} (Q : A -> Prop) (P : B -> Prop) (m : MM PState A) (k : A -> MM PState B) :
  okG Q m -> (forall a, Q a -> okG P (k a)) -> okG P (mbind m k).
Proof.
  intros Hm Hk s mo. split.
  - intros tr H. apply (texit_mbind (st:=nstep)) in H. destruct H as [H | (tr1 & a & s1 & mo1 & tr2 & H1 & H2 & _)].
    + exact (proj1 (Hm s mo) tr H).
    + pose proof (proj2 (Hm s mo) tr1 a s1 mo1 H1) as Ha.
      exact (proj1 (Hk a Ha s1 mo1) tr2 H2).
  - intros tr b s' mo' Hp. apply (tpath_mbind_ok (st:=nstep)) in Hp.
    destruct Hp as (tr1 & a & s1 & mo1 & tr2 & H1 & H2 & _).
    pose proof (proj2 (Hm s mo) tr1 a s1 mo1 H1) as Ha.
    exact (proj2 (Hk a Ha s1 mo1) tr2 b s' mo' H2).
Qed.

Lemma okG_sys {A} (P : A -> Prop) (n : node) (dec : resp -> option A) :
  match n with NExit _ => False | _ => True end -> (forall a, P a) -> okG P (msys n dec).
Proof.
  intros Hn HP s mo. split.
  - intros tr. exact (texit_msys_nonexit n dec s mo tr Hn).
  - intros. apply HP.
Qed.

Lemma okG_unr {A} (P : A -> Prop) : okG P (@munr PState A).
Proof.
  intros s mo. split.
  - intros tr H. exact H.
  - intros tr a s' mo' Hp. apply (tpath_munr (st:=nstep)) in Hp. destruct Hp as (E & _ & _). discriminate E.
Qed.

Lemma okG_get : okG (fun _ => True) (@mget PState).
Proof. intros s mo. split; [intros tr H; exact H | intros; exact I]. Qed.

Lemma okG_upd (f : PState -> PState) : okG (fun _ => True) (mupd f).
Proof. intros s mo. split; [intros tr H; exact (texit_mupd f s mo tr H) | intros; exact I]. Qed.

Lemma okG_loop {X R} (fuel : nat) (body : X -> MM PState (X + R)) (x : X) :
  (forall y, okG (fun _ => True) (body y)) -> okG (fun _ => True) (mloop fuel body x).
Proof.
  revert x. induction fuel as [|f IH]; intros x Hb; cbn [mloop].
  - apply okG_unr.
  - apply (okG_bind (fun _ => True)); [apply Hb |].
    intros [x' | r] _; cbv beta iota.
    + apply IH. exact Hb.
    + apply okG_ret. exact I.
Qed.

Create HintDb okrdb.

Ltac okg_step :=
  first
  [ progress (cbv beta iota zeta)
  | lazymatch goal with
    | |- okG _ (mbind (mloop _ _ _) _) => apply (okG_bind (fun _ => True)); [ apply okG_loop; intros ? | intros ? _ ]
    | |- okG _ (mloop _ _ _) => apply okG_loop; intros ?
    end
  | solve [ eauto 2 with okrdb ]
  | (apply okG_ret; first [ exact I | reflexivity ])
  | apply okG_unr
  | apply okG_get
  | apply okG_upd
  | (apply okG_sys; [ exact I | intros; exact I ])
  | solve [ intros ?s ?mo; split; [ intros ?tr; apply PTotal.membed_noexit | intros; exact I ] ]
  | (apply (okG_bind (fun _ => True)); [ | intros ? _ ])
  | (apply okG_loop; intros ?)
  | match goal with
    | |- okG _ (match ?x with _ => _ end) => destruct x
    end ].

Ltac okg := repeat okg_step.

(** ** The allocator and the standard-output model *)

Lemma okG_raw_malloc : forall n, okG (fun _ => True) (raw_malloc n).
Proof. intros n. unfold raw_malloc. okg. Qed.
#[local] Hint Resolve okG_raw_malloc : okrdb.

Lemma okG_raw_free : forall p, okG (fun _ => True) (raw_free p).
Proof. intros p. unfold raw_free. okg. Qed.
#[local] Hint Resolve okG_raw_free : okrdb.

Lemma okG_swl : forall fuel fd iov, okG (fun _ => True) (@stdio_write_loop PState fuel fd iov).
Proof. induction fuel as [|f IH]; intros fd iov; cbn [stdio_write_loop]; okg; auto. Qed.
#[local] Hint Resolve okG_swl : okrdb.

Lemma okG_stdio_write : forall fd buf s, okG (fun _ => True) (@stdio_write PState fd buf s).
Proof. intros. unfold stdio_write. okg. Qed.
#[local] Hint Resolve okG_stdio_write : okrdb.

Lemma okG_stderr_pieces : forall ps buf, okG (fun _ => True) (@stderr_pieces PState buf ps).
Proof. induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; okg; auto. Qed.
#[local] Hint Resolve okG_stderr_pieces : okrdb.

Lemma okG_stderr_fprintf : forall ps, okG (fun _ => True) (@stderr_fprintf PState ps).
Proof. intros. unfold stderr_fprintf. okg. Qed.
#[local] Hint Resolve okG_stderr_fprintf : okrdb.

Lemma okG_stderr_fwrite : forall s, okG (fun _ => True) (@stderr_fwrite PState s).
Proof. intros. unfold stderr_fwrite. okg. Qed.
#[local] Hint Resolve okG_stderr_fwrite : okrdb.

Section SO.
Variable get_so : PState -> stdout_st.
Variable set_so : stdout_st -> PState -> PState.

Lemma okG_rd_so : okG (fun _ => True) (rd_so get_so).
Proof. unfold rd_so. okg. Qed.
#[local] Hint Resolve okG_rd_so : okrdb.

Lemma okG_upd_so : forall f, okG (fun _ => True) (upd_so get_so set_so f).
Proof. intros. unfold upd_so. okg. Qed.
#[local] Hint Resolve okG_upd_so : okrdb.

Lemma okG_stdout_stdio_write : forall s, okG (fun _ => True) (stdout_stdio_write get_so set_so s).
Proof. intros. unfold stdout_stdio_write. okg. Qed.
#[local] Hint Resolve okG_stdout_stdio_write : okrdb.

Lemma okG_stdout_writefn : forall s, okG (fun _ => True) (stdout_writefn get_so set_so s).
Proof. intros. unfold stdout_writefn. okg. Qed.
#[local] Hint Resolve okG_stdout_writefn : okrdb.

Lemma okG_stdout_towrite : okG (fun _ => True) (stdout_towrite get_so set_so).
Proof. unfold stdout_towrite. okg. Qed.
#[local] Hint Resolve okG_stdout_towrite : okrdb.

Lemma okG_stdout_fwritex : forall s, okG (fun _ => True) (stdout_fwritex get_so set_so s).
Proof. intros. unfold stdout_fwritex. okg. Qed.
#[local] Hint Resolve okG_stdout_fwritex : okrdb.

Lemma okG_out_pieces : forall ps, okG (fun _ => True) (out_pieces get_so set_so ps).
Proof. induction ps as [|p ps IH]; cbn [out_pieces]; okg; auto. Qed.
#[local] Hint Resolve okG_out_pieces : okrdb.

Lemma okG_stdout_vprintf : forall ps, okG (fun _ => True) (stdout_vprintf get_so set_so ps).
Proof. intros. unfold stdout_vprintf. okg. Qed.

Lemma okG_stdout_exit_flush : okG (fun _ => True) (stdout_exit_flush get_so set_so).
Proof. unfold stdout_exit_flush. okg. Qed.
End SO.
#[local] Hint Resolve okG_rd_so okG_upd_so okG_stdout_stdio_write okG_stdout_writefn okG_stdout_towrite
  okG_stdout_fwritex okG_out_pieces okG_stdout_vprintf okG_stdout_exit_flush : okrdb.

Lemma okG_io_diag : forall d, okG (fun _ => True) (io_diag io d).
Proof. intros d. change (io_diag io d) with (s_diag (St:=PState) d). unfold s_diag. destruct d; okg. Qed.
#[local] Hint Resolve okG_io_diag : okrdb.

Lemma okG_io_emit : forall v, okG (fun _ => True) (io_emit io v).
Proof. intros v. exact (okG_stdout_vprintf ps_so set_so_ps (pieces_pct_d v)). Qed.
#[local] Hint Resolve okG_io_emit : okrdb.

Lemma okG_io_exit : okG (fun _ => True) (io_exit io).
Proof. exact (okG_stdout_exit_flush ps_so set_so_ps). Qed.
#[local] Hint Resolve okG_io_exit : okrdb.

Lemma okG_alloc_init : forall b, okG (fun _ => True) (alloc_init b).
Proof. intros b. unfold alloc_init, Adapter.target_alloc_init. apply okG_ret. exact I. Qed.
#[local] Hint Resolve okG_alloc_init : okrdb.

Lemma okG_read_all : forall rs path, okG (fun _ => True) (read_all io raw_malloc raw_free rs path).
Proof. intros. unfold read_all, read_loop_body. okg. Qed.
#[local] Hint Resolve okG_read_all : okrdb.

Lemma okG_startup : okG (fun _ => True) startup.
Proof. unfold startup. okg. Qed.

(** ** The harness model returns 0 *)

Lemma okG_fuzz_one : forall FM d, okG (fun r => r = 0) (fuzz_oneM FM d).
Proof.
  intros FM d. unfold fuzz_oneM, HarnessC.fuzz_one_m, HarnessC.creq, HarnessC.zreq, HarnessC.test_flush_m,
    HarnessC.test_sync_m, HarnessC.inflate_end, HarnessC.finish_sync, HarnessC.diag_zerr.
  okg.
Qed.

(** ** The choice monad *)

Definition okCG {A} (P : A -> Prop) (m : MC PState A) : Prop :=
  forall D h, okG (fun ah => P (fst ah)) (RESX D h m).

Lemma okCG_lift {A} (P : A -> Prop) (m : MM PState A) : okG P m -> okCG P (clift m).
Proof.
  intros Hm D h. rewrite RESX_lift. intros s mo. unfold mtag. cbv beta. split.
  - intros tr H. apply (texit_hmap nstep nexit) in H. exact (proj1 (Hm s mo) tr H).
  - intros tr [a hh] s' mo' Hp. apply tpath_hmap in Hp. destruct Hp as (r & h' & Er & Hp).
    destruct r as [| [a0 s0]]; cbn in Er; [discriminate Er |].
    injection Er. intros; subst. exact (proj2 (Hm s mo) tr _ _ mo' Hp).
Qed.

Lemma okCG_ret {A} (P : A -> Prop) (a : A) : P a -> okCG P (cmret a).
Proof. intros Ha D h. rewrite RESX_ret. apply okG_ret. exact Ha. Qed.

Lemma okCG_bind {A B} (Q : A -> Prop) (P : B -> Prop) (m : MC PState A) (f : A -> MC PState B) :
  okCG Q m -> (forall a, Q a -> okCG P (f a)) -> okCG P (cmbind m f).
Proof.
  intros Hm Hf D h. rewrite RESX_bind.
  apply (okG_bind (fun ah => Q (fst ah))); [apply Hm |].
  intros ah Ha. exact (Hf (fst ah) Ha D (snd ah)).
Qed.

Lemma okCG_run_calls : forall FM n payload b,
  okCG (fun r => r = b) (AdapterC.run_calls (fuzz_oneC FM) (io_emit io) n payload b).
Proof.
  intros FM n payload. induction n as [|n IH]; intros b; cbn [AdapterC.run_calls].
  - apply okCG_ret. reflexivity.
  - apply (okCG_bind (fun r => r = 0)).
    + rewrite (fuzz_oneC_eq FM payload). apply okCG_lift. apply okG_fuzz_one.
    + intros rc Hrc. cbv beta in Hrc. subst rc. apply (okCG_bind (fun _ => True)).
      * apply okCG_lift. apply okG_io_emit.
      * intros _ _. exact (IH (AdapterC.bad_upd b 0)).
Qed.

Lemma okCG_run : forall FM cfg payload, okCG (fun c => c = 0 \/ c = 2) (runC FM cfg payload).
Proof.
  intros FM cfg payload. unfold runC, AdapterC.target_run. cbv zeta.
  apply (okCG_bind (fun _ => True)).
  - apply okCG_lift. unfold AdapterC.payload_copy. okg.
  - intros a _. destruct a as [owned |].
    + apply (okCG_bind (fun b => b = 0)).
      * apply okCG_run_calls.
      * intros b Hb. cbv beta in Hb. subst b. apply (okCG_bind (fun _ => True)).
        -- apply okCG_lift. destruct owned; okg.
        -- intros _ _. apply okCG_ret. left. reflexivity.
    + apply okCG_ret. right. reflexivity.
Qed.

Ltac cdes := match goal with |- okCG _ (match ?x with _ => _ end) => destruct x end; cbv beta iota.

Lemma okCG_main : forall FM rs argv,
  okCG (fun c => c = 0 \/ c = 2) (DriverC.main_model io raw_malloc raw_free rs alloc_init (runC FM) alloc_count argv).
Proof.
  intros FM rs argv. unfold DriverC.main_model. cbv zeta. cdes.
  - apply okCG_lift. apply (okG_bind (fun _ => True)); [okg |]. intros _ _. apply okG_ret. right. reflexivity.
  - apply (okCG_bind (fun _ => True)); [apply okCG_lift; okg |].
    intros ra _. cbv beta. destruct ra as [| buf content]; cbv beta iota.
    + apply okCG_ret. right. reflexivity.
    + cdes.
      * apply okCG_lift. okg; apply okG_ret; right; reflexivity.
      * cdes.
        -- apply okCG_lift. okg; apply okG_ret; right; reflexivity.
        -- apply (okCG_bind (fun _ => True)); [apply okCG_lift; okg |]. intros _ _.
           apply (okCG_bind (fun c => c = 0 \/ c = 2)); [apply okCG_run |]. intros status Hst.
           apply (okCG_bind (fun c => c = 0 \/ c = 2)).
           ++ apply okCG_lift. match goal with |- okG _ (if ?b then _ else _) => destruct b end.
              ** apply (okG_bind (fun n => n = 0)).
                 --- unfold alloc_count, Adapter.target_alloc_count. apply okG_ret. reflexivity.
                 --- intros n Hn. cbv beta in Hn. subst n. apply okG_ret. left. reflexivity.
              ** apply okG_ret. exact Hst.
           ++ intros st' Hst'. apply (okCG_bind (fun _ => True)); [apply okCG_lift; okg |].
              intros _ _. apply okCG_ret. exact Hst'.
Qed.

(** ** Exits *)

Lemma texit_nonnil : forall {R : Type} (t : itree node R) mo tr, texit nstep nexit t mo tr -> tr <> [].
Proof.
  intros R t. induction t as [r | n k IH]; intros mo tr H; cbn in H.
  - destruct H.
  - destruct H as [(code & mo' & _ & ->) | (rsp & mo' & evs & tr' & _ & H & ->)].
    + discriminate.
    + intros E. apply app_eq_nil in E. destruct E as [_ E]. exact (IH rsp mo' tr' H E).
Qed.

Lemma last_split : forall (tr1 tr2 tr0 : list event) (e : event),
  tr2 <> [] -> tr1 ++ tr2 = tr0 ++ [e] -> exists tr0', tr2 = tr0' ++ [e].
Proof.
  intros tr1 tr2 tr0 e Hne E. destruct (exists_last Hne) as (l & x & ->).
  exists l. rewrite app_assoc in E. apply app_inj_tail in E. destruct E as [_ ->]. reflexivity.
Qed.

Definition okX (S : list word) {A} (m : MM PState A) : Prop :=
  forall s mo tr0 code fs, texit nstep nexit (m s) mo (tr0 ++ [ExitEv code fs]) -> In code S.

Lemma okX_bind {A B} (S : list word) (Q : A -> Prop) (m : MM PState A) (k : A -> MM PState B) :
  okG Q m -> (forall a, Q a -> okX S (k a)) -> okX S (mbind m k).
Proof.
  intros Hm Hk s mo tr0 code fs H. apply (texit_mbind (st:=nstep)) in H.
  destruct H as [H | (tr1 & a & s1 & mo1 & tr2 & H1 & H2 & E)].
  - exfalso. exact (proj1 (Hm s mo) _ H).
  - pose proof (proj2 (Hm s mo) tr1 a s1 mo1 H1) as Ha.
    destruct (last_split tr1 tr2 tr0 (ExitEv code fs) (texit_nonnil _ _ _ H2) (eq_sym E)) as (tr0' & ->).
    exact (Hk a Ha s1 mo1 tr0' code fs H2).
Qed.

Lemma okX_bind_end {A B} (S : list word) (m : MM PState A) (k : A -> MM PState B) :
  okX S m -> (forall a, okG (fun _ => True) (k a)) -> okX S (mbind m k).
Proof.
  intros Hm Hk s mo tr0 code fs H. apply (texit_mbind (st:=nstep)) in H.
  destruct H as [H | (tr1 & a & s1 & mo1 & tr2 & H1 & H2 & E)].
  - exact (Hm s mo tr0 code fs H).
  - exfalso. exact (proj1 (Hk a s1 mo1) tr2 H2).
Qed.

Definition okCX (S : list word) {A} (m : MC PState A) : Prop := forall D h, okX S (RESX D h m).

Lemma okCX_bind {A B} (S : list word) (Q : A -> Prop) (m : MC PState A) (f : A -> MC PState B) :
  okCG Q m -> (forall a, Q a -> okCX S (f a)) -> okCX S (cmbind m f).
Proof.
  intros Hm Hf D h. rewrite RESX_bind. apply (okX_bind S (fun ah => Q (fst ah))); [apply Hm |].
  intros ah Ha. exact (Hf (fst ah) Ha D (snd ah)).
Qed.

Lemma okCX_lift {A} (S : list word) (m : MM PState A) : okX S m -> okCX S (clift m).
Proof.
  intros Hm D h. rewrite RESX_lift. intros s mo tr0 code fs H. unfold mtag in H. cbv beta in H.
  apply (texit_hmap nstep nexit) in H. exact (Hm s mo tr0 code fs H).
Qed.

Lemma okX_exit_model : forall code, code = 0 \/ code = 2 -> okX OKR (Driver.exit_model io code).
Proof.
  intros code Hc. unfold Driver.exit_model.
  apply (okX_bind OKR (fun _ => True)); [apply okG_io_exit |]. intros _ _.
  intros s mo tr0 c fs H. unfold msys, enode in H. cbn in H.
  destruct H as [(c' & mo' & Hx & E) | (rsp & mo' & evs & tr' & _ & Ht & _)].
  - destruct Hx as [Ec _]. subst c'.
    assert (E2 : tr0 ++ [ExitEv c fs]
                 = [] ++ [ExitEv (bv_and (Z_to_bv 64 code) (Z_to_bv 64 255)) (m_fs mo')]) by exact E.
    apply app_inj_tail in E2. destruct E2 as [_ E3]. injection E3 as Ec _. rewrite Ec.
    unfold OSSVerify.Core.Shapes.Exits.ok_or_refused.
    destruct Hc as [-> | ->]; cbn [In].
    + left. first [ reflexivity | apply bv_eq; vm_compute; reflexivity ].
    + right. left. first [ reflexivity | apply bv_eq; vm_compute; reflexivity ].
  - exfalso. revert Ht. destruct (dec_exit rsp); intros Ht; exact Ht.
Qed.

Lemma okCX_prog : forall FM rs argv, okCX OKR (prog_withC FM rs argv).
Proof.
  intros FM rs argv. unfold prog_withC.
  apply (okCX_bind OKR (fun _ => True)); [apply okCG_lift; apply okG_startup |]. intros _ _.
  apply (okCX_bind OKR (fun c => c = 0 \/ c = 2)); [apply okCG_main |]. intros code Hc.
  unfold DriverC.exit_model. apply okCX_lift. apply okX_exit_model. exact Hc.
Qed.

(** Every exit the program tree reaches, at every resolution [D], exits with status 0 or 2. *)
Theorem progD_exits_okr : forall FM D segs rs inp en mo tr0 code fs,
  texit nstep nexit (progD FM D segs rs inp en) mo (tr0 ++ [ExitEv code fs]) -> In code OKR.
Proof.
  intros FM D segs rs inp en mo tr0 code fs H.
  unfold progD, progD_itree, prog_withD in H.
  apply texit_ebind in H. destruct H as [H | (tr1 & p & mo1 & tr2 & _ & H2 & _)].
  - rewrite RES_RESX in H.
    exact (okX_bind_end OKR (RESX D [] (prog_withC FM rs (argv_Z (in_argv inp)))) (fun ah => mret (fst ah))
             (okCX_prog FM rs (argv_Z (in_argv inp)) D []) (fun a => okG_ret (fun _ => True) (fst a) I)
             _ mo tr0 code fs H).
  - destruct p as [e s]. destruct e.
Qed.
