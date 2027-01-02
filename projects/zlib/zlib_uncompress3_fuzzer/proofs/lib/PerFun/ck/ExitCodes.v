(* SPDX-License-Identifier: MIT *)
(** * ck/ExitCodes: the program's model exits with code 0 or 2

    [ex E P t]: every exit node of the tree [t] has a code in [E], and every value it returns meets [P].  The walk over
    the tree takes every answer of the kernel, also those the kernel never gives, so no fact here speaks of an
    environment.  [mex] is [ex] for a state-monad program from any state, and [cex], [cmex] are the same for a choice
    tree (both branches).  [mex] and [cmex] read a result by [okx], which accepts the result [Unr] for every [P]; the
    halting theorems from [ck/PlainModel]'s [must_exit_of_ctree] are sound all the same, because its premise [SAFE] says
    that no run of the model returns a result, [Unr] or another.
    - [main_code] and [target_code] hold for any style of output and any allocator whose programs have no exit node;
    - [prog_code] is the program's own model, [prog_exits] says it with [CTreeGame.call], as [ck/PlainModel] reads it.
      *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  CTree CTreeGame.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  RSimAnd8More STree MallocAnd3More ClientAndClientDecide Harness CRSimAnd7More AsanProgDepsAnd2More Prog.
Import Prelim StdioAnd5More.Monad RSimAnd8More.CMonad STree MallocAnd3More.Malloc StdioAnd5More.Stdio
  ClientAndClientDecide.Client
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Harness
    CRSimAnd7More.HarnessC
  AsanProgDepsAnd2More.Adapter CRSimAnd7More.AdapterC StdioAnd5More.Driver CRSimAnd7More.DriverC
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog CRSimAnd7More.ProgC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require Import CTreeRun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Notation M := StdioAnd5More.Monad.M.
Local Notation mret := StdioAnd5More.Monad.mret.
Local Notation mbind := StdioAnd5More.Monad.mbind.

(** ** The predicate *)

Definition okx {A St} (P : A -> Prop) (r : exc (A * St)) : Prop := match r with Unr => True | Ok p => P (fst p) end.

Section Codes.
Variable E : Z -> Prop.

Definition node_code (n : node) : Prop := match n with NExit c => E c | _ => True end.

Fixpoint ex {R} (P : R -> Prop) (t : itree node R) : Prop :=
  match t with Ret r => P r | Vis n k => node_code n /\ forall rsp, ex P (k rsp) end.

Fixpoint cex {R} (P : R -> Prop) (c : ctree node R) : Prop :=
  match c with
  | CRet r => P r
  | CVis n k => node_code n /\ forall rsp, cex P (k rsp)
  | CChoice a b => cex P a /\ cex P b
  end.

Lemma ex_ebind : forall {A B St} (P : A -> Prop) (Q : exc B -> Prop) (t : itree node (exc (A * St))) f,
  ex (okx P) t -> Q Unr -> (forall p, P (fst p) -> ex Q (f p)) -> ex Q (ebind t f).
Proof using . ltac2:(PinC.pin_clear []).
  intros A B St P Q t f. induction t as [[| p] | n k IH]; intros H HU HF; cbn in *.
  - exact HU.
  - exact (HF p H).
  - destruct H as [Hn Hk]. split; [exact Hn | intros rsp; exact (IH rsp (Hk rsp) HU HF)].
Qed.

Lemma cex_cebind : forall {A B St} (P : A -> Prop) (Q : exc B -> Prop) (c : ctree node (exc (A * St))) f,
  cex (okx P) c -> Q Unr -> (forall p, P (fst p) -> cex Q (f p)) -> cex Q (cebind c f).
Proof using . ltac2:(PinC.pin_clear []).
  intros A B St P Q c f. induction c as [[| p] | n k IH | a IHa b IHb]; intros H HU HF; cbn in *.
  - exact HU.
  - exact (HF p H).
  - destruct H as [Hn Hk]. split; [exact Hn | intros rsp; exact (IH rsp (Hk rsp) HU HF)].
  - destruct H as [Ha Hb]. split; [exact (IHa Ha HU HF) | exact (IHb Hb HU HF)].
Qed.

Lemma cex_cinj : forall {R} (P : R -> Prop) (t : itree node R), ex P t -> cex P (cinj t).
Proof using . ltac2:(PinC.pin_clear []).
  intros R P t. induction t as [r | n k IH]; intros H; cbn in *; [exact H |].
  destruct H as [Hn Hk]. split; [exact Hn | intros rsp; exact (IH rsp (Hk rsp))].
Qed.

Lemma cex_call : forall {R} step (P : R -> Prop) (c : ctree node R) mo,
  cex P c -> call step (fun n _ => node_code n) (fun r _ => P r) c mo.
Proof using . ltac2:(PinC.pin_clear []).
  intros R step P c. induction c as [r | n k IH | a IHa b IHb]; intros mo H; cbn in *.
  - exact H.
  - destruct H as [Hn Hk]. split; [exact Hn | intros rsp mo' evs _; exact (IH rsp mo' (Hk rsp))].
  - destruct H as [Ha Hb]. split; [exact (IHa mo Ha) | exact (IHb mo Hb)].
Qed.

(** ** The two monads *)

Definition mex {St A} (P : A -> Prop) (m : M St A) : Prop := forall s, ex (okx P) (m s).
Definition cmex {St A} (P : A -> Prop) (m : MC St A) : Prop := forall s, cex (okx P) (m s).
(** The program has no exit node outside [E]; nothing is said about its values. *)
Definition mexT {St A} (m : M St A) : Prop := mex (fun _ => True) m.

Section Rules.
Context {St : Type}.

Lemma mex_ret : forall {A} (P : A -> Prop) (a : A), P a -> mex (St := St) P (mret a).
Proof using . ltac2:(PinC.pin_clear []). intros A P a H s. exact H. Qed.
Lemma mex_unr : forall {A} (P : A -> Prop), mex (St := St) P (munr (A := A)).
Proof using . ltac2:(PinC.pin_clear []). intros A P s. exact I. Qed.
Lemma mex_get : mexT (St := St) mget.
Proof using . ltac2:(PinC.pin_clear []). intros s. exact I. Qed.
Lemma mex_upd : forall (f : St -> St), mexT (mupd f).
Proof using . ltac2:(PinC.pin_clear []). intros f s. exact I. Qed.
Lemma mex_sys : forall {A} n (dec : resp -> option A), node_code n -> mexT (St := St) (msys n dec).
Proof using . ltac2:(PinC.pin_clear []).
  intros A n dec H s. split; [exact H |]. intros rsp. destruct (dec rsp); exact I.
Qed.
Lemma mex_bind : forall {A B} (Q : A -> Prop) (P : B -> Prop) (m : M St A) (f : A -> M St B),
  mex Q m -> (forall a, Q a -> mex P (f a)) -> mex P (mbind m f).
Proof using . ltac2:(PinC.pin_clear []).
  intros A B Q P m f Hm Hf s. apply (ex_ebind Q); [exact (Hm s) | exact I |]. intros p Hp. exact (Hf _ Hp (snd p)).
Qed.
Lemma mex_seq : forall {A B} (P : B -> Prop) (m : M St A) (f : A -> M St B),
  mexT m -> (forall a, mex P (f a)) -> mex P (mbind m f).
Proof using . ltac2:(PinC.pin_clear []). intros A B P m f Hm Hf. exact (mex_bind _ P m f Hm (fun a _ => Hf a)). Qed.
Lemma mex_loop : forall {X R} fuel (body : X -> M St (X + R)) x, (forall y, mexT (body y)) -> mexT (mloop fuel body x).
Proof using . ltac2:(PinC.pin_clear []).
  intros X R fuel body x H. revert x. induction fuel as [| n IH]; intros x; cbn [mloop]; [apply mex_unr |].
  apply mex_seq; [apply H |]. intros [y | r]; [apply IH | apply mex_ret; exact I].
Qed.

Lemma cmex_ret : forall {A} (P : A -> Prop) (a : A), P a -> cmex (St := St) P (cmret a).
Proof using . ltac2:(PinC.pin_clear []). intros A P a H s. exact H. Qed.
Lemma cmex_lift : forall {A} (P : A -> Prop) (m : M St A), mex P m -> cmex P (clift m).
Proof using . ltac2:(PinC.pin_clear []). intros A P m H s. exact (cex_cinj _ _ (H s)). Qed.
Lemma cmex_choice : forall {A} (P : A -> Prop) (a b : MC St A), cmex P a -> cmex P b -> cmex P (cchoice a b).
Proof using . ltac2:(PinC.pin_clear []). intros A P a b Ha Hb s. exact (conj (Ha s) (Hb s)). Qed.
Lemma cmex_bind : forall {A B} (Q : A -> Prop) (P : B -> Prop) (m : MC St A) (f : A -> MC St B),
  cmex Q m -> (forall a, Q a -> cmex P (f a)) -> cmex P (cmbind m f).
Proof using . ltac2:(PinC.pin_clear []).
  intros A B Q P m f Hm Hf s. apply (cex_cebind Q); [exact (Hm s) | exact I |]. intros p Hp. exact (Hf _ Hp (snd p)).
Qed.
End Rules.

(** From here on the rules are matched by the program's text, not by unfolding the predicates. *)
#[local] Opaque mex cmex.

(** One step along the text of a program; a goal it does not know stays. *)
Local Ltac mex1 :=
  lazymatch goal with
  | |- forall _, _ => intro
  | |- mexT ?m => unfold mexT
  | |- mex _ (mbind _ _) => apply mex_seq
  | |- mex _ (mret _) => apply mex_ret; try exact I
  | |- mex _ munr => apply mex_unr
  | |- mex _ mget => apply mex_get
  | |- mex _ (mupd _) => apply mex_upd
  | |- mex _ (msys _ _) => apply mex_sys; exact I
  | |- mex _ (match ?x with _ => _ end) => destruct x
  | |- mex _ (let _ := _ in _) => cbv zeta
  end.
Local Ltac mexs := repeat (mex1 || match goal with H : _ |- _ => apply H end).

(** ** Output *)

Lemma write_loop_code : forall {St} fuel fd iov, mexT (St := St) (stdio_write_loop fuel fd iov).
Proof using . ltac2:(PinC.pin_clear []).
  intros St fuel. induction fuel as [| n IH]; intros fd iov; cbn [stdio_write_loop]; mexs. Qed.
Lemma stdio_write_code : forall {St} fd buf s, mexT (St := St) (stdio_write fd buf s).
Proof using . ltac2:(PinC.pin_clear []).
  intros St fd buf s. unfold stdio_write. destruct (WRITE_MAX <? _); [apply mex_unr | apply write_loop_code].
Qed.

Section Out.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

Lemma rd_so_code : mexT (rd_so get_so).
Proof using . ltac2:(PinC.pin_clear []). unfold rd_so. mexs. Qed.
Lemma upd_so_code : forall f, mexT (upd_so get_so set_so f).
Proof using . ltac2:(PinC.pin_clear []). intros f. unfold upd_so. mexs. Qed.
Lemma stdio_out_code : forall s, mexT (stdout_stdio_write get_so set_so s).
Proof using . ltac2:(PinC.pin_clear []).
  intros s. unfold stdout_stdio_write.
  apply mex_seq; [apply rd_so_code | intros so]. apply mex_seq; [apply stdio_write_code | intros _; apply upd_so_code].
Qed.
Lemma writefn_code : forall s, mexT (stdout_writefn get_so set_so s).
Proof using . ltac2:(PinC.pin_clear []).
  intros s. unfold stdout_writefn. apply mex_seq; [apply rd_so_code | intros so].
  apply mex_seq; [| intros _; apply stdio_out_code]. destruct (so_first so); [| apply mex_ret; exact I].
  apply mex_seq; [apply upd_so_code | intros _].
  apply mex_seq; [apply mex_sys; exact I | intros [e | v]]; [apply upd_so_code | apply mex_unr].
Qed.
Lemma towrite_code : mexT (stdout_towrite get_so set_so).
Proof using . ltac2:(PinC.pin_clear []). apply upd_so_code. Qed.
Lemma fwritex_code : forall s, mexT (stdout_fwritex get_so set_so s).
Proof using . ltac2:(PinC.pin_clear []).
  intros s. unfold stdout_fwritex. apply mex_seq; [apply towrite_code | intros _].
  apply mex_seq; [apply rd_so_code | intros so]. destruct (_ <? _); [apply writefn_code |].
  destruct (so_lbf_nl so); [| apply upd_so_code]. cbv zeta. apply mex_seq; [| intros _; apply upd_so_code].
  destruct (0 <? _); [apply writefn_code | apply mex_ret; exact I].
Qed.
Lemma vprintf_code : forall ps, mexT (stdout_vprintf get_so set_so ps).
Proof using . ltac2:(PinC.pin_clear []).
  intros ps. unfold stdout_vprintf. apply mex_seq; [apply towrite_code | intros _].
  induction ps as [| p ps IH]; cbn [out_pieces]; [apply mex_ret; exact I |].
  apply mex_seq; [apply fwritex_code | intros _; exact IH].
Qed.
Lemma flush_code : mexT (stdout_exit_flush get_so set_so).
Proof using . ltac2:(PinC.pin_clear []).
  unfold stdout_exit_flush. apply mex_seq; [apply rd_so_code | intros so].
  destruct (0 <? _); [apply writefn_code | apply mex_ret; exact I].
Qed.
Lemma fprintf_code : forall ps, mexT (St := St) (stderr_fprintf ps).
Proof using . ltac2:(PinC.pin_clear []).
  intros ps. unfold stderr_fprintf. apply mex_seq; [| intros buf; apply stdio_write_code].
  generalize (@nil Z). induction ps as [| p ps IH]; intros buf; cbn [stderr_pieces]; [apply mex_ret; exact I |].
  destruct (_ <? _); [| apply IH]. apply mex_seq; [apply stdio_write_code | intros _; apply IH].
Qed.
Lemma fwrite_code : forall s, mexT (St := St) (stderr_fwrite s).
Proof using . ltac2:(PinC.pin_clear []).
  intros s. unfold stderr_fwrite. destruct (0 <? _); [apply stdio_write_code | apply mex_ret; exact I].
Qed.

(** What the driver's walk needs of an output style. *)
Definition io_code (io : IOStyle St) : Prop :=
  (forall d, mexT (io_diag io d)) /\ (forall v, mexT (io_emit io v)) /\ mexT (io_exit io).

Lemma io_S_code : io_code (io_S get_so set_so).
Proof using . ltac2:(PinC.pin_clear []).
  split; [| split]; cbn [io_S io_diag io_emit io_exit].
  - intros [a | p | p | | | |]; cbn [s_diag]; first [apply fprintf_code | apply fwrite_code].
  - intros v. apply vprintf_code.
  - apply flush_code.
Qed.
End Out.

(** ** The target and the driver, for any output style and any allocator *)

Section Main.
Context {St ptr : Type}.
Variable io : IOStyle St.
Variable drv_malloc : Z -> M St (option ptr).
Variable drv_free : ptr -> M St unit.
Hypothesis IO : io_code io.
Hypothesis MA : forall n, mexT (drv_malloc n).
Hypothesis FR : forall p, mexT (drv_free p).

Lemma alloc_all_code : forall ns acc, mexT (alloc_all drv_malloc ns acc).
Proof using MA. ltac2:(PinC.pin_clear [@MA]).
  intros ns. induction ns as [| n ns IH]; intros acc; cbn [alloc_all]; [apply mex_ret; exact I |].
  apply mex_seq; [apply MA |]. intros [p |]; [apply IH | apply mex_ret; exact I].
Qed.
Lemma free_all_code : forall ps, mexT (free_all drv_free ps).
Proof using FR. ltac2:(PinC.pin_clear [@FR]).
  intros ps. induction ps as [| p ps IH]; cbn [free_all]; [apply mex_ret; exact I |].
  apply mex_seq; [apply FR | intros _; exact IH].
Qed.

(** The harness returns 0, with or without its optional allocations. *)
Lemma fuzz_one_code : forall pre opt data, cmex (fun rc => rc = 0) (CRSimAnd7More.HarnessC.fuzz_one drv_malloc drv_free
  pre opt data).
Proof using MA FR. ltac2:(PinC.pin_clear [@MA; @FR]).
  intros pre opt data. unfold CRSimAnd7More.HarnessC.fuzz_one.
  apply (cmex_bind (fun _ => True)); [apply cmex_lift; apply alloc_all_code | intros ps _].
  assert (WO : mex (fun rc => rc = 0) (fuzz_without drv_free ps)).
  { unfold fuzz_without. apply mex_seq; [apply free_all_code | intros _; apply mex_ret; reflexivity]. }
  destruct (_ <? _)%nat; [apply cmex_lift; exact WO |]. apply cmex_choice; apply cmex_lift; [| exact WO].
  unfold fuzz_with. apply mex_seq; [apply alloc_all_code | intros ps'].
  apply mex_seq; [apply free_all_code | intros _; apply mex_ret; reflexivity].
Qed.

Section Target.
Variable fuzz_one : list Z -> MC St Z.
Hypothesis FO : forall data, cmex (fun rc => rc = 0) (fuzz_one data).

Lemma run_calls_code : forall n payload,
  cmex (fun b => b = 0) (CRSimAnd7More.AdapterC.run_calls fuzz_one (io_emit io) n payload 0).
Proof using IO FO. ltac2:(PinC.pin_clear [@IO; @FO]).
  intros n payload. induction n as [| n IH]; cbn [CRSimAnd7More.AdapterC.run_calls]; [apply cmex_ret; reflexivity |].
  apply (cmex_bind (fun rc => rc = 0)); [apply FO | intros rc ->].
  apply (cmex_bind (fun _ => True)); [apply cmex_lift; apply IO | intros _ _; exact IH].
Qed.

Lemma target_code : forall cfg payload,
  cmex (fun c => c = 0 \/ c = 2) (CRSimAnd7More.AdapterC.target_run drv_malloc drv_free fuzz_one (io_emit io) cfg
    payload).
Proof using IO MA FR FO. ltac2:(PinC.pin_clear [@IO; @MA; @FR; @FO]).
  intros cfg payload. unfold CRSimAnd7More.AdapterC.target_run. cbv zeta.
  apply (cmex_bind (fun _ => True)).
  { apply cmex_lift. unfold payload_copy. cbv zeta. destruct (_ =? 0); [apply mex_ret; exact I |].
    apply mex_seq; [apply MA | intros r; apply mex_ret; exact I]. }
  intros [owned |] _; [| apply cmex_ret; right; reflexivity].
  apply (cmex_bind (fun b => b = 0)); [apply run_calls_code | intros b ->].
  apply (cmex_bind (fun _ => True)); [| intros _ _; apply cmex_ret; left; reflexivity].
  apply cmex_lift. destruct owned; [apply FR | apply mex_ret; exact I].
Qed.
End Target.

Lemma read_all_code : forall read_stage path, mexT (read_all io drv_malloc drv_free read_stage path).
Proof using IO MA FR. ltac2:(PinC.pin_clear [@IO; @MA; @FR]).
  intros rs path. destruct IO as (IOd & _ & _). unfold read_all.
  apply mex_seq; [apply mex_sys; exact I | intros [e | fd]].
  1: { apply mex_seq; [apply IOd | intros _; apply mex_ret; exact I]. }
  apply mex_seq; [apply MA | intros [buf |]].
  2: { apply mex_seq; [apply IOd | intros _; apply mex_ret; exact I]. }
  apply mex_seq.
  - apply mex_loop. intros st. unfold read_loop_body. cbv zeta. apply mex_seq.
    + destruct (_ =? _); [| apply mex_ret; exact I].
      destruct (_ <=? _); [apply mex_seq; [apply IOd | intros _; apply mex_ret; exact I] |].
      apply mex_seq; [apply MA | intros [nb |]].
      * apply mex_seq; [apply FR | intros _; apply mex_ret; exact I].
      * apply mex_seq; [apply IOd | intros _; apply mex_ret; exact I].
    + intros [st1 |]; [| apply mex_ret; exact I]. apply mex_seq; [apply mex_sys; exact I | intros [e | bs]].
      * apply mex_seq; [apply IOd | intros _; apply mex_ret; exact I].
      * destruct (_ =? _)%nat; apply mex_ret; exact I.
  - intros [| buf' content]; [apply mex_ret; exact I |].
    apply mex_seq; [apply mex_sys; exact I | intros _; apply mex_ret; exact I].
Qed.

Section Driver.
Variables (read_stage : Z) (alloc_init : Z -> M St unit) (run : Z -> list Z -> MC St Z) (alloc_count : M St Z).
Hypothesis AI : forall z, mexT (alloc_init z).
Hypothesis RU : forall cfg payload, cmex (fun c => c = 0 \/ c = 2) (run cfg payload).
Hypothesis AC : mex (fun n => n = 0) alloc_count.

Lemma main_code : forall argv, cmex (fun c => c = 0 \/ c = 2)
  (CRSimAnd7More.DriverC.main_model io drv_malloc drv_free read_stage alloc_init run alloc_count argv).
Proof using IO MA FR AI RU AC. ltac2:(PinC.pin_clear [@IO; @MA; @FR; @AI; @RU; @AC]).
  intros argv. pose proof IO as (IOd & _ & _). unfold CRSimAnd7More.DriverC.main_model.
  assert (TWO : @mex St Z (fun c => c = 0 \/ c = 2) (mret 2)) by (apply mex_ret; right; reflexivity).
  destruct (negb _); [apply cmex_lift; apply mex_seq; [apply IOd | intros _; exact TWO] |].
  apply (cmex_bind (fun _ => True)); [apply cmex_lift; apply read_all_code | intros [| buf content] _].
  - apply cmex_ret. right. reflexivity.
  - cbv zeta. destruct (_ <? _).
    { apply cmex_lift. apply mex_seq; [apply IOd | intros _]. apply mex_seq; [apply FR | intros _; exact TWO]. }
    destruct (_ <? _).
    { apply cmex_lift. apply mex_seq; [apply IOd | intros _]. apply mex_seq; [apply FR | intros _; exact TWO]. }
    apply (cmex_bind (fun _ => True)); [apply cmex_lift; apply AI | intros _ _].
    apply (cmex_bind (fun c => c = 0 \/ c = 2)); [apply RU | intros status Hst].
    apply (cmex_bind (fun c => c = 0 \/ c = 2)).
    + apply cmex_lift. destruct (Z.testbit _ _); [| apply mex_ret; exact Hst].
      apply (mex_bind (fun n => n = 0)); [exact AC | intros n ->]. apply mex_ret. left. reflexivity.
    + intros status' Hst'. apply (cmex_bind (fun _ => True)); [apply cmex_lift; apply FR | intros _ _].
      apply cmex_ret. exact Hst'.
Qed.
End Driver.

Lemma exit_code : forall c, E c -> cmex (St := St) (fun _ => True) (CRSimAnd7More.DriverC.exit_model io c).
Proof using IO. ltac2:(PinC.pin_clear [@IO]).
  intros c Hc. destruct IO as (_ & _ & IOx). unfold CRSimAnd7More.DriverC.exit_model. apply cmex_lift. unfold
    StdioAnd5More.Driver.exit_model.
  apply mex_seq; [exact IOx | intros _; apply mex_sys; exact Hc].
Qed.
End Main.

(** ** The allocator's model *)

Section Alloc.
Context {rc : RunConst.runConstT}.

Lemma ev_step_code : forall atop e, mexT (ProgDeps.ev_step atop e).
Proof using . ltac2:(PinC.pin_clear []).
  intros atop [req | addr len prot flags | addr len | addr len prot | a b c | a]; cbn [ProgDeps.ev_step]; mexs.
Qed.
Lemma membed_code : forall {R} atop (t : stree ev Z R), mexT (ProgDeps.membed atop t).
Proof using . ltac2:(PinC.pin_clear []).
  intros R atop t. induction t as [r | e k IH]; cbn [ProgDeps.membed]; [apply mex_ret; exact I |].
  apply mex_seq; [apply ev_step_code | exact IH].
Qed.
Lemma raw_malloc_code : forall n, mexT (raw_malloc n).
Proof using . ltac2:(PinC.pin_clear []).
  intros n. unfold raw_malloc. apply mex_seq; [apply mex_get | intros s].
  apply mex_seq; [apply membed_code | intros [st p]]. apply mex_seq; [apply mex_upd | intros _; apply mex_ret; exact I].
Qed.
Lemma raw_free_code : forall p, mexT (raw_free p).
Proof using . ltac2:(PinC.pin_clear []).
  intros p. unfold raw_free. apply mex_seq; [apply mex_get | intros s].
  apply mex_seq; [apply membed_code | intros st; apply mex_upd].
Qed.
End Alloc.
End Codes.

(** ** The program *)

#[local] Transparent mex cmex.
Definition code02 (c : Z) : Prop := c = 0 \/ c = 2.

Theorem prog_code : forall segs rs inp en, cex code02 (fun _ => True) (progC_tree segs rs inp en).
Proof.
  intros segs rs inp en. unfold progC_tree.
  apply (cex_cebind _ (fun _ : Empty_set => True)); [| exact I | intros [[] ?]].
  pose proof (io_S_code code02 ps_so set_so_ps) as IO. fold io in IO.
  assert (H : cmex code02 (fun _ : Empty_set => True) (prog_withC rs (argv_Z (in_argv inp)))); [| exact (H _)].
  unfold prog_withC. apply (cmex_bind _ (fun _ => True)).
  { apply cmex_lift. unfold startup. apply mex_seq; [apply mex_sys; exact I | intros _; apply mex_ret; exact I]. }
  intros _ _. apply (cmex_bind _ code02); [| intros c Hc; exact (exit_code _ io IO c Hc)].
  apply (main_code code02 io raw_malloc raw_free IO (raw_malloc_code _) (raw_free_code _)).
  - intros z. apply mex_ret. exact I.
  - intros cfg payload. unfold runC.
    apply (target_code code02 io raw_malloc raw_free IO (raw_malloc_code _) (raw_free_code _)).
    intros data. exact (fuzz_one_code _ raw_malloc raw_free (raw_malloc_code _) (raw_free_code _) _ _ data).
  - apply mex_ret. reflexivity.
Qed.

Theorem prog_exits : forall step segs rs inp en mo,
  call step (exits_ok node nexit [Z_to_bv 64 0; Z_to_bv 64 2]) (fun _ _ => True) (progC_tree segs rs inp en) mo.
Proof.
  intros step segs rs inp en mo. eapply call_mono; [exact (cex_call _ step _ _ mo (prog_code segs rs inp en)) | |].
  - intros n mo1 Hn code mo2 Hx. destruct n as [| | | | | | | c | | | |]; try contradiction Hx.
    destruct Hx as [-> _]. destruct Hn as [-> | ->]; [left | right; left]; apply bv_eq; vm_compute; reflexivity.
  - intros r mo1 _. exact I.
Qed.
