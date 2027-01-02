(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.RtSafeX —          (team-lead     /    , N-11-25): a stop at an unsafe read or fstat, made visible to A4 r5's
      one-sided simulation as an EXIT. NEW.

    ZL2.RtPairSimN's [rsimN] relates complete paths and exits only, so a run that stops at a node (lps has no answer
    for a read of a device, nor for an fstat without a usable stat pin) is not visible to it. Here:
    - [r1p_pr]: the node safety that RtPlainR1PB's PIO walk reads (its PIO_recv uses nsafe at NRead and NFstat, and
      since     / Da4 at NOpenR:          G17);
    - [nexitX]: lps's exit, or a stop with the code [xcode] (no lps exit has it: [nexit_code_ne]) at a node that is not
      [r1p_pr]-safe;
    - [memtree_noexitX] / [STOT_X]: a tree of memory requests has no such stop, so the ASan allocator laws' STOT at
      [nexit] gives the STOT at [nexitX];
    - [tsafe_texitX]: on an [r1p_pr]-safe tree every [nexitX] exit is an lps exit;
    - [texitX_safe]: a tree with no [xcode] exit is [r1p_pr]-safe ([r1p_pr] is decidable, [r1p_pr_dec]);
    - [tsafe_rt_pr]: lps's whole safety (nsafe_rt along nstep_rt) gives [r1p_pr] along nstep_ok. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.ITree
  ubsan_halts.Lib.Nodes Core.Lib.NodesRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.RtMSpec Core.ZL2.RtPairSim
  Asan.ZL2.RtPairA Asan.ZL2.RtPairMem.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Open Scope Z_scope.

(** ** 1. The safety the PIO walk reads, and the stop *)
(*          (G17, N-11-25): NOpenR added. Since     / Da4 the PIO walk's open reads nsafe at NOpenR
   (RtPlainNilB.pn_nopenr_err: the ENOMEM answer is granted only at a safe table), so the safety it reads includes it. *)
Definition r1p_pr (n : node) (mo : Model) : Prop :=
  match n with NRead _ _ _ | NFstat _ _ | NOpenR _ | NOpen _ => nsafe_rt n mo | _ => True end.

Definition xcode : word := Z_to_bv 64 256.

Definition nexitX (n : node) (mo : Model) (code : word) (mo' : Model) : Prop :=
  nexit n mo code mo' \/ (~ r1p_pr n mo /\ code = xcode /\ mo' = mo).

Lemma usable_stat_pin_dec : forall mo id ok,
  OpenGuard.usable_stat_pin mo id ok \/ ~ OpenGuard.usable_stat_pin mo id ok.
Proof.
  intros mo id ok. unfold OpenGuard.usable_stat_pin.
  destruct (statpin_lookup (m_statpins mo) id) as [sp|] eqn:E3.
  - destruct (Uapi.stat_buf_wf (sp_bytes sp) && ok (sp_bytes sp)) eqn:E4.
    + left. intros sp' H. injection H as <-. exact E4.
    + right. intros H. rewrite (H sp eq_refl) in E4. discriminate E4.
  - left. intros sp' H. discriminate H.
Qed.

Lemma fstat_safe_dec : forall mo fd, fstat_safe mo fd \/ ~ fstat_safe mo fd.
Proof.
  intros mo fd. unfold fstat_safe.
  destruct (fd_lookup (m_fds mo) fd) as [e|] eqn:E1.
  2: { right. intros (e & id & ok & H & _). discriminate H. }
  destruct (OpenGuard.open_pin mo fd e) as [[id ok]|] eqn:E2.
  2: { right. intros (e' & id & ok & H & H2 & _). injection H as <-. rewrite E2 in H2. discriminate H2. }
  destruct (usable_stat_pin_dec mo id ok) as [U|U].
  - left. exists e, id, ok. split; [reflexivity|]. split; [exact E2| exact U].
  - right. intros (e' & id' & ok' & H & H2 & H3). injection H as <-. rewrite E2 in H2. injection H2 as <- <-.
    exact (U H3).
Qed.

(* NOpen joins r1p_pr (nsafe_rt there), since the PIO walk's open now reads it (RtPlainNil.pn_nopen_err);
   nsafe_rt at NOpen is decided below, every atom of nsafe at a short name *)
Lemma forall_in_false_dec : forall {A : Type} (f : A -> bool) (l : list A),
  (forall b, In b l -> f b = false) \/ ~ (forall b, In b l -> f b = false).
Proof.
  intros A f l. induction l as [|a l IH].
  - left. intros b [].
  - destruct (f a) eqn:Ea.
    + right. intros H. rewrite (H a (or_introl eq_refl)) in Ea. discriminate Ea.
    + destruct IH as [H|H].
      * left. intros b [<-|Hb]; [exact Ea| exact (H b Hb)].
      * right. intros H'. apply H. intros b Hb. exact (H' b (or_intror Hb)).
Qed.

Lemma nsafe_rt_open_dec : forall path mo, nsafe_rt (NOpen path) mo \/ ~ nsafe_rt (NOpen path) mo.
Proof.
  intros path mo. cbn [nsafe_rt].
  lazymatch goal with |- (if ?c then _ else _) \/ _ => destruct c end; [left; exact I|].
  cbn [nsafe].
  lazymatch goal with
  | |- (?NE /\ ?FA /\ (?ln < ?pm)%nat /\ ?AO = false /\ ?LF = false) \/ _ =>
      assert (Dne : NE \/ ~ NE) by (destruct path; [right; intros H; apply H; reflexivity| left; discriminate]);
      assert (Dfa : FA \/ ~ FA) by (apply forall_in_false_dec);
      destruct Dne as [Hne|Hne]; [| right; intros (H & _); exact (Hne H)];
      destruct Dfa as [Hfa|Hfa]; [| right; intros (_ & H & _); exact (Hfa H)];
      destruct (Compare_dec.lt_dec ln pm) as [Hl|Hl]; [| right; intros (_ & _ & H & _); exact (Hl H)];
      destruct AO eqn:Eo; [right; intros (_ & _ & _ & H & _); discriminate H|];
      destruct LF eqn:Ef; [right; intros (_ & _ & _ & _ & H); discriminate H|];
      left; split; [exact Hne| split; [exact Hfa| split; [exact Hl| split; reflexivity]]]
  end.
Qed.

Lemma r1p_pr_dec : forall n mo, r1p_pr n mo \/ ~ r1p_pr n mo.
Proof.
  intros n mo. destruct n; cbn [r1p_pr]; try (left; exact I); try (apply nsafe_rt_open_dec).
  - cbn [nsafe_rt nsafe].
    destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|]; [destruct e|];
      first [left; exact I | right; intros H; exact H].
  - cbn [nsafe_rt nsafe]. apply fstat_safe_dec.
  - (*          (G17): NOpenR, every atom of nsafe decided *)
    cbn [nsafe_rt nsafe].
    destruct path as [|b q]; [left; left; left; reflexivity|].
    lazymatch goal with
    | |- (((_ = []) \/ (?pm <= ?ln)%nat) \/ (_ /\ _ /\ ?PS = None /\ ?RM ?RES /\ ?LF = false)) \/ _ =>
        destruct (Compare_dec.le_dec pm ln) as [Hl|Hl]; [left; left; right; exact Hl|];
        destruct PS eqn:EPS;
          [right; intros [[H|H]|(_ & _ & H & _)]; [discriminate H| exact (Hl H)| discriminate H]|];
        destruct LF eqn:ELF;
          [right; intros [[H|H]|(_ & _ & _ & _ & H)]; [discriminate H| exact (Hl H)| discriminate H]|];
        assert (Hd : RM RES \/ ~ RM RES) by (destruct RES as [k e| | | | | |]; [destruct e|..]; cbn; tauto);
        destruct Hd as [Hd|Hd];
          [left; right; split; [intros H; discriminate H|]; split; [lia|]; split; [reflexivity|];
           split; [exact Hd| reflexivity]
          | right; intros [[H|H]|(_ & _ & _ & H & _)]; [discriminate H| exact (Hl H)| exact (Hd H)]]
    end.
Qed.

(** no lps exit has the code [xcode]: an exit code is masked to eight bits *)
Lemma mask_ne_xcode : forall w : word, bv_and w (Z_to_bv 64 255) <> xcode.
Proof.
  intros w E. apply (f_equal bv_unsigned) in E. rewrite bv_and_unsigned in E.
  unfold xcode in E.
  rewrite (Z_to_bv_small 64 255) in E by (split; [lia| vm_compute; reflexivity]).
  rewrite (Z_to_bv_small 64 256) in E by (split; [lia| vm_compute; reflexivity]).
  change 255 with (Z.ones 8) in E. rewrite Z.land_ones in E by lia.
  pose proof (Z.mod_pos_bound (bv_unsigned w) (2 ^ 8) ltac:(lia)) as Hb.
  lia.
Qed.

Lemma nexit_code_ne : forall n mo code mo', nexit n mo code mo' -> code <> xcode.
Proof.
  intros n mo code mo' Hx E. destruct n; cbn [nexit] in Hx; try contradiction.
  destruct Hx as [Hc _]. subst code. exact (mask_ne_xcode _ E).
Qed.

(** ** 2. Memory trees have no such stop *)
Lemma memtree_noexitX : forall {R} (t : itree node R) mo tr, memtree t -> ~ texit nstep_ok nexitX t mo tr.
Proof.
  intros R t. induction t as [r0|n k IH|k IH]; intros mo tr Ht Hx; cbn [memtree texit] in Ht, Hx.
  - exact Hx.
  - destruct Ht as [Hn Hk]. destruct Hx as [(code & mo' & [Hx| (Hp & _ & _)] & _)|(rsp & mo' & evs & tr' & _ & Hx & _)].
    + exact (mem_nexit n mo code mo' Hn Hx).
    + apply Hp. destruct n; cbn in Hn; try contradiction; exact I.
    + exact (IH rsp mo' tr' (Hk rsp) Hx).
  - destruct Hx as [bs Hx]. exact (IH bs mo tr (Ht bs) Hx).
Qed.

Lemma STOT_X {St A} (t : itree node (exc (A * St))) mo (P : A -> St -> Model -> Prop) :
  memtree t -> STOT nstep_ok nexit t mo P -> STOT nstep_ok nexitX t mo P.
Proof.
  intros Hm (S1 & _ & S3). split; [exact S1|]. split; [| exact S3].
  intros tr Hx. exact (memtree_noexitX t mo tr Hm Hx).
Qed.

(** ** 3. Safety and the stop *)
Lemma tsafe_texitX : forall {R} (t : itree node R) mo tr,
  tsafe nstep_ok r1p_pr t mo -> texit nstep_ok nexitX t mo tr -> texit nstep_ok nexit t mo tr.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo tr HS Hx; cbn [tsafe texit] in HS, Hx |- *.
  - exact Hx.
  - destruct HS as [Hn Hk].
    destruct Hx as [(code & mo' & [Hex| (Hns & _ & _)] & ->)|(rsp & mo' & evs & tr' & Hst & Hx & ->)].
    + left. exists code, mo'. split; [exact Hex| reflexivity].
    + contradiction.
    + right. exists rsp, mo', evs, tr'. split; [exact Hst|]. split; [exact (IH rsp mo' tr' (Hk rsp mo' evs Hst) Hx)|].
      reflexivity.
  - destruct Hx as [bs Hx]. exists bs. exact (IH bs mo tr (HS bs) Hx).
Qed.

(** an lps exit's trace ends with an exit event whose code is not [xcode] *)
Lemma texit_last : forall {R} (t : itree node R) mo tr, texit nstep_ok nexit t mo tr ->
  exists tr0 c fs, tr = tr0 ++ [ExitEv c fs] /\ c <> xcode.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo tr Hx; cbn [texit] in Hx.
  - destruct Hx.
  - destruct Hx as [(code & mo' & Hex & ->)|(rsp & mo' & evs & tr' & _ & Hx & ->)].
    + exists [], code, (Fs.fs_observe (m_fs mo')). split; [reflexivity| exact (nexit_code_ne _ _ _ _ Hex)].
    + destruct (IH rsp mo' tr' Hx) as (tr0 & c & fs & -> & Hc). exists (evs ++ tr0), c, fs.
      split; [rewrite app_assoc; reflexivity| exact Hc].
  - destruct Hx as [bs Hx]. exact (IH bs mo tr Hx).
Qed.

(** so a safe tree has no [xcode] exit *)
Lemma tsafe_no_xexit : forall {R} (t : itree node R) mo tr fs,
  tsafe nstep_ok r1p_pr t mo -> ~ texit nstep_ok nexitX t mo (tr ++ [ExitEv xcode fs]).
Proof.
  intros R t mo tr fs HS Hx. destruct (texit_last t mo _ (tsafe_texitX t mo _ HS Hx)) as (tr0 & c & fs' & E & Hc).
  apply app_inj_tail in E as [_ E]. injection E as Ec _. exact (Hc (eq_sym Ec)).
Qed.

(** and a tree with no [xcode] exit is safe *)
Lemma texitX_safe : forall {R} (t : itree node R) mo,
  (forall tr fs, ~ texit nstep_ok nexitX t mo (tr ++ [ExitEv xcode fs])) -> tsafe nstep_ok r1p_pr t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo H; cbn [tsafe].
  - exact I.
  - split.
    + destruct (r1p_pr_dec n mo) as [Hp|Hp]; [exact Hp|]. exfalso.
      apply (H [] (Fs.fs_observe (m_fs mo))). cbn [texit app]. left. exists xcode, mo.
      split; [right; split; [exact Hp| split; reflexivity]| reflexivity].
    + intros rsp mo' evs Hst. apply IH. intros tr fs Hx. apply (H (evs ++ tr) fs). cbn [texit].
      right. exists rsp, mo', evs, (tr ++ [ExitEv xcode fs]). split; [exact Hst|]. split; [exact Hx|].
      rewrite app_assoc. reflexivity.
  - intros bs. apply IH. intros tr fs Hx. apply (H tr fs). cbn [texit]. exists bs. exact Hx.
Qed.

(** lps's whole safety gives the PIO walk's *)
Lemma tsafe_rt_pr : forall {R} (t : itree node R) mo,
  tsafe nstep_rt nsafe_rt t mo -> tsafe nstep_ok r1p_pr t mo.
Proof.
  intros R t. induction t as [r|n k IH|k IH]; intros mo HS; cbn [tsafe] in HS |- *.
  - exact I.
  - destruct HS as [Hn Hk]. split.
    + destruct n; cbn [r1p_pr]; first [exact I| exact Hn].
    + intros rsp mo' evs [Hst _]. exact (IH rsp mo' (Hk rsp mo' evs Hst)).
  - intros bs. exact (IH bs mo (HS bs)).
Qed.
