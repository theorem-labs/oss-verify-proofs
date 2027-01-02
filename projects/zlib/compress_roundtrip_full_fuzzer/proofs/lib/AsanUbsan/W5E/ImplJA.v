(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*               (          ): W5E/ImplJA.v from live W5D/ImplJA.v, md5                                  *)
(** * W5E.ImplJA — the ASan chain's refinement judgment at CONFIGURATIONS (R1, option 2, "the ghost in the refinement
      relation":                            ).  STATEMENT FILE r0 (      ,           ), for        's gate before the
      30 h starts.  NEW.
    r1 (                 , F1,             ;               's        finding that an over-approximating allocator
      Pick has DEAD branches, nodes lps never answers): tsem counts a step only through a nonempty continuation (a dead
      branch's trace set is empty); prog_free asks for an answer at non-silent nodes only; sinv asks inclusion into
      every live branch; J_node_stmt gains [~ silent n]; tsem_ttrace_stmt loses its prog_free premise.  J, JM, GH and
      every law's statement but those two are unchanged.

    Why.  Spec.Monad's [implM] relates a model action to pure machine steps.  On the ASan image the machine also
    materializes lazy shadow pages and the runtime's calls step the kernel's address space; the ASan accounting (AST's
    [macct]: eager_used + the runtime's allowance <= vm_limit) lives in the kernel model, which implM's post never sees.
    So the chain's refinement is stated at configurations (machine state + kernel model), in the CPS world of
    AS.ShapeAlg's [realizes] and Lib.RzCPS's [cps], as gzio's GzA.ImplMA is, but with events.

    1. [tsem t mo K]: the model's trace set: the traces of the paths of [t] from the model kernel state [mo] under the
       trace node relation [step] (the instance: A4's [nstep_ok], ZL2/RtPairA l.245) and [nexit], each path continued
       by [K] at its leaf.  The model's premises: [unr_free] (no reachable unreachable leaf), [prog_free] (a step or an
       exit at every reachable node), [sinv] (at a Pick, and at a SILENT node, every branch has the same traces).
    2. [J act s Q c]: for every model kernel state [mm] that [c]'s kernel model [MR]-extends, and every leaf
       continuation [K]: under the model's premises at [mm], if every config [c'] the run can end in with [Q a s' c'],
       at the end [mm'] of a path of [act s] from [mm], realizes [K a s' mm'], then [c] realizes [tsem (act s) mm K].
       [realizes] is exact (both inclusions), so J says the run's traces ARE the model's.
    3. [JM act s Q Σ ms]: the walk-level judgment, the GHOST in the relation.  The walks keep their machine-state shape
       plus the runtime ghost [Σ]: at every config [c] that W5A's ASTA relates to ([Σ], [ms]) (the accounting at Σ's
       allowance, ARTM Σ, [c]'s restricted machine state is [ms]), J holds with the post's configs related the same way
       to [Q]'s ([Σ'], [ms']).
    4. The laws.  PROVED here: J_ret, J_mono, J_cps, J_unr, J_pick, J_full; JM_ret, JM_mono, JM_unr, JM_pick.
       STATED here (Prop definitions), with owner and point price: J_bind_stmt, J_path_stmt (a runtime call from its
       RT cps contract), J_node_stmt (an observable node), JM_evt_stmt (an evt stretch, by RzCPS.ast_evt),
       tsem_ttrace_stmt (the bridge to A4's trace form).
    5. The hole: A5 at J is rmain_stmtJ (              ) + the exit twin, by J_bind, then J_full and the bridge give
       [realizes c (prefix closure of ttrace nstep_ok nexit full mm)],        's HandoffSTARTM.hs_hole_startm premise,
       per config; A4's trace statement makes it the same set at every startup config.
    6. What J does NOT give: implM.  J is behavioural (traces), implM is operational (the restricted machine reaches
       each node with that node's syscall in its registers).  A J triple does not imply the implM triple: a run can
       realize the model's traces while reaching a silent node by a path implM does not describe.  The observable
       claim does not get weaker: J gives the run's trace set EXACTLY, implM gave it only through Lib/ITree's plain
       adequacy, which needs no lazy maps and so does not apply on the ASan image at all. *)

From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.AS.ShapeAlg.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Exec
  ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes Asan.Lib.RzCPS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Spec.Monad.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.RT_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.ZL2W.RtImageB.
Import ListNotations.
Import ubsan_halts.Lib.ITree.Exc.
Local Notation asegs := RtImageB.rtb_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ------------------------------------------------------------------------- *)
(* 1. The model's trace set and its premises                                 *)
(* ------------------------------------------------------------------------- *)

Section TSem.
(** the trace node relation (the instance: A4's [nstep_ok] = Lib/NodesRt's [nstep_rt] with granted memory answers)
    and the exit relation (Lib/Nodes' [nexit]) *)
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
(** the nodes whose answers no trace may depend on (the instance: ZL2/RtPairSim's [mem_node]: brk / mmap / munmap /
    mprotect / madvise, the runtime's and the allocator model's own) *)
Variable silent : node -> Prop.

(** the traces of [t]'s paths from [mo], prefix-closed at every node, each path continued by [K] at its leaf.
    r1 (F1,             ;               's        dead-Pick finding): a step counts only when its continuation's
    trace set is NONEMPTY, so a DEAD branch (one that stops at a node lps does not answer at all) has the EMPTY trace
    set and adds nothing to a Pick's or a silent node's union.  "Live" is thus tsem's own nonemptiness, built from
    the instance [step] alone (lps's node relation through A4's nstep_ok): no new trusted definition.  With the
    empty continuation tsem is exactly the prefix closure of the complete traces ([tsem_ttrace], no premise). *)
Fixpoint tsem {R} (t : itree node R) (mo : Model) (K : R -> Model -> TSet) : TSet :=
  match t with
  | Ret r => K r mo
  | Vis n k => fun tr =>
      (exists code mo', nexit n mo code mo' /\ is_prefix tr [ExitEv code (Fs.fs_observe (m_fs mo'))])
      \/ (exists rsp mo' evs, step n mo rsp mo' evs /\ (exists tr0, tsem (k rsp) mo' K tr0)
                              /\ t_emit evs (tsem (k rsp) mo' K) tr)
  | Pick k => fun tr => exists bs, tsem (k bs) mo K tr
  end.

(** no path from [mo] reaches an unreachable leaf (GzA.ImplMA's) *)
Definition unr_free {X} (t : itree node (exc X)) (mo : Model) : Prop := forall tr mo', ~ tpath step t mo tr Unr mo'.

(** every NON-SILENT node a path reaches has a step or an exit there (GzA.ImplMA's, with the exit).  r1 (F1): a
    silent node may have no answer at all (a dead branch of an over-approximating allocator Pick); its tsem is then
    empty.  The non-silent nodes are as in r0 (J_stuck's use: an I/O node the model cannot answer) *)
Fixpoint prog_free {X} (t : itree node X) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => (~ silent n -> (exists rsp mo' evs, step n mo rsp mo' evs) \/ (exists code mo', nexit n mo code mo'))
               /\ forall rsp mo' evs, step n mo rsp mo' evs -> prog_free (k rsp) mo'
  | Pick k => forall bs, prog_free (k bs) mo
  end.

(** the silent branches do not change the traces: at a Pick every choice, and at a silent node every answer (which
    emits no event, and is no exit), has continued traces INCLUDED in those of every LIVE (nonempty) one, so the
    live ones agree and the dead (empty) ones add nothing (r1, F1).  Lib/ITreeInv's [pick_inv] is its Pick half on
    the whole program; here it is continued by [K], so that the bind law can split it. *)
Fixpoint sinv {R} (t : itree node R) (mo : Model) (K : R -> Model -> TSet) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k =>
      (silent n -> (forall code mo', ~ nexit n mo code mo')
                   /\ forall rsp1 mo1 evs1 rsp2 mo2 evs2, step n mo rsp1 mo1 evs1 -> step n mo rsp2 mo2 evs2 ->
                        (exists tr0, tsem (k rsp2) mo2 K tr0) ->
                        evs1 = [] /\ forall tr, tsem (k rsp1) mo1 K tr -> tsem (k rsp2) mo2 K tr)
      /\ forall rsp mo' evs, step n mo rsp mo' evs -> sinv (k rsp) mo' K
  | Pick k => (forall bs1 bs2, (exists tr0, tsem (k bs2) mo K tr0) -> forall tr, tsem (k bs1) mo K tr -> tsem (k bs2) mo K tr)
              /\ forall bs, sinv (k bs) mo K
  end.

(** every node a path reaches is silent (a runtime call's model: RtMSpecA's raw_mallocA / raw_freeA, ...) *)
Fixpoint silent_tree {R} (t : itree node R) (mo : Model) : Prop :=
  match t with
  | Ret _ => True
  | Vis n k => silent n /\ forall rsp mo' evs, step n mo rsp mo' evs -> silent_tree (k rsp) mo'
  | Pick k => forall bs, silent_tree (k bs) mo
  end.
End TSem.

(** a leaf continuation on results, the unreachable leaf continued by the empty trace alone *)
Definition kexc {A St : Type} (K : A -> St -> Model -> TSet) : exc (A * St) -> Model -> TSet :=
  fun r mo => match r with Ok p => K (fst p) (snd p) mo | Unr => t_nil end.

(* ------------------------------------------------------------------------- *)
(* 2. The judgment at configurations                                         *)
(* ------------------------------------------------------------------------- *)

Section JCfg.
Variable segs : list Segment.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
(** [MR mm mo]: the config's kernel model [mo] is the model's [mm] but for what the run does outside the model (the
    instance: the lazy pages the machine materialized, [same_but_materialized]'s reflexive-transitive closure) *)
Variable MR : Model -> Model -> Prop.
Context {St : Type}.

Definition J {A} (act : ubsan_halts.Spec.Monad.M St A) (s : St) (Q : A -> St -> config -> Prop) (c : config) : Prop :=
  forall (mm : Model) (K : A -> St -> Model -> TSet),
    MR mm (cfg_model c) ->
    unr_free step (act s) mm -> prog_free step nexit silent (act s) mm -> sinv step nexit silent (act s) mm (kexc K) ->
    (forall tr a s' mm' c', tpath step (act s) mm tr (Ok (a, s')) mm' -> Q a s' c' -> MR mm' (cfg_model c') ->
       realizes segs c' (K a s' mm')) ->
    realizes segs c (tsem step nexit (act s) mm (kexc K)).

(* ------------------------------------------------------------------------- *)
(* 4a. The laws of J: proved                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma J_ret : forall {A} (a : A) s (Q : A -> St -> config -> Prop) c, Q a s c -> J (ubsan_halts.Spec.Monad.mret a) s Q
  c.
Proof.
  intros A a s Q c HQ mm K HMR _ _ _ Hleaf. unfold ubsan_halts.Spec.Monad.mret. cbn [tsem kexc fst snd].
  exact (Hleaf [] a s mm c (conj eq_refl (conj eq_refl eq_refl)) HQ HMR).
Qed.

Lemma J_mono : forall {A} (act : ubsan_halts.Spec.Monad.M St A) s (Q Q' : A -> St -> config -> Prop) c,
  J act s Q c -> (forall a s' c', Q a s' c' -> Q' a s' c') -> J act s Q' c.
Proof.
  intros A act s Q Q' c H HQ mm K HMR Hu Hp Hs Hleaf. apply (H mm K HMR Hu Hp Hs).
  intros tr a s' mm' c' Hpath Hq HMR'. exact (Hleaf tr a s' mm' c' Hpath (HQ _ _ _ Hq) HMR').
Qed.

(** a silent stretch of the run (a runtime call's machine part; an evt stretch by RzCPS.ast_evt) that keeps [MR] *)
Lemma J_cps : forall {A} (act : ubsan_halts.Spec.Monad.M St A) s Q (P' : config -> Prop) c,
  cps segs (eq c) P' ->
  (forall c', P' c' -> (forall mm, MR mm (cfg_model c) -> MR mm (cfg_model c')) /\ J act s Q c') ->
  J act s Q c.
Proof.
  intros A act s Q P' c Hc Hk mm K HMR Hu Hp Hs Hleaf.
  apply (Hc _ c eq_refl). intros c' HP'. destruct (Hk c' HP') as (Hm & HJ).
  exact (HJ mm K (Hm mm HMR) Hu Hp Hs Hleaf).
Qed.

Lemma J_unr : forall {A} s (Q : A -> St -> config -> Prop) c, J (@ubsan_halts.Spec.Monad.munr St A) s Q c.
Proof. intros A s Q c mm K _ Hu. exfalso. apply (Hu [] mm). cbn. repeat split. Qed.

(** a model Pick: the machine's own choice [bs], the others by [sinv] *)
Lemma J_pick : forall (B : Type) n (k : list Z -> ubsan_halts.Spec.Monad.M St B) s Q c bs,
  J (k (ubsan_halts.Spec.Monad.fit n bs)) s Q c -> J (ubsan_halts.Spec.Monad.mbind (@ubsan_halts.Spec.Monad.mpick St n)
    k) s Q c.
Proof.
  intros B n k s Q c bs H mm K HMR Hu Hp Hs Hleaf.
  unfold ubsan_halts.Spec.Monad.mbind, ubsan_halts.Spec.Monad.mpick, ebind in *. cbn [bind fst snd] in *.
  destruct Hs as (Hsame & Hrec).
  assert (Hu' : unr_free step (k (ubsan_halts.Spec.Monad.fit n bs) s) mm).
  { intros tr mo' Hpath. apply (Hu tr mo'). cbn [tpath]. exists bs. exact Hpath. }
  pose proof (H mm K HMR Hu' (Hp bs) (Hrec bs)) as R.
  eapply rz_conseq; [apply R; intros tr a s' mm' c' Hpath Hq HMR'; apply (Hleaf tr a s' mm' c'); [| exact Hq| exact HMR']|].
  - cbn [tpath]. exists bs. exact Hpath.
  - intros tr. cbn [tsem]. split.
    + intros Ht. exists bs. exact Ht.
    + intros (bs' & Ht).
      (* r1: the machine's branch is live, since it is realized (realizes_nonempty) *)
      apply (Hsame bs' bs); [| exact Ht].
      exists []. apply (realizes_nonempty segs c). apply R.
      intros tr0 a s' mm' c' Hpath Hq HMR'. apply (Hleaf tr0 a s' mm' c'); [| exact Hq| exact HMR'].
      cbn [tpath]. exists bs. exact Hpath.
Qed.

(** the whole program (main, then the exit twin): no leaf is reached, so the trace set is the model's alone *)
Lemma J_full : forall {A} (act : ubsan_halts.Spec.Monad.M St A) s c mm,
  J act s (fun _ _ _ => False) c -> MR mm (cfg_model c) ->
  unr_free step (act s) mm -> prog_free step nexit silent (act s) mm ->
  sinv step nexit silent (act s) mm (kexc (fun (_ : A) (_ : St) _ => t_nil)) ->
  realizes segs c (tsem step nexit (act s) mm (kexc (fun (_ : A) (_ : St) _ => t_nil))).
Proof. intros A act s c mm H HMR Hu Hp Hs. apply (H mm _ HMR Hu Hp Hs). intros _ _ _ _ _ _ []. Qed.

(* ------------------------------------------------------------------------- *)
(* 4b. The laws of J: STATED (owner, point price)                            *)
(* ------------------------------------------------------------------------- *)

(** bind (      , 2 h): a semantic bind lemma ([tsem (ebind t f) mo K] = [tsem t mo] continued by [f]'s [tsem]) and
    the premises' split along paths, as GzA.ImplMA's implMA_bind *)
Definition J_bind_stmt : Prop :=
  forall (A B : Type) (m : ubsan_halts.Spec.Monad.M St A) (f : A -> ubsan_halts.Spec.Monad.M St B) s (Q1 : A -> St ->
    config -> Prop)
         (Q : B -> St -> config -> Prop) c,
    J m s Q1 c -> (forall a s' c', Q1 a s' c' -> J (f a) s' Q c') -> J (ubsan_halts.Spec.Monad.mbind m f) s Q c.

(** a runtime call (       0.5 h for the law; each twin's owner for its premises): the call's machine part is a W5A
    RT cps contract, and from every config it ends in, the model's call has an event-free path to its result; the
    model's call is silent throughout, so [sinv] makes every such path's continued traces the call's *)
Definition J_path_stmt : Prop :=
  forall (A : Type) (act : ubsan_halts.Spec.Monad.M St A) s (Q : A -> St -> config -> Prop) (P' : config -> Prop) c,
    cps segs (eq c) P' ->
    (forall mm, MR mm (cfg_model c) -> silent_tree step silent (act s) mm) ->
    (forall c' mm, P' c' -> MR mm (cfg_model c) ->
       exists a s' mm', tpath step (act s) mm [] (Ok (a, s')) mm' /\ MR mm' (cfg_model c') /\ Q a s' c') ->
    J act s Q c.

(** an observable node at the config of its trap (       1.5 h for the law, with realizes' uniqueness; the io twins'
    owners for the premises, from RzCPS.ast_node_core and Lib/NodesRt's node facts): the run's answers [I] and the
    model's [step] answers at [mm] match both ways, with the same events, and each answer's config is [Q]'s *)
(*            (   ,           ): STATEMENT CHANGED, + [rz_cert segs c] (the node's ROM-blindness certificate,
   AS/ShapeAlg: rz_node needs it) *)
Definition J_node_stmt : Prop :=
  forall (A : Type) (n : node) (dec : resp -> option A) s (Q : A -> St -> config -> Prop) c (I : Type)
         (evs : I -> list event) (nx : I -> config),
    ~ silent n -> node_ok segs c I evs nx -> rz_cert segs c ->
    (forall mm, MR mm (cfg_model c) ->
       (forall i, exists rsp mo', step n mm rsp mo' (evs i) /\ MR mo' (cfg_model (nx i))
                                  /\ forall a, dec rsp = Some a -> Q a s (nx i))
       /\ (forall rsp mo' ev, step n mm rsp mo' ev -> exists i, ev = evs i /\ MR mo' (cfg_model (nx i))
                                                         /\ forall a, dec rsp = Some a -> Q a s (nx i))
       /\ (forall code mo', ~ nexit n mm code mo')) ->
    J (ubsan_halts.Spec.Monad.msys n dec) s Q c.

(** the bridge to A4's trace form (      , 1 h): with the empty continuation, the model's trace set is the prefix
    closure of Lib/ITree's [ttrace] (ZL2/RtPairA's [rt_pairA_traces_stmt] is over [ttrace nstep_ok nexit]).
    r1 (F1): no premise, since tsem now counts a step only through a nonempty continuation *)
Definition tsem_ttrace_stmt : Prop :=
  forall (R : Type) (t : itree node R) mo,
    t_eq (tsem step nexit t mo (fun _ _ => t_nil)) (fun tr => exists full, ttrace step nexit t mo full /\ is_prefix tr full).

End JCfg.

(* ------------------------------------------------------------------------- *)
(* 3. The ghost: the walk-level judgment                                     *)
(* ------------------------------------------------------------------------- *)

Section JGhost.
Variable step : node -> Model -> resp -> Model -> list event -> Prop.
Variable nexit : node -> Model -> word -> Model -> Prop.
Variable silent : node -> Prop.
Variable MR : Model -> Model -> Prop.
Variable RT : rt_sig.
Context {St : Type}.

(** the ghost relation: the ASan accounting at the runtime state [Σ] (W5A's ASTA: AST at Σ's allowance with ARTM Σ),
    and the config's restricted machine state is the walk's [ms] *)
Definition GH (Σ : rts RT) (ms : machine_state) : config -> Prop := ASTA RT Σ (fun _ => True) (eq ms).

Definition JM {A} (act : ubsan_halts.Spec.Monad.M St A) (s : St) (Q : A -> St -> rts RT -> machine_state -> Prop) (Σ :
  rts RT)
    (ms : machine_state) : Prop :=
  forall c, GH Σ ms c ->
    J asegs step nexit silent MR act s (fun a s' c' => exists (Σ' : rts RT) (ms' : machine_state), GH Σ' ms' c' /\ Q a s' Σ' ms') c.

Lemma JM_ret : forall {A} (a : A) s (Q : A -> St -> rts RT -> machine_state -> Prop) Σ ms,
  Q a s Σ ms -> JM (ubsan_halts.Spec.Monad.mret a) s Q Σ ms.
Proof. intros A a s Q Σ ms HQ c HG. apply J_ret. exists Σ, ms. split; [exact HG| exact HQ]. Qed.

Lemma JM_mono : forall {A} (act : ubsan_halts.Spec.Monad.M St A) s (Q Q' : A -> St -> rts RT -> machine_state -> Prop) Σ
  ms,
  JM act s Q Σ ms -> (forall a s' Σ' ms', Q a s' Σ' ms' -> Q' a s' Σ' ms') -> JM act s Q' Σ ms.
Proof.
  intros A act s Q Q' Σ ms H HQ c HG. eapply J_mono; [exact (H c HG)|].
  intros a s' c' (Σ' & ms' & HG' & Hq). exists Σ', ms'. split; [exact HG'| exact (HQ _ _ _ _ Hq)].
Qed.

Lemma JM_unr : forall {A} s (Q : A -> St -> rts RT -> machine_state -> Prop) Σ ms, JM (@ubsan_halts.Spec.Monad.munr St
  A) s Q Σ ms.
Proof. intros A s Q Σ ms c _. apply J_unr. Qed.

Lemma JM_pick : forall (B : Type) n (k : list Z -> ubsan_halts.Spec.Monad.M St B) s Q Σ ms bs,
  JM (k (ubsan_halts.Spec.Monad.fit n bs)) s Q Σ ms -> JM (ubsan_halts.Spec.Monad.mbind (@ubsan_halts.Spec.Monad.mpick
    St n) k) s Q Σ ms.
Proof. intros B n k s Q Σ ms bs H c HG. exact (J_pick asegs step nexit silent MR B n k s _ c bs (H c HG)). Qed.

(** bind at the walk level, from J_bind_stmt (      , with J_bind) *)
Definition JM_bind_stmt : Prop :=
  forall (A B : Type) (m : ubsan_halts.Spec.Monad.M St A) (f : A -> ubsan_halts.Spec.Monad.M St B) s (Q1 : A -> St ->
    rts RT -> machine_state -> Prop)
         (Q : B -> St -> rts RT -> machine_state -> Prop) Σ ms,
    JM m s Q1 Σ ms -> (forall a s' Σ' ms', Q1 a s' Σ' ms' -> JM (f a) s' Q Σ' ms') -> JM (ubsan_halts.Spec.Monad.mbind m
      f) s Q Σ ms.

(** an evt stretch at the walk level (      , 1 h): RzCPS.ast_evt at Σ's allowance with ARTM Σ (mat_stable by
    RT_iface's af_mat_stable) and "MR kept" (mat_stable when MR is closed under [same_but_materialized]), then J_cps.
    The walks' implM_evt steps become JM_evt steps by the rename *)
Definition JM_evt_stmt : Prop :=
  forall (A : Type) (act : ubsan_halts.Spec.Monad.M St A) s (Q : A -> St -> rts RT -> machine_state -> Prop) (P :
    machine_state -> Prop) Σ ms,
    evt asegs P ms -> (forall ms', P ms' -> JM act s Q Σ ms') -> JM act s Q Σ ms.

End JGhost.
