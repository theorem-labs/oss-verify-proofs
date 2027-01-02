(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 22 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 14 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); Proof using lines that clear unused section variables on 9 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 2 section lemmas.
   Addresses of this build written as names of its symbol module, Symbols.Asan. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/Keeps.v, SHA-256
   354a4525df9535bbd5a662919cfbc12625848b1782e037f1aa26e88d0d9068eb and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/Printf_fmts.v, SHA-256
   093d8d1a87e25ee96aac781c18d13539e5aa46ab448e1106a00683a371242ebb and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/Printf_mlib.v, SHA-256
   601a709989d23be0b29164d28180fd574f60a88a194dd068f716c10493ae58cd and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/Printf_pieces.v, SHA-256
   c8c4bb5abb402eabdc4200dd84d6312863d1870d71c1a914e2a2f3d76b48aaf6 and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/Strnlen_iface.v, SHA-256
   b3da58ba2e9d8f0e485b438100c2786d9a8ec21221e5bd34dfa161cad2050251; 5 files joined in one, each a module with its old
   name; only the target's name and the library's path; offsets and lengths of one binary became fields of the record,
   or went to the build's own file; a part of its source that only one build, or no address-sanitizer build, uses. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/Printf_piecesAnd4More.v,
   SHA-256 126ab36b51535f30dc1c935c25dcc396f9c63aad1fc136fd3c1f8347bc669f90; with the module paths of this target. *)
(* 5 modules, each named after the file that it was; other files name them Printf_piecesAnd4More.<module>: Keeps,
   Printf_fmts, Printf_mlib, Printf_pieces, StrnlenRange. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Strings.String Strings.Ascii.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More ITree Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  KStepAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require FmtFpAnd2More
  Printf_model StrFun.

Module Keeps.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver KStepAnd2More.PState.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Fixpoint tall {R} (P : R -> Prop) (t : itree node (exc R)) : Prop :=
  match t with
  | Ret Unr => True
  | Ret (Ok r) => P r
  | Vis _ k => forall rsp, tall P (k rsp)
  end.

Lemma tall_mono : forall {R} (P P' : R -> Prop) t, tall P t -> (forall r, P r -> P' r) -> tall P' t.
Proof.
  induction t as [[|r]|n k IH]; cbn; intros H HP.
  - exact I.
  - apply HP. exact H.
  - intros rsp. eapply IH; [apply H| exact HP].
Qed.

Lemma tall_ebind : forall {A B} (P : A -> Prop) (Q : B -> Prop) (t : itree node (exc A)) (f : A -> itree node (exc B)),
  tall P t -> (forall a, P a -> tall Q (f a)) -> tall Q (ebind t f).
Proof.
  induction t as [[|a]|n k IH]; cbn; intros f H HF; [exact I| apply HF; exact H|].
  intros rsp. apply IH; [apply H| exact HF].
Qed.

Lemma impl_tall : forall segs {R} (t : itree node (exc R)) (P : R -> Prop) (Q : R -> machine_state -> Prop) ms,
  impl segs (at_node segs) t (epost Q) ms -> tall P t ->
  impl segs (at_node segs) t (epost (fun r ms' => Q r ms' /\ P r)) ms.
Proof.
  intros segs R t. induction t as [[|r]|n k IH]; cbn; intros P Q ms H HP.
  - exact H.
  - eapply evt_mono; [exact H|]. cbn. intros ms' HQ. split; [exact HQ| exact HP].
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH; [apply Hk| apply HP].
Qed.

Section Keeps.
  Context {St B : Type} (f : St -> B).
  Local Notation M := (@StdioAnd5More.Monad.M St).

  Definition keeps {A} (c : M A) : Prop := forall s : St, tall (fun p => f (snd p) = f s) (c s).

  Lemma keeps_ret : forall {A} (a : A), keeps (mret a).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros A a s. reflexivity. Qed.
  Lemma keeps_unr : forall {A}, keeps (munr (A:=A)).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros A s. exact I. Qed.
  Lemma keeps_get : keeps mget.
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros s. reflexivity. Qed.
  Lemma keeps_upd : forall g, (forall s, f (g s) = f s) -> keeps (mupd g).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros g Hg s. cbn. apply Hg. Qed.
  Lemma keeps_sys : forall {A} n (dec : resp -> option A), keeps (msys n dec).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros A n dec s. cbn. intros rsp. destruct (dec rsp); cbn;
    [reflexivity| exact I]. Qed.
  Lemma keeps_bind : forall {A C} (m : M A) (k : A -> M C), keeps m -> (forall a, keeps (k a)) -> keeps (mbind m k).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]).
    intros A C m k Hm Hk s. unfold mbind. eapply tall_ebind; [apply Hm|]. cbn. intros [a s1] E. cbn in E.
    eapply tall_mono; [apply Hk|]. cbn. intros [c s2] E2. cbn in E2 |- *. congruence.
  Qed.
  Lemma keeps_getk : forall {C} (k : St -> M C), (forall s0, keeps (k s0)) -> keeps (mbind mget k).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros C k Hk s. unfold mbind, mget. cbn. apply Hk. Qed.
  Lemma keeps_if : forall {A} (b : bool) (m1 m2 : M A), keeps m1 -> keeps m2 -> keeps (if b then m1 else m2).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros A [|] m1 m2 H1 H2; assumption. Qed.
  Lemma keeps_when : forall (b : bool) (m1 : M unit), keeps m1 -> keeps (mwhen b m1).
  Proof using St B f. ltac2:(PinC.pin_clear [@St; @B; @f]). intros [|] m1 H1; [exact H1| apply keeps_ret]. Qed.
End Keeps.
Arguments keeps {St B} f {A} c.

Ltac keeps_step :=
  first [ apply keeps_ret | apply keeps_unr | apply keeps_sys | apply keeps_get
        | apply keeps_getk | apply keeps_bind | apply keeps_if | apply keeps_when
        | apply keeps_upd; [intros; reflexivity] ].
Ltac keeps_tac :=
  repeat (intros; cbn beta;
          first [ solve [auto]
                | keeps_step
                | lazymatch goal with
                  | |- keeps _ (match ?x with _ => _ end) => destruct x
                  end ]).

Lemma implM_keeps : forall segs {St B A} (f : St -> B) (c : @StdioAnd5More.Monad.M St A) s Q ms,
  implM segs c s Q ms -> keeps f c -> implM segs c s (fun r s' ms' => Q r s' ms' /\ f s' = f s) ms.
Proof.
  intros segs St B A f c s Q ms H K. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact H| apply K]|]. cbn. intros [a s'] ms' [HQ E]. split; [exact HQ| exact E].
Qed.


Definition ps_heap (s : PState) : _ := (ps_m s, ps_brk s, ps_fa s).

Section StdoutKeeps.
  Context {B : Type} (f : PState -> B).
  Hypothesis FSO : forall v s, f (set_so_ps v s) = f s.

  Lemma upd_so_k : forall g, keeps f (upd_so ps_so set_so_ps g).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros g. unfold upd_so. apply keeps_upd. intros s. apply
    FSO. Qed.
  Lemma rd_so_k : keeps f (rd_so (St:=PState) ps_so).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). unfold rd_so. keeps_tac. Qed.
  Lemma stdio_write_loop_k : forall fuel fd iov, keeps f (stdio_write_loop (St:=PState) fuel fd iov).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). induction fuel as [|fuel IH]; intros fd iov; cbn; keeps_tac. Qed.
  Lemma stdio_write_k : forall fd buf s, keeps f (stdio_write (St:=PState) fd buf s).
  Proof using B f. ltac2:(PinC.pin_clear [@B; @f]). intros fd buf s. unfold stdio_write. pose proof stdio_write_loop_k.
    keeps_tac. Qed.
  Lemma stdout_stdio_write_k : forall s, keeps f (stdout_stdio_write ps_so set_so_ps s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_stdio_write. pose proof rd_so_k.
    pose proof upd_so_k. pose proof stdio_write_k. keeps_tac. Qed.
  Lemma stdout_writefn_k : forall s, keeps f (stdout_writefn ps_so set_so_ps s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_writefn. pose proof rd_so_k. pose
    proof upd_so_k. pose proof stdout_stdio_write_k. keeps_tac. Qed.
  Lemma stdout_towrite_k : keeps f (stdout_towrite ps_so set_so_ps).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). unfold stdout_towrite. apply upd_so_k. Qed.
  Lemma stdout_fwritex_k : forall s, keeps f (stdout_fwritex ps_so set_so_ps s).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros s. unfold stdout_fwritex. pose proof rd_so_k. pose
    proof upd_so_k. pose proof stdout_writefn_k. pose proof stdout_towrite_k. keeps_tac. Qed.
  Lemma out_pieces_k : forall ps, keeps f (out_pieces ps_so set_so_ps ps).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). induction ps as [|p ps IH]; cbn; [apply keeps_ret|]. pose
    proof stdout_fwritex_k. keeps_tac. Qed.
  Lemma stdout_vprintf_k : forall ps, keeps f (stdout_vprintf ps_so set_so_ps ps).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros ps. unfold stdout_vprintf. pose proof
    stdout_towrite_k. pose proof out_pieces_k. keeps_tac. Qed.
  Lemma s_emit_k : forall v, keeps f (s_emit ps_so set_so_ps v).
  Proof using B f FSO. ltac2:(PinC.pin_clear [@B; @f; @FSO]). intros v. unfold s_emit. apply stdout_vprintf_k. Qed.
End StdoutKeeps.

Lemma s_emit_heap : forall v, keeps ps_heap (s_emit ps_so set_so_ps v).
Proof. intros v. apply s_emit_k. intros; reflexivity. Qed.
End Keeps.

Module Printf_fmts.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Strings.String
  Stdlib.Strings.Ascii.
Import ITree.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp Printf_model.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Definition FMT_pct_d : list Z := [37; 100; 10; 0].
Definition FMT_usage : list Z := str "usage: %s INPUT" ++ [10; 0].
Definition FMT_too_big : list Z := str "cli: input >= %u bytes, refused" ++ [10; 0].
Definition FMT_cannot_open : list Z := str "cli: cannot open %s" ++ [10; 0].
Definition FMT_read_error : list Z := str "cli: read error on %s" ++ [10; 0].

Example pieces_usage_ex : printf_pieces FMT_usage [PA_s (str "prog")] = Some (pieces_usage (str "prog"), 18).
Proof. vm_compute. reflexivity. Qed.
Example pieces_cannot_open_ex : printf_pieces FMT_cannot_open [PA_s (str "f")] = Some (pieces_cannot_open (str "f"), 19).
Proof. vm_compute. reflexivity. Qed.
Example pieces_read_error_ex : printf_pieces FMT_read_error [PA_s (str "f")] = Some (pieces_read_error (str "f"), 21).
Proof. vm_compute. reflexivity. Qed.
Example pieces_too_big_ex : printf_pieces FMT_too_big [PA_u 67108864] = Some (pieces_too_big, 38).
Proof. vm_compute. reflexivity. Qed.
Example pieces_pct_d_ex1 : printf_pieces FMT_pct_d [PA_i (-2147483648)] = Some (pieces_pct_d (-2147483648), 12).
Proof. vm_compute. reflexivity. Qed.
Example pieces_pct_d_ex2 : printf_pieces FMT_pct_d [PA_i 0] = Some (pieces_pct_d 0, 2).
Proof. vm_compute. reflexivity. Qed.
Example pieces_pct_d_ex3 : printf_pieces FMT_pct_d [PA_i 7] = Some (pieces_pct_d 7, 2).
Proof. vm_compute. reflexivity. Qed.
Example fp_calls_pct_d_ex : fp_calls 4 FMT_pct_d [PA_i 5] = [].
Proof. vm_compute. reflexivity. Qed.
Example pass1_ok_ex : map pass1_ok [FMT_pct_d; FMT_usage; FMT_too_big; FMT_cannot_open; FMT_read_error] = repeat true 5.
Proof. vm_compute. reflexivity. Qed.
End Printf_fmts.

Module Printf_mlib.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim StdioAnd5More.Monad.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Section ImplLaws.
  Variable segs : list Segment.
  Context {node : Type}.
  Variable atn : node -> machine_state -> Prop.

  Local Notation impl := (ITree.impl segs atn).
  Local Notation bind := (ITree.bind node).

  Lemma impl_bind_ext : forall {A B} (t : itree node A) (f g : A -> itree node B) Q ms,
    (forall r ms', impl (f r) Q ms' -> impl (g r) Q ms') ->
    impl (bind t f) Q ms -> impl (bind t g) Q ms.
  Proof using segs node atn. ltac2:(PinC.pin_clear [@segs; @node; @atn]).
    induction t as [r|n k IH]; intros f g Q ms Hfg H; cbn [bind] in *.
    - apply Hfg. exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. eapply IH; [exact Hfg | apply Hk].
  Qed.

  Lemma impl_bind_assoc : forall {A B C} (t : itree node A) (f : A -> itree node B) (g : B -> itree node C) Q ms,
    impl (bind t (fun x => bind (f x) g)) Q ms -> impl (bind (bind t f) g) Q ms.
  Proof using segs node atn. ltac2:(PinC.pin_clear [@segs; @node; @atn]).
    induction t as [r|n k IH]; intros f g Q ms H; cbn [bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
  Qed.

  Lemma impl_bind_assoc_rev : forall {A B C} (t : itree node A) (f : A -> itree node B) (g : B -> itree node C) Q ms,
    impl (bind (bind t f) g) Q ms -> impl (bind t (fun x => bind (f x) g)) Q ms.
  Proof using segs node atn. ltac2:(PinC.pin_clear [@segs; @node; @atn]).
    induction t as [r|n k IH]; intros f g Q ms H; cbn [bind] in *.
    - exact H.
    - cbn in H |- *. eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|].
      intros rsp. apply IH. apply Hk.
  Qed.

  Inductive teq {A} : itree node A -> itree node A -> Prop :=
  | teq_ret : forall r, teq (Ret r) (Ret r)
  | teq_vis : forall n k k', (forall x, teq (k x) (k' x)) -> teq (Vis n k) (Vis n k').

  Lemma impl_teq : forall {A} (t t' : itree node A) Q ms, teq t t' -> impl t Q ms -> impl t' Q ms.
  Proof using segs node atn. ltac2:(PinC.pin_clear [@segs; @node; @atn]).
    intros A t t' Q ms H. revert ms. induction H as [r|n k k' Hk IH]; intros ms Hi; cbn in *.
    - exact Hi.
    - eapply evt_mono; [exact Hi|]. intros ms1 [Hat HK]. split; [exact Hat|]. intros rsp. apply IH. apply HK.
  Qed.
End ImplLaws.

Section MonadLaws.
  Variable segs : list Segment.
  Context {St : Type}.
  Local Notation implM := (StdioAnd5More.Monad.implM segs).
  Local Open Scope mspec_scope.

  Lemma implM_assoc : forall {A B C} (a : M St A) (b : A -> M St B) (k : B -> M St C) s Q ms,
    implM (mbind a (fun x => mbind (b x) k)) s Q ms -> implM (mbind (mbind a b) k) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]).
    intros A B C a b k s Q ms H. unfold StdioAnd5More.Monad.implM, mbind, ebind in *.
    apply impl_bind_assoc.
    eapply impl_bind_ext; [|exact H]. cbn. intros [|[x s1]] ms' Hx; cbn in *.
    - exact Hx.
    - exact Hx.
  Qed.

  Lemma implM_assoc_rev : forall {A B C} (a : M St A) (b : A -> M St B) (k : B -> M St C) s Q ms,
    implM (mbind (mbind a b) k) s Q ms -> implM (mbind a (fun x => mbind (b x) k)) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]).
    intros A B C a b k s Q ms H. unfold StdioAnd5More.Monad.implM, mbind, ebind in *.
    apply impl_bind_assoc_rev in H.
    eapply impl_bind_ext; [|exact H]. cbn. intros [|[x s1]] ms' Hx; cbn in *.
    - exact Hx.
    - exact Hx.
  Qed.

  Lemma implM_ret_l : forall {A B} (v : A) (k : A -> M St B) s Q ms,
    implM (k v) s Q ms -> implM (mbind (mret v) k) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]). intros. exact H. Qed.

  Lemma implM_ret_l_rev : forall {A B} (v : A) (k : A -> M St B) s Q ms,
    implM (mbind (mret v) k) s Q ms -> implM (k v) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]). intros. exact H. Qed.

  Lemma implM_unr_l : forall {A B} (k : A -> M St B) s Q ms, implM (mbind munr k) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]). intros. apply implM_unr. Qed.

  Lemma implM_bind_ext : forall {A B} (a : M St A) (f g : A -> M St B) s Q ms,
    (forall x s' ms', implM (f x) s' Q ms' -> implM (g x) s' Q ms') ->
    implM (mbind a f) s Q ms -> implM (mbind a g) s Q ms.
  Proof using segs St. ltac2:(PinC.pin_clear [@segs; @St]).
    intros A B a f g s Q ms Hfg H. unfold StdioAnd5More.Monad.implM, mbind, ebind in *.
    eapply impl_bind_ext; [|exact H]. intros [|[x s1]] ms' Hx; cbn in *; [exact Hx|].
    apply Hfg. exact Hx.
  Qed.

End MonadLaws.
End Printf_mlib.

Module Printf_pieces.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem MemAnd3More.Exec
  ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
Import Printf_model Printf_mlib Printf_fmts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Lemma impl_post_evt : forall segs {node R} (atn : node -> machine_state -> Prop) (t : itree node R) (Q Q' : R -> machine_state -> Prop) ms,
  ITree.impl segs atn t Q ms -> (forall r ms', Q r ms' -> evt segs (Q' r) ms') -> ITree.impl segs atn t Q' ms.
Proof.
  intros segs node R atn t. induction t as [r|n k IH]; intros Q Q' ms H HQ; cbn in *.
  - eapply evt_cut; [exact H|]. exact (HQ r).
  - eapply evt_mono; [exact H|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. eapply IH; [apply Hk | exact HQ].
Qed.
Lemma implM_post_evt : forall segs {St A} (c : M St A) s (Q Q' : A -> St -> machine_state -> Prop) ms,
  StdioAnd5More.Monad.implM segs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt segs (Q' a s') ms') ->
    StdioAnd5More.Monad.implM segs c s Q' ms.
Proof.
  intros segs St A c s Q Q' ms H HQ. unfold StdioAnd5More.Monad.implM in *. eapply impl_post_evt; [exact H|].
  intros [|[a s']] ms'; cbn; [intros _; apply evt_done; exact I | apply HQ].
Qed.

Section Outs.
  Variable segs : list Segment.
  Context {St : Type}.
  Variable OUT : list Z -> M St unit.
  Variable OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z.
  Local Notation implM := (StdioAnd5More.Monad.implM segs).

  Fixpoint outsk {B} (ps : list (list Z)) (k : M St B) : M St B :=
    match ps with
    | [] => k
    | p :: ps' => OUT p ;;; outsk ps' k
    end.

  Lemma outsk_app : forall {B} ps qs (k : M St B), outsk (ps ++ qs) k = outsk ps (outsk qs k).
  Proof using St OUT. ltac2:(PinC.pin_clear [@St; @OUT]). induction ps as [|p ps IH]; intros qs k; [reflexivity|]. cbn
    [outsk app]. rewrite IH. reflexivity. Qed.

  Lemma outsk_mono : forall {B} ps (k1 k2 : M St B) Q,
    (forall s ms, implM k1 s Q ms -> implM k2 s Q ms) ->
    forall s ms, implM (outsk ps k1) s Q ms -> implM (outsk ps k2) s Q ms.
  Proof using segs St OUT. ltac2:(PinC.pin_clear [@segs; @St; @OUT]).
    induction ps as [|p ps IH]; intros k1 k2 Q HK s ms H; cbn [outsk] in *; [apply HK; exact H|].
    eapply implM_bind_ext; [|exact H]. intros x s' ms' H'. eapply IH; [exact HK | exact H'].
  Qed.

  Lemma mpad_outs : forall {B} c w l fl pp (K : unit -> M St B) s Q ms,
    pad_pieces c w l fl = Some pp ->
    implM (mbind (mpad OUT c w l fl) K) s Q ms -> implM (outsk pp (K tt)) s Q ms.
  Proof using segs St OUT. ltac2:(PinC.pin_clear [@segs; @St; @OUT]).
    intros B c w l fl pp K s Q ms P H. unfold mpad, pad_pieces in *.
    destruct (negb (Z.land fl (Z.lor LEFT_ADJ ZERO_PAD) =? 0) || (w <=? l))%bool.
    - inversion P; subst. cbn [outsk]. apply implM_ret_l_rev in H. exact H.
    - destruct (256 <=? w - l); [discriminate|]. inversion P; subst. cbn [outsk].
      eapply implM_bind_ext; [|exact H]. intros [] s' ms' H'. exact H'.
  Qed.

  Lemma conv_tail_outs : forall {B} cnt fl w p prefix body ps r (K : Z -> M St B) s Q ms,
    tail_pieces cnt fl w p prefix body = Some (ps, r) ->
    implM (mbind (conv_tail OUT cnt fl w p prefix body) K) s Q ms -> implM (outsk ps (K r)) s Q ms.
  Proof using segs St OUT. ltac2:(PinC.pin_clear [@segs; @St; @OUT]).
    intros B cnt fl w p prefix body ps r K s Q ms T H. unfold conv_tail, tail_pieces in *. cbv zeta in T. cbv zeta in H.
    destruct (INT_MAX - zlength prefix <? Z.max p (zlength body)); [discriminate|].
    destruct (INT_MAX - cnt <? Z.max w (zlength prefix + Z.max p (zlength body))); [discriminate|].
    destruct (pad_pieces 32 _ _ fl) as [p1|] eqn:P1; [|discriminate].
    destruct (pad_pieces 48 _ _ (Z.lxor fl ZERO_PAD)) as [p2|] eqn:P2; [|discriminate].
    destruct (pad_pieces 48 _ _ 0) as [p3|] eqn:P3; [|discriminate].
    destruct (pad_pieces 32 _ _ (Z.lxor fl LEFT_ADJ)) as [p4|] eqn:P4; [|discriminate].
    inversion T; subst. clear T.
    match goal with |- implM (outsk ?L (K ?rr)) _ _ _ =>
      replace (outsk L (K rr)) with (outsk p1 (OUT prefix ;;; outsk p2 (outsk p3 (OUT body ;;; outsk p4 (K rr)))))
        by (rewrite ?outsk_app; cbn [outsk]; rewrite ?outsk_app; cbn [outsk]; reflexivity) end.
    apply implM_assoc_rev in H. apply (mpad_outs _ _ _ _ _ _ _ _ _ P1) in H. cbv beta in H.
    eapply outsk_mono; [|exact H]. clear H. cbv beta. intros s1 ms1 H.
    apply implM_assoc_rev in H. eapply implM_bind_ext; [|exact H]. clear H. cbv beta. intros x2 s2 ms2 H.
    apply implM_assoc_rev in H. apply (mpad_outs _ _ _ _ _ _ _ _ _ P2) in H. cbv beta in H.
    eapply outsk_mono; [|exact H]. clear H. cbv beta. intros s3 ms3 H.
    apply implM_assoc_rev in H. apply (mpad_outs _ _ _ _ _ _ _ _ _ P3) in H. cbv beta in H.
    eapply outsk_mono; [|exact H]. clear H. cbv beta. intros s4 ms4 H.
    apply implM_assoc_rev in H. eapply implM_bind_ext; [|exact H]. clear H. cbv beta. intros x5 s5 ms5 H.
    apply implM_assoc_rev in H. apply (mpad_outs _ _ _ _ _ _ _ _ _ P4) in H. cbv beta in H.
    eapply outsk_mono; [|exact H]. clear H. cbv beta. intros s6 ms6 H.
    apply implM_ret_l_rev in H. exact H.
  Qed.

  Lemma conv_int_outs : forall {B} cnt fl w p xp argi prefix body ps r (K : Z -> M St B) s Q ms,
    int_pieces cnt fl w p xp argi prefix body = Some (ps, r) ->
    implM (mbind (conv_int OUT cnt fl w p xp argi prefix body) K) s Q ms -> implM (outsk ps (K r)) s Q ms.
  Proof using segs St OUT. ltac2:(PinC.pin_clear [@segs; @St; @OUT]).
    intros B cnt fl w p xp argi prefix body ps r K s Q ms T H. unfold conv_int, int_pieces in *.
    destruct (xp && (p <? 0))%bool; [discriminate|]. cbv zeta in T. cbv zeta in H.
    destruct ((argi =? 0) && (p =? 0))%bool; eapply conv_tail_outs; eassumption.
  Qed.

  Lemma conv_outs : forall {B} cnt d a ps r (K : Z -> M St B) s Q ms,
    conv_pieces cnt d a = Some (ps, r) ->
    implM (mbind (conv OUT OUTFP cnt d a) K) s Q ms -> implM (outsk ps (K r)) s Q ms.
  Proof using segs St OUT OUTFP. ltac2:(PinC.pin_clear [@segs; @St; @OUT; @OUTFP]).
    intros B cnt d a ps r K s Q ms T H. unfold conv, conv_pieces in *. cbv zeta in T. cbv zeta in H.
    destruct a as [str|i|u|dd].
    - destruct (negb (d_ty d =? T_PTR)); [discriminate|].
      destruct ((d_p d <? 0) && (INT_MAX <=? zlength str))%bool; [discriminate|].
      eapply conv_tail_outs; eassumption.
    - destruct (negb (d_ty d =? T_INT)); [discriminate|].
      destruct (INTMAX_MAX <? i mod 2 ^ 64);
        [|destruct (negb (Z.land _ MARK_POS =? 0)); [|destruct (negb (Z.land _ PAD_POS =? 0))]];
        eapply conv_int_outs; eassumption.
    - destruct (negb (d_ty d =? T_UINT)); [discriminate|].
      destruct (d_t d =? 117); eapply conv_int_outs; eassumption.
    - discriminate.
  Qed.

  Lemma printf_loop_outs : forall {B} fuel s args cnt ps r (k : Z -> M St B) st Q ms,
    printf_pieces_loop fuel s args cnt = Some (ps, r) ->
    implM (mbind (printf_loop OUT OUTFP fuel s args cnt) k) st Q ms -> implM (outsk ps (k r)) st Q ms.
  Proof using segs St OUT OUTFP. ltac2:(PinC.pin_clear [@segs; @St; @OUT; @OUTFP]).
    induction fuel as [|fuel IH]; intros s args cnt ps r k st Q ms P H; [discriminate|].
    cbn [printf_pieces_loop] in P. cbn [printf_loop] in H.
    destruct s as [|c s1]; [discriminate|].
    destruct (c =? 0). { inversion P; subst. cbn [outsk]. apply implM_ret_l_rev in H. exact H. }
    cbv zeta in P. cbv zeta in H. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
    destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
    destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
    destruct (0 <? zlength lit).
    - destruct (INT_MAX - cnt <? zlength lit); [discriminate|].
      destruct (printf_pieces_loop fuel (c1 :: s2) args (cnt + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
      inversion P; subst. clear P. cbn [outsk].
      apply implM_assoc_rev in H. eapply implM_bind_ext; [|exact H]. cbv beta. intros x s' ms' H'.
      eapply IH; [exact R | exact H'].
    - destruct (parse_dir s2) as [[d s3]|]; [|discriminate]. destruct args as [|a args']; [discriminate|].
      destruct (conv_pieces cnt d a) as [[ps1 cnt']|] eqn:C; [|discriminate].
      destruct (printf_pieces_loop fuel s3 args' cnt') as [[ps2 r2]|] eqn:R; [|discriminate].
      inversion P; subst. clear P.
      match goal with |- implM (outsk ?L (k ?rr)) _ _ _ =>
        replace (outsk L (k rr)) with (outsk [[]] (outsk ps1 (outsk ps2 (k rr)))) by (rewrite <- !outsk_app; reflexivity) end.
      cbn [outsk].
      apply implM_assoc_rev in H. eapply implM_bind_ext; [|exact H]. cbv beta. intros x s' ms' H'.
      apply implM_assoc_rev in H'. apply (conv_outs _ _ _ _ _ _ _ _ _ C) in H'.
      eapply outsk_mono; [|exact H']. cbv beta. intros s'' ms'' H''. eapply IH; [exact R | exact H''].
  Qed.

  Theorem printf_model_outs : forall {B} fmt args ps r (k : Z -> M St B) st Q ms,
    printf_pieces fmt args = Some (ps, r) ->
    implM (mbind (printf_model OUT OUTFP fmt args) k) st Q ms -> implM (outsk ps (k r)) st Q ms.
  Proof using segs St OUT OUTFP. ltac2:(PinC.pin_clear [@segs; @St; @OUT; @OUTFP]). intros B fmt args ps r k st Q ms P
    H. eapply printf_loop_outs; [exact P | exact H]. Qed.
End Outs.

Lemma zlength_nonneg' : forall {A} (l : list A), 0 <= zlength l.
Proof. intros. unfold zlength. lia. Qed.

Lemma conv_pieces_s : forall cnt s, 0 <= cnt -> zlength s < INT_MAX - cnt ->
  conv_pieces cnt {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 115; d_ty := T_PTR |} (PA_s s)
  = Some ([[]; s], cnt + zlength s).
Proof.
  intros cnt s Hc Hs. pose proof (zlength_nonneg' s) as H0.
  unfold conv_pieces. cbn [d_fl d_w d_p d_xp d_t d_ty]. cbv beta iota zeta delta [Z.eqb Z.land LEFT_ADJ negb T_PTR Pos.eqb andb Z.ltb Z.compare].
  replace (INT_MAX <=? zlength s) with false by (symmetry; apply Z.leb_gt; lia).
  unfold tail_pieces. cbv zeta. rewrite firstn_all2 by (unfold zlength; lia).
  change (zlength (@nil Z)) with 0.
  replace (Z.max (zlength s) (zlength s)) with (zlength s) by lia.
  replace (INT_MAX - 0 <? zlength s) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (Z.max 0 (0 + zlength s)) with (zlength s) by lia.
  replace (INT_MAX - cnt <? zlength s) with false by (symmetry; apply Z.ltb_ge; lia).
  unfold pad_pieces.
  replace (zlength s <=? 0 + zlength s) with true by (symmetry; apply Z.leb_le; lia).
  rewrite Z.leb_refl. cbn [orb negb Z.land Z.lxor Z.lor Z.eqb Z.lnot ZERO_PAD LEFT_ADJ].
  reflexivity.
Qed.

Lemma ppl_unfold : forall fuel s args cnt,
  printf_pieces_loop (S fuel) s args cnt =
    match s with
    | [] => None
    | c :: _ =>
      if c =? 0 then Some ([], cnt) else
      let lit := lit_run s in
      let l := zlength lit in
      let s1 := skipn (Datatypes.length lit) s in
      match s1 with
      | [] => None
      | c1 :: s2 =>
        if (c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end then None
        else if 0 <? l then
          (if INT_MAX - cnt <? l then None
           else match printf_pieces_loop fuel s1 args (cnt + l) with Some (ps, r) => Some (lit :: ps, r) | None => None end)
        else
          match parse_dir s2, args with
          | Some (d, s3), a :: args' =>
              match conv_pieces cnt d a with
              | Some (ps1, cnt') =>
                  match printf_pieces_loop fuel s3 args' cnt' with Some (ps, r) => Some ([] :: ps1 ++ ps, r) | None => None end
              | None => None
              end
          | _, _ => None
          end
      end
    end.
Proof. reflexivity. Qed.

Lemma ppl_noargs_shift_gen : forall fuel s c0 ps r,
  printf_pieces_loop fuel s [] c0 = Some (ps, r) ->
  c0 <= r /\ (forall k, 0 <= k -> r + k <= INT_MAX -> printf_pieces_loop fuel s [] (c0 + k) = Some (ps, r + k)).
Proof.
  induction fuel as [|fuel IH]; intros s c0 ps r P; [discriminate|].
  rewrite ppl_unfold in P. setoid_rewrite ppl_unfold.
  destruct s as [|c s1]; [discriminate|].
  destruct (c =? 0). { inversion P; subst. split; [lia|]. intros k _ _. reflexivity. }
  cbv zeta in P. cbv zeta. remember (lit_run (c :: s1)) as lit eqn:Hlit. clear Hlit.
  destruct (skipn (Datatypes.length lit) (c :: s1)) as [|c1 s2]; [discriminate|].
  destruct ((c1 =? 37) && match s2 with [] => true | c2 :: _ => c2 =? 37 end)%bool; [discriminate|].
  pose proof (zlength_nonneg' lit).
  destruct (0 <? zlength lit).
  - destruct (Z.ltb_spec (INT_MAX - c0) (zlength lit)); [discriminate|].
    destruct (printf_pieces_loop fuel (c1 :: s2) [] (c0 + zlength lit)) as [[ps' r']|] eqn:R; [|discriminate].
    inversion P; subst. clear P. destruct (IH _ _ _ _ R) as [LE SH].
    split; [lia|]. intros k Hk Hr.
    replace (INT_MAX - (c0 + k) <? zlength lit) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (c0 + k + zlength lit) with (c0 + zlength lit + k) by lia. rewrite (SH k Hk Hr). reflexivity.
  - destruct (parse_dir s2) as [[d s3]|]; discriminate.
Qed.

Lemma ppl_noargs_shift : forall fuel s cnt ps r,
  printf_pieces_loop fuel s [] 0 = Some (ps, r) -> 0 <= cnt -> cnt + r <= INT_MAX ->
  printf_pieces_loop fuel s [] cnt = Some (ps, cnt + r).
Proof.
  intros fuel s cnt ps r P Hc Hr. destruct (ppl_noargs_shift_gen _ _ _ _ _ P) as [_ SH].
  rewrite <- (Z.add_0_l cnt). rewrite (SH cnt Hc ltac:(lia)). f_equal. f_equal. lia.
Qed.

Ltac ppl_step := rewrite ppl_unfold; match goal with |- ?l = _ => let l' := eval cbv -[printf_pieces_loop conv_pieces] in l in change l with l' end.

Lemma printf_pieces_usage : forall s, zlength s < INT_MAX - 256 ->
  printf_pieces FMT_usage [PA_s s] = Some (pieces_usage s, 14 + zlength s).
Proof.
  intros s Hs. pose proof (zlength_nonneg' s) as H0. unfold printf_pieces.
  change (Datatypes.length FMT_usage) with 17%nat.
  ppl_step. ppl_step. change Printf_model.T_PTR with T_PTR. rewrite conv_pieces_s by lia.
  rewrite (ppl_noargs_shift 15 [32; 73; 78; 80; 85; 84; 10; 0] (7 + zlength s) [[32; 73; 78; 80; 85; 84; 10]] 7 ltac:(vm_compute; reflexivity)) by lia.
  unfold pieces_usage. cbv -[zlength Z.add]. do 2 f_equal; try lia.
Qed.

Lemma printf_pieces_cannot_open : forall s, zlength s < INT_MAX - 256 ->
  printf_pieces FMT_cannot_open [PA_s s] = Some (pieces_cannot_open s, 18 + zlength s).
Proof.
  intros s Hs. pose proof (zlength_nonneg' s) as H0. unfold printf_pieces.
  change (Datatypes.length FMT_cannot_open) with 21%nat.
  ppl_step. ppl_step. change Printf_model.T_PTR with T_PTR. rewrite conv_pieces_s by lia.
  rewrite (ppl_noargs_shift 19 [10; 0] (17 + zlength s) [[10]] 1 ltac:(vm_compute; reflexivity)) by lia.
  unfold pieces_cannot_open. cbv -[zlength Z.add]. do 2 f_equal; try lia.
Qed.

Lemma printf_pieces_read_error : forall s, zlength s < INT_MAX - 256 ->
  printf_pieces FMT_read_error [PA_s s] = Some (pieces_read_error s, 20 + zlength s).
Proof.
  intros s Hs. pose proof (zlength_nonneg' s) as H0. unfold printf_pieces.
  change (Datatypes.length FMT_read_error) with 23%nat.
  ppl_step. ppl_step. change Printf_model.T_PTR with T_PTR. rewrite conv_pieces_s by lia.
  rewrite (ppl_noargs_shift 21 [10; 0] (19 + zlength s) [[10]] 1 ltac:(vm_compute; reflexivity)) by lia.
  unfold pieces_read_error. cbv -[zlength Z.add]. do 2 f_equal; try lia.
Qed.

Lemma printf_pieces_too_big : printf_pieces FMT_too_big [PA_u 67108864] = Some (pieces_too_big, 38).
Proof. vm_compute. reflexivity. Qed.

Lemma digits_aux_length : forall fuel b dig x acc, (length (Printf_model.digits_aux fuel b dig x acc) <= fuel + length acc)%nat.
Proof. induction fuel as [|fuel IH]; intros; cbn [Printf_model.digits_aux]; [lia|]. destruct (x =? 0); [cbn; lia|]. specialize (IH b dig (x / b) (dig (x mod b) :: acc)). cbn [length] in IH. lia. Qed.
Lemma digits_aux_length_ge : forall fuel b dig x acc, (length acc <= length (Printf_model.digits_aux fuel b dig x acc))%nat.
Proof. induction fuel as [|fuel IH]; intros; cbn [Printf_model.digits_aux]; [lia|]. destruct (x =? 0); [lia|]. specialize (IH b dig (x / b) (dig (x mod b) :: acc)). cbn [length] in IH. lia. Qed.
Lemma dec_digits_length : forall x, zlength (dec_digits x) <= 20.
Proof. intros x. unfold zlength, dec_digits. pose proof (digits_aux_length 20 10 (fun v => 48 + v) x []) as H. cbn [length Nat.add] in H. lia. Qed.
Lemma digits_aux_unfold : forall f b dig x acc,
  Printf_model.digits_aux (S f) b dig x acc = if x =? 0 then acc else Printf_model.digits_aux f b dig (x / b) (dig (x mod b) :: acc).
Proof. reflexivity. Qed.
Lemma dec_digits_pos : forall x, 0 < x -> 1 <= zlength (dec_digits x).
Proof.
  intros x Hx. unfold zlength, dec_digits. change 20%nat with (S 19). rewrite digits_aux_unfold.
  replace (x =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (digits_aux_length_ge 19 10 (fun v => 48 + v) (x / 10) [48 + x mod 10]) as H. cbn [length] in H. lia.
Qed.
Lemma dec_digits_fmt_u : forall x, dec_digits x = fmt_u x.
Proof.
  intros x. unfold dec_digits, fmt_u.
  assert (G : forall fuel y acc, Printf_model.digits_aux fuel 10 (fun v => 48 + v) y acc =
    StdioAnd5More.Stdio.digits_aux fuel y acc).
  { induction fuel as [|fuel IH]; intros; cbn [Printf_model.digits_aux StdioAnd5More.Stdio.digits_aux]; [reflexivity|].
    destruct (y =? 0); [reflexivity|]. apply IH. }
  apply G.
Qed.

Definition pct_d_conv_pieces (v : Z) : list (list Z) :=
  if v =? 0 then [[]; [48]; []] else if v <? 0 then [[45]; dec_digits (- v)] else [[]; dec_digits v].
Definition pct_d_conv_len (v : Z) : Z :=
  if v =? 0 then 1 else if v <? 0 then 1 + zlength (dec_digits (- v)) else zlength (dec_digits v).

Lemma tail_pieces_plain : forall cnt p prefix body,
  0 <= cnt -> zlength prefix <= 2 -> zlength body <= 20 -> -1 <= p <= 21 -> cnt + 24 <= INT_MAX ->
  tail_pieces cnt 0 0 p prefix body =
    Some ([prefix] ++ (if Z.max p (zlength body) <=? zlength body then [] else [zrepeat 48 (Z.max p (zlength body) - zlength body)]) ++ [body],
          cnt + (zlength prefix + Z.max p (zlength body))).
Proof.
  intros cnt p prefix body Hc Hpl Hn Hp Hi.
  pose proof (zlength_nonneg' prefix) as P0. pose proof (zlength_nonneg' body) as B0.
  unfold tail_pieces. cbv zeta.
  replace (INT_MAX - zlength prefix <? Z.max p (zlength body)) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; lia).
  replace (Z.max 0 (zlength prefix + Z.max p (zlength body))) with (zlength prefix + Z.max p (zlength body)) by lia.
  match goal with |- context [if ?c then None else _] => replace c with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX in *; lia) end.
  unfold pad_pieces. rewrite !Z.leb_refl. cbn [Z.land Z.lxor Z.lor LEFT_ADJ ZERO_PAD Z.eqb negb orb].
  destruct (Z.leb_spec0 (Z.max p (zlength body)) (zlength body)) as [LE|GT].
  - cbn [app]. reflexivity.
  - replace (256 <=? Z.max p (zlength body) - zlength body) with false by (symmetry; apply Z.leb_gt; lia). cbn [app]. reflexivity.
Qed.

Lemma conv_pieces_d : forall cnt v, 0 <= cnt -> cnt + 24 <= INT_MAX -> -2^31 <= v < 2^31 ->
  conv_pieces cnt {| d_fl := 0; d_w := 0; d_p := -1; d_xp := false; d_t := 100; d_ty := T_INT |} (PA_i v)
  = Some (pct_d_conv_pieces v, cnt + pct_d_conv_len v).
Proof.
  intros cnt v Hc Hi Hv.
  unfold conv_pieces, pct_d_conv_pieces, pct_d_conv_len, int_pieces.
  destruct (Z.eq_dec v 0) as [->|NZ].
  - cbv -[tail_pieces].
    rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
    change (zlength (@nil Z)) with 0. cbn. reflexivity.
  - destruct (Z.lt_ge_cases v 0) as [NEG|POS].
    + replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      assert (M1 : v mod 2^64 = v + 2^64) by (Z.div_mod_to_equations; nia).
      rewrite M1.
      replace (9223372036854775807 <? v + 2^64) with true by (symmetry; apply Z.ltb_lt; lia).
      replace ((- (v + 2^64)) mod 2^64) with (- v) by (Z.div_mod_to_equations; nia).
      replace (- v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv iota.
      pose proof (dec_digits_pos (- v) ltac:(lia)) as DP. pose proof (dec_digits_length (- v)) as DL.
      rewrite Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength [45]) with 1; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits (- v)))) (zlength (dec_digits (- v)))) with (zlength (dec_digits (- v))) by lia.
      rewrite Z.leb_refl. change (zlength [45]) with 1. cbn [app]. reflexivity.
    + replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      cbv -[tail_pieces dec_digits Z.modulo Z.ltb Z.opp Z.pow zlength Z.add Z.max Z.eqb].
      change (10 =? 10) with true. change (0 =? 0) with true. cbv iota.
      rewrite (Z.mod_small v (2^64)) by lia.
      replace (9223372036854775807 <? v) with false by (symmetry; apply Z.ltb_ge; lia).
      change (0 =? 0) with true. cbv beta iota zeta.
      replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbv beta iota zeta.
      pose proof (dec_digits_pos v ltac:(lia)) as DP. pose proof (dec_digits_length v) as DL.
      rewrite ?Z.add_0_r.
      rewrite tail_pieces_plain by (try change (zlength (@nil Z)) with 0; lia).
      replace (Z.max (Z.max (-1) (zlength (dec_digits v))) (zlength (dec_digits v))) with (zlength (dec_digits v)) by lia.
      rewrite Z.leb_refl. change (zlength (@nil Z)) with 0. cbn [app]. rewrite ?Z.add_0_l. reflexivity.
Qed.

Definition pct_d_len (v : Z) : Z := pct_d_conv_len v + 1.

Lemma printf_pieces_pct_d : forall v, -2^31 <= v < 2^31 ->
  printf_pieces FMT_pct_d [PA_i v] = Some (pieces_pct_d v, pct_d_len v).
Proof.
  intros v Hv. unfold printf_pieces.
  change (Datatypes.length FMT_pct_d) with 4%nat.
  ppl_step. change 10 with T_INT at 1. fold (@app (list Z)).
  pose proof (zlength_nonneg' (dec_digits v)). pose proof (zlength_nonneg' (dec_digits (- v))).
  pose proof (dec_digits_length v). pose proof (dec_digits_length (- v)).
  rewrite conv_pieces_d by (unfold INT_MAX; lia).
  rewrite (ppl_noargs_shift 3 [10; 0] (0 + pct_d_conv_len v) [[10]] 1 ltac:(vm_compute; reflexivity))
    by (unfold pct_d_conv_len, INT_MAX; destruct (v =? 0); [lia|]; destruct (v <? 0); lia).
  unfold pieces_pct_d, pct_d_conv_pieces, pct_d_len, pct_d_conv_len.
  rewrite <- ?dec_digits_fmt_u.
  destruct (v =? 0); [cbn; reflexivity|]. destruct (v <? 0); cbn -[zlength Z.add dec_digits]; do 2 f_equal; lia.
Qed.
End Printf_pieces.

Module StrnlenRange.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase.
Import StrFun.
Import ListNotations.
Open Scope Z_scope.

Definition strnlen_rl (n : Z) (buf : list byte) : Z :=
  match find_byte 0 (firstn (Z.to_nat n) buf) with Some j => Z.of_nat j + 1 | None => n end.

Lemma strnlen_rl_res : forall n buf, 0 <= n -> strnlen_rl n buf = Z.min (strnlen_res n buf + 1) n.
Proof.
  intros n buf Hn. unfold strnlen_rl, strnlen_res.
  destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
  pose proof (find_byte_Some _ _ _ E) as [Hj _]. rewrite length_firstn in Hj. lia.
Qed.

Lemma strnlen_rl_cstr : forall n (str slack : list byte), ~ In (Z_to_bv 8 0) str -> 0 <= n ->
  strnlen_rl n (str ++ Z_to_bv 8 0 :: slack) = Z.min (Z.of_nat (length str) + 1) n.
Proof.
  intros n str slack NONUL Hn. unfold strnlen_rl. destruct (Z.lt_ge_cases (Z.of_nat (length str)) n).
  - rewrite (find_byte_cstr 0 n str slack NONUL) by lia. lia.
  - rewrite (find_byte_cstr_short 0 n str slack NONUL) by lia. lia.
Qed.
End StrnlenRange.
