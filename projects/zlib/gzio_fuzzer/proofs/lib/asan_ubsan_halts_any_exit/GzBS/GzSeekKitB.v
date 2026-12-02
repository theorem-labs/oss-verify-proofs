(* SPDX-License-Identifier: MIT *)
(** * GzBS.GzSeekKitB — gzseek64's model pieces, image-free

    zlib 1.4: gzseek64 computes the absolute position (a
    pending skip counts only before [past]), runs the range tests (madler/zlib PR #1361's forms), and stores what is
    left of the way as skip through [set_skip14] (the ghost seek follows; no separate clearing of seek).  The 1.3.1
    pieces [sk_body] / [sk_rest] / [sk_pre] / [sk_k] / [sk_body_eq] / [sk_tg] and the [sk_seek0_*] facts described the
    1.3.1 function and are gone.
    - gzseek64's model step by step under [implMA], each from the refinement of its result's pure return:
      [skm_range] / [skm_range3] (-1 from a range test), [skm_wb] / [skm_wf] (writing: backward -1, forward all of
      it pending), [skm_rf] (reading forward: drain, the rest pending), [skm_rb] with [skm_rb_k] (reading backward:
      gzrewind_st first);
    - the handle after the drain ([sk_dr], [sk_n]) and after the skip store: fields ([sk_fields14],
      [sk_dr_fields]), [api_ok] ([sk_api14], [sk_dr_api]), [gz_step] ([sk_step14], [sk_step_dr], [sk_step_mono]),
      [gz_ok] ([sk_ok_w14], [sk_ok_r14], [sk_ok_dr]); word tests ([sk_lts0], [sk_eqb_m1], [sk_wz_signed0]).
    - [implMA_bind_ret_inv]: a refinement of [c] followed by a pure return is one of [c] with the return in the post
      (plain's [implM_bind_ret_inv] under [implMA]): gzseek64's model calls [gzrewind_st], gzrewind's contract
      speaks of [gzrewind (Some g)]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Frame Exec ITree Nodes RzCPS ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRel GzContracts.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzA Require Import ImplMA. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.GzB Require Import GzContractsB KitB WalkB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** ** A pure return after a refinement *)

Section TpathInv.
Variable nd : Type.
Variable ndstep : nd -> Model -> resp -> Model -> list event -> Prop.

Lemma tpath_ebind_inv : forall {X Y} (t : itree nd (exc X)) (f : X -> itree nd (exc Y)) mo tr r mo2,
  tpath ndstep (ebind t f) mo tr r mo2 ->
  (exists tr1 x mo1 tr2, tpath ndstep t mo tr1 (Ok x) mo1 /\ tpath ndstep (f x) mo1 tr2 r mo2 /\ tr = tr1 ++ tr2)
  \/ (r = Unr /\ tpath ndstep t mo tr Unr mo2).
Proof.
  intros X Y t f. induction t as [r0|n k IH|k IH]; intros mo tr r mo2 H.
  - destruct r0 as [|x].
    + right. unfold ebind in H. cbn in H. destruct H as (E1 & E2 & E3). subst. cbn. repeat split.
    + left. unfold ebind in H. cbn in H. exists [], x, mo, tr. split; [cbn; repeat split|]. split; [exact H| reflexivity].
  - unfold ebind in H. cbn [bind tpath] in H. destruct H as (rsp & m1 & evs & tr' & Hst & Hp & ->).
    destruct (IH rsp m1 tr' r mo2 Hp) as [(tr1 & x & mo1 & tr2 & Hp1 & Hp2 & ->)|(Er & Hp1)].
    + left. exists (evs ++ tr1), x, mo1, tr2. split; [cbn; exists rsp, m1, evs, tr1; repeat split; assumption|].
      split; [exact Hp2| apply app_assoc].
    + right. split; [exact Er|]. cbn. exists rsp, m1, evs, tr'. repeat split; assumption.
  - unfold ebind in H. cbn [bind tpath] in H. destruct H as (bs & Hp).
    destruct (IH bs mo tr r mo2 Hp) as [(tr1 & x & mo1 & tr2 & Hp1 & Hp2 & ->)|(Er & Hp1)].
    + left. exists tr1, x, mo1, tr2. split; [cbn; exists bs; exact Hp1|]. split; [exact Hp2| reflexivity].
    + right. split; [exact Er|]. cbn. exists bs. exact Hp1.
Qed.

End TpathInv.

Section BindRet.
Variable segs : list Segment.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Variable obs : Model -> Model -> Prop.
Context {St : Type}.

Lemma implMA_bind_ret_inv : forall {A B : Type} (c : @M St A) (f : A -> @M St B) (h : A -> B) s Q cf,
  (forall a s', f a s' = Ret (Ok (h a, s'))) ->
  implMA segs node nstep obs (mbind c f) s Q cf -> implMA segs node nstep obs c s (fun a => Q (h a)) cf.
Proof.
  intros A B c f h s Q cf Hf H [Hu Hpf].
  assert (Hu' : unr_free node nstep (mbind c f s) (cfg_model cf)).
  { intros tr mo' Hp. unfold mbind in Hp.
    destruct (tpath_ebind_inv node nstep _ _ _ _ _ _ Hp) as [(tr1 & x & mo1 & tr2 & Hp1 & Hp2 & _)|(_ & Hp1)].
    - rewrite Hf in Hp2. cbn in Hp2. destruct Hp2 as (E & _ & _). discriminate E.
    - exact (Hu tr mo' Hp1). }
  assert (Hpf' : prog_free node nstep (mbind c f s) (cfg_model cf)).
  { unfold mbind. cbv beta. apply (prog_free_ebind_intro node nstep); [exact Hpf|].
    intros tr x mo1 _. cbv beta. rewrite Hf. exact I. }
  eapply cps_conseq; [exact (H (conj Hu' Hpf'))| intros c0 E; exact E|].
  intros c' (b & s' & mo1 & Hp & Ho & Hq). unfold mbind in Hp.
  destruct (tpath_ebind_inv node nstep _ _ _ _ _ _ Hp) as [(tr1 & x & mo2 & tr2 & Hp1 & Hp2 & Etr)|(E & _)]; [| discriminate E].
  rewrite Hf in Hp2. cbn in Hp2. destruct Hp2 as (Er & Emo & Etr2). subst mo2 tr2.
  rewrite app_nil_r in Etr. subst tr1. injection Er as Eb Es. subst b s'.
  exists (fst x), (snd x), mo1. split; [destruct x; exact Hp1|]. split; [exact Ho| exact Hq].
Qed.

End BindRet.

(** ** gzseek64 at zlib 1.4 (GzP.GzSeekP's 1.4 kit, image-free; its [skm_*] under implMA) *)

Section SeekModel.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Variable addr : ptr -> Z.
Variable nstep : node -> Model -> resp -> Model -> list event -> Prop.
Hypothesis Hnobs : forall n mo1 mo2 rsp mo1' evs, obsF mo1 mo2 -> nstep n mo1 rsp mo1' evs ->
  exists mo2', nstep n mo2 rsp mo2' evs /\ obsF mo1' mo2'.

Local Notation implMA := (implMA bsegs node nstep obsF).

Lemma skm_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q c,
  implMA x s (fun a s' c' => implMA (f a) s' Q c') c -> implMA (gbind gops x f) s Q c.
Proof. intros A B x f s Q c H. rewrite gbind_mbind. exact (implMA_bindK nstep Hnobs x f s Q c H). Qed.

Lemma skm_gret : forall {A} (a : A) s Q c, Q a s c -> implMA (gret gops a) s Q c.
Proof. intros A a s Q c H. rewrite gret_mret. exact (implMA_retF nstep a s Q c H). Qed.

(** 1.4: a store of skip (the ghost seek follows) changes only skip among the fields. *)
Lemma sk_fields14 : forall (gc : G) o inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr gc inp outp nxt start skip ni no how eof past rst ao ->
  gz_fields addr (set_skip14 o gc) inp outp nxt start o ni no how eof past rst ao.
Proof.
  intros gc o inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8).
  unfold gz_fields, out_live, comp_live in *. cbn [set_skip14 set_skip set_seek g_size g_in g_out g_mode g_direct g_x
    g_start g_how g_eof g_past g_reset g_seek g_skip g_strm].
  refine (conj F1 (conj F2 (conj F3 (conj F4 (conj F5 (conj eq_refl (conj F7 F8))))))).
Qed.

(** What a reading seek of [o] takes from out, and the handle after it. *)
Definition sk_n (gc : G) (o : Z) : Z := if x_have (g_x gc) >? o then o else x_have (g_x gc).
Definition sk_dr (gc : G) (o : Z) : G :=
  set_pos (x_pos (g_x gc) + sk_n gc o) (set_xnext (x_next (g_x gc) + sk_n gc o) (set_have (x_have (g_x gc) - sk_n gc o) gc)).

Lemma sk_n_range : forall gc o, 0 <= o -> 0 <= x_have (g_x gc) -> 0 <= sk_n gc o <= o /\ sk_n gc o <= x_have (g_x gc).
Proof. intros gc o Ho Hh. unfold sk_n. destruct (Z.gtb_spec (x_have (g_x gc)) o); lia. Qed.

Lemma sk_dr_fields : forall (gc : G) o inp outp nxt start skip ni no how eof past rst ao,
  gz_fields addr gc inp outp nxt start skip ni no how eof past rst ao -> g_mode gc = GZ_READ -> 0 <= o ->
  0 <= x_have (g_x gc) ->
  gz_fields addr (sk_dr gc o) inp outp (nxt + sk_n gc o) start skip ni no how eof past rst ao.
Proof.
  intros gc o inp outp nxt start skip ni no how eof past rst ao (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8) Hm Ho Hh.
  pose proof (sk_n_range gc o Ho Hh) as Hn.
  unfold gz_fields, out_live, comp_live, sk_dr in *. cbn [set_pos set_xnext set_have set_x g_size g_in g_out g_mode
    g_direct g_x g_start g_how g_eof g_past g_reset g_seek g_skip g_strm x_have x_next x_pos] in *.
  refine (conj F1 (conj F2 (conj _ (conj F4 (conj F5 (conj F6 (conj F7 F8))))))).
  intros Hol Hrd. assert (Hnz : x_have (g_x gc) <> 0) by (specialize (Hrd Hm); lia).
  rewrite (F3 Hol (fun _ => Hnz)). lia.
Qed.

(** 1.4's results: a skip store (the ghost seek follows) after an optional drain. *)
Lemma sk_api14 : forall (gc : G) o, api_ok (Some gc) -> api_ok (Some (set_skip14 o gc)).
Proof. intros gc o H g0 E. injection E as <-. exact (H gc eq_refl). Qed.

Lemma sk_dr_api : forall (gc : G) o, api_ok (Some gc) -> g_mode gc = GZ_READ -> 0 <= o -> 0 <= x_have (g_x gc) ->
  api_ok (Some (sk_dr gc o)).
Proof.
  intros gc o H Hrd Ho Hh g0 E. injection E as <-. pose proof (sk_n_range gc o Ho Hh) as Hn.
  destruct (H gc eq_refl) as (Hsrc & Hwr & Her).
  split; [exact Hsrc|].
  split; [unfold wr_api, sk_dr; cbn [set_pos set_xnext set_have set_x g_mode]; intros Hm; exfalso; rewrite Hrd in Hm;
          unfold GZ_READ, GZ_WRITE in Hm; lia|].
  intros _. destruct (Her Hrd) as (R1 & R2 & R3 & R4 & R5 & Rrest).
  refine (conj R1 (conj R2 (conj R3 (conj R4 (conj _ Rrest))))).
  unfold sk_dr. cbn [set_pos set_xnext set_have set_x g_x x_have x_next g_size].
  intros Hh'. assert (Hnz : x_have (g_x gc) <> 0) by lia. specialize (R5 Hnz). lia.
Qed.

Lemma sk_step14 : forall (g gc : G) o k, g_mode gc = g_mode g -> g_fd gc = g_fd g -> 0 <= o ->
  x_pos (g_x gc) + o <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x gc) ->
  gz_step (Some g) (Some (set_skip14 o gc)) k.
Proof.
  intros g gc o k Emd Efd Ho Hu Hl. split; [intros E; discriminate E|].
  intros g0 g0' E1 E2. injection E1 as <-. injection E2 as <-.
  unfold gz_used. cbn [set_skip14 set_skip set_seek g_x g_seek g_skip g_mode g_fd].
  rewrite Emd, Efd. split; [reflexivity|]. split; [reflexivity|].
  destruct (Z.eqb_spec o 0) as [E|E]; cbn; [subst o|]; unfold gz_used in Hu; lia.
Qed.

Lemma sk_step_mono : forall (f f' : option G) k k', gz_step f f' k -> k <= k' -> gz_step f f' k'.
Proof.
  intros f f' k k' [H1 H2] Hk. split; [exact H1|]. intros g g' E1 E2.
  destruct (H2 g g' E1 E2) as (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [lia| exact D].
Qed.

Lemma sk_ok_w14 : forall (gc : G) o, gz_ok gc -> 0 <= o < 2 ^ 63 -> gz_ok (set_skip14 o gc).
Proof.
  intros gc o Hg Ho. pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live in *. cbn [set_skip14 set_skip set_seek g_x g_mode g_fd g_path g_size g_want g_in g_out
    g_direct g_how g_start g_eof g_past g_level g_strategy g_reset g_skip g_seek g_err g_strm g_again].
  unfold in_int, POS_MAX in *. repeat split; try assumption; try reflexivity; try lia.
Qed.

Lemma sk_ok_r14 : forall (gc : G) n o, gz_ok gc -> 0 <= n <= x_have (g_x gc) -> x_next (g_x gc) + n <= 2 * g_size gc ->
  - POS_MAX <= x_pos (g_x gc) + n <= POS_MAX -> 0 <= o < 2 ^ 63 ->
  gz_ok (set_skip14 o (set_pos (x_pos (g_x gc) + n) (set_xnext (x_next (g_x gc) + n)
                                                       (set_have (x_have (g_x gc) - n) gc)))).
Proof.
  intros gc n o Hg Hn Hx Hp Ho. pose proof Hg as Hg'. gz_ok_parts Hg'.
  unfold gz_ok, out_live in *. cbn [set_skip14 set_skip set_seek set_pos set_xnext set_have set_x g_x x_have x_next
    x_pos g_mode g_fd g_path g_size g_want g_in g_out g_direct g_how g_start g_eof g_past g_level g_strategy g_reset
    g_skip g_seek g_err g_strm g_again].
  unfold in_int, POS_MAX in *. repeat split; try assumption; try reflexivity; try lia.
Qed.

(** A reading seek's result: drain [o]'s share of out, the rest pending. *)
Lemma sk_ok_dr : forall (gc : G) o, gz_ok gc -> api_ok (Some gc) -> g_mode gc = GZ_READ -> 0 <= o < 2 ^ 63 ->
  x_pos (g_x gc) + o <= POS_MAX -> gz_ok (set_skip14 (o - sk_n gc o) (sk_dr gc o)).
Proof.
  intros gc o Hg Ha Hrd Ho Hp.
  assert (Hg2 := Hg). unfold gz_ok in Hg2.
  destruct Hg2 as ((Hh0 & Hh1) & (Hx0 & Hx1) & (Hp0 & Hp1) & _).
  destruct (Ha gc eq_refl) as (_ & _ & Her). destruct (Her Hrd) as (_ & _ & _ & _ & R5 & _).
  pose proof (sk_n_range gc o ltac:(lia) ltac:(lia)) as Hn.
  assert (Hnx : x_next (g_x gc) + sk_n gc o <= 2 * g_size gc).
  { destruct (Z.eq_dec (x_have (g_x gc)) 0) as [E|E]; [lia| specialize (R5 E); lia]. }
  unfold sk_dr. apply sk_ok_r14; [exact Hg| lia| exact Hnx| unfold POS_MAX in *; lia| lia].
Qed.

Lemma sk_step_dr : forall (g gc : G) o k, g_mode gc = g_mode g -> g_fd gc = g_fd g -> 0 <= o ->
  x_pos (g_x gc) + o <= Z.max 0 (gz_used g) + k -> Z.min 0 (x_pos (g_x g)) - 1 <= x_pos (g_x gc) ->
  0 <= x_have (g_x gc) -> gz_step (Some g) (Some (set_skip14 (o - sk_n gc o) (sk_dr gc o))) k.
Proof.
  intros g gc o k Emd Efd Ho Hu Hl Hh. pose proof (sk_n_range gc o Ho Hh) as Hn. unfold sk_dr.
  apply sk_step14; cbn [set_pos set_xnext set_have set_x g_mode g_fd g_x x_pos]; [exact Emd| exact Efd| lia| lia| lia].
Qed.

Lemma sk_mode_int : forall g : G, gz_ok g -> in_int (g_mode g).
Proof. intros g H. unfold gz_ok in H. tauto. Qed.

Lemma sk_how_int : forall g : G, gz_ok g -> in_int (g_how g).
Proof. intros g H. unfold gz_ok in H. tauto. Qed.

(** *** The model, step by step (in a small context) *)

(** Each lemma leaves the refinement of the pure return of gzseek64's result on that path (a walk's
    [WalkB.implMA_ret_evt] proves it from the machine's run to the return). *)

(** What a backward reading seek owes after its gzrewind (x = the rewound handle and gzrewind's value). *)
Definition skm_rb_k (Q : option G * Z -> St -> config -> Prop) (pos : Z) (x : G * Z) (s' : St) (c' : config) : Prop :=
  let '(g', r) := x in
  if r =? -1 then implMA (gret gops (Some g', -1)) s' Q c'
  else if g_mode g' =? GZ_READ then
    implMA (gret gops (Some (set_skip14 (pos - x_pos (g_x g') - sk_n g' (pos - x_pos (g_x g')))
                                        (sk_dr g' (pos - x_pos (g_x g')))), pos)) s' Q c'
  else implMA (gret gops (Some (set_skip14 (pos - x_pos (g_x g')) g'), pos)) s' Q c'.

Section Model.
Variables (g : G) (off whence pos0 : Z).
Hypotheses (H1 : not_rw g = false) (H2 : negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR)) = false)
  (H3 : negb ((whence =? SEEK_SET) || (whence =? SEEK_CUR)) = false)
  (Ep0 : (if whence =? SEEK_SET then 0 else x_pos (g_x g) + (if negb (g_past g =? 0) then 0 else g_skip g)) = pos0).

(** -1 from a range test (PR #1361: the overflow test only for pos0 > 0). *)
Lemma skm_range : forall (Q : option G * Z -> St -> config -> Prop) s c,
  ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) = true \/ (off <? - pos0) = true ->
  implMA (gret gops (Some g, -1)) s Q c -> implMA (gzseek64 gops (Some g) off whence) s Q c.
Proof.
  intros Q s c Hf HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0.
  destruct ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)); [exact HQ|].
  destruct (off <? - pos0); [exact HQ|].
  exfalso. destruct Hf as [E|E]; discriminate E.
Qed.

(** -1 from PR #1361's new test (from a negative x.pos, pos - x.pos must fit in z_off64_t). *)
Lemma skm_range3 : forall (Q : option G * Z -> St -> config -> Prop) s c,
  ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) = false -> (off <? - pos0) = false ->
  ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)) = true ->
  implMA (gret gops (Some g, -1)) s Q c -> implMA (gzseek64 gops (Some g) off whence) s Q c.
Proof.
  intros Q s c F1 F2 F3 HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, F1, F2, F3. exact HQ.
Qed.

(** E3 is that test passed. *)
Hypotheses (E1 : ((0 <? pos0) && (off >? GZ_OFF_MAX - pos0)) = false) (E2 : (off <? - pos0) = false)
  (E3 : ((x_pos (g_x g) <? 0) && (GZ_OFF_MAX + x_pos (g_x g) <? pos0 + off)) = false).

(** Writing: backward is -1; forward, the rest of the way becomes skip. *)
Lemma skm_wb : forall (Q : option G * Z -> St -> config -> Prop) s c, g_mode g = GZ_WRITE ->
  pos0 + off < x_pos (g_x g) ->
  implMA (gret gops (Some g, -1)) s Q c -> implMA (gzseek64 gops (Some g) off whence) s Q c.
Proof.
  intros Q s c Hm Hb HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm. cbn [Z.eqb GZ_WRITE GZ_READ andb negb].
  apply skm_gbind. replace (pos0 + off <? x_pos (g_x g)) with true by (symmetry; apply Z.ltb_lt; exact Hb).
  apply skm_gret. cbv beta iota. cbn [negb]. cbv iota zeta. exact HQ.
Qed.

Lemma skm_wf : forall (Q : option G * Z -> St -> config -> Prop) s c, g_mode g = GZ_WRITE ->
  x_pos (g_x g) <= pos0 + off ->
  implMA (gret gops (Some (set_skip14 (pos0 + off - x_pos (g_x g)) g), pos0 + off)) s Q c ->
  implMA (gzseek64 gops (Some g) off whence) s Q c.
Proof.
  intros Q s c Hm Hf HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm. cbn [Z.eqb GZ_WRITE GZ_READ andb negb].
  apply skm_gbind. replace (pos0 + off <? x_pos (g_x g)) with false by (symmetry; apply Z.ltb_ge; exact Hf).
  apply skm_gret. cbv beta iota. cbn [negb]. cbv iota zeta.
  rewrite Hm. cbn [Z.eqb GZ_WRITE GZ_READ]. cbv iota zeta.
  exact HQ.
Qed.

(** Reading (how not COPY): forward drains, the rest becomes skip; backward rewinds first. *)
Lemma skm_rf : forall (Q : option G * Z -> St -> config -> Prop) s c, g_mode g = GZ_READ ->
  (g_how g =? COPY) = false -> x_pos (g_x g) <= pos0 + off ->
  implMA (gret gops (Some (set_skip14 (pos0 + off - x_pos (g_x g) - sk_n g (pos0 + off - x_pos (g_x g)))
                                      (sk_dr g (pos0 + off - x_pos (g_x g)))), pos0 + off)) s Q c ->
  implMA (gzseek64 gops (Some g) off whence) s Q c.
Proof.
  intros Q s c Hm Hc Hf HQ. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm, Hc. cbn [Z.eqb GZ_READ andb negb].
  apply skm_gbind. replace (pos0 + off <? x_pos (g_x g)) with false by (symmetry; apply Z.ltb_ge; exact Hf).
  apply skm_gret. cbv beta iota. cbn [negb]. cbv iota zeta.
  rewrite Hm. cbn [Z.eqb GZ_READ]. cbv iota zeta.
  unfold sk_dr, sk_n in HQ. exact HQ.
Qed.

Lemma skm_rb : forall (Q : option G * Z -> St -> config -> Prop) s c, g_mode g = GZ_READ ->
  (g_how g =? COPY) = false -> pos0 + off < x_pos (g_x g) ->
  implMA (gzrewind_st gops g) s (skm_rb_k Q (pos0 + off)) c ->
  implMA (gzseek64 gops (Some g) off whence) s Q c.
Proof.
  intros Q s c Hm Hc Hb HR. unfold gzseek64. rewrite H1, H2, H3. cbv zeta. rewrite Ep0, E1, E2, E3.
  rewrite Hm, Hc. cbn [Z.eqb GZ_READ andb negb].
  apply skm_gbind. replace (pos0 + off <? x_pos (g_x g)) with true by (symmetry; apply Z.ltb_lt; exact Hb).
  apply skm_gbind. eapply implMA_mono; [exact HR|].
  intros [g' r] s' c' Hk. unfold skm_rb_k in Hk. apply skm_gret. cbv beta iota.
  destruct (r =? -1); cbn [negb]; cbv iota zeta.
  - exact Hk.
  - destruct (g_mode g' =? GZ_READ); cbv iota zeta; unfold sk_dr, sk_n in Hk; exact Hk.
Qed.

End Model.

Lemma skm_rb_k_fail : forall Q pos (g' : G) r s' c', r = -1 -> implMA (gret gops (Some g', -1)) s' Q c' ->
  skm_rb_k Q pos (g', r) s' c'.
Proof. intros Q pos g' r s' c' E H. subst r. exact H. Qed.

Lemma skm_rb_k_rd : forall Q pos (g' : G) r s' c', (r =? -1) = false -> g_mode g' = GZ_READ ->
  implMA (gret gops (Some (set_skip14 (pos - x_pos (g_x g') - sk_n g' (pos - x_pos (g_x g')))
                                      (sk_dr g' (pos - x_pos (g_x g')))), pos)) s' Q c' ->
  skm_rb_k Q pos (g', r) s' c'.
Proof. intros Q pos g' r s' c' E Hm H. unfold skm_rb_k. rewrite E, Hm. exact H. Qed.

End SeekModel.

(** ** Word tests *)

(** A signed test against 0 of an offset in range. *)
Lemma sk_lts0 : forall o, - 2 ^ 63 <= o < 2 ^ 63 -> bv_lts (wz o) (wz 0) = (o <? 0).
Proof.
  intros o Ho. unfold bv_lts. rewrite Z_to_bv_signed, bv_swrap_small.
  2: { unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64 / 2) with (2 ^ 63). lia. }
  change (bv_signed (wz 0)) with 0. reflexivity.
Qed.

Lemma sk_eqb_m1 : forall r, - 2 ^ 63 <= r < 2 ^ 63 -> bv_eqb (gzw r) (wz (-1)) = (r =? -1).
Proof.
  intros r Hr. unfold bv_eqb. rewrite gzw_wz, !unsigned_lit_wrap. change ((-1) mod 2 ^ 64) with 18446744073709551615.
  destruct (Z.eqb_spec r (-1)) as [E|Hn]; [subst r; reflexivity|]. apply Z.eqb_neq.
  destruct (Z_lt_le_dec r 0) as [Hneg|Hpos].
  - replace (r mod 2 ^ 64) with (r + 2 ^ 64)
      by (first [apply (Z.mod_unique _ _ (-1)); lia | symmetry; apply (Z.mod_unique _ _ (-1)); lia]). lia.
  - rewrite Z.mod_small by lia. lia.
Qed.

Lemma sk_wz_signed0 : forall o, - 2 ^ 63 <= o < 2 ^ 63 -> bv_unsigned (wz o) = 0 -> o = 0.
Proof.
  intros o Ho E. rewrite unsigned_lit_wrap in E. destruct (Z_lt_le_dec o 0) as [Hn|Hp].
  - replace (o mod 2 ^ 64) with (o + 2 ^ 64) in E
      by (first [apply (Z.mod_unique _ _ (-1)); lia | symmetry; apply (Z.mod_unique _ _ (-1)); lia]). lia.
  - rewrite Z.mod_small in E by lia. exact E.
Qed.
