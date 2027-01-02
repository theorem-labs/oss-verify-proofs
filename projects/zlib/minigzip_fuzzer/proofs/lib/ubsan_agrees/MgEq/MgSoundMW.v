(** * MgEq.MgSoundMW — the message bound on the plain handles: gzwrite (       , 2026-11-03; S5 P5)

    MgRelH's [MBo] through gzwrite, in MgPDW's word logic, at the plain record [gr_opsMg].  A handle changes only by
    setters, which keep its message and path, and by gz_error, whose new message is [path ++ ": " ++ m] with [m]
    strerror (GzStrerrorW: at most 46 bytes) or one of the model's literals; so a short path and a short message stay
    short.  Every function of the write path is walked with that fact on its handle ([MBg]), its other actions
    (allocations, writes, deflate) under the trivial spec.  [MB_WRITE_U]: on a [Pn ne] path, gzwrite's handle meets
    [MBo] when its argument does. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgRelH MgSoundMB.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** A short message and a short path. *)
Definition MBg {ptr DS IS} (g : gzst ptr DS IS) : Prop :=
  (match g_msg g with Some (_, m) => zlength m < 2 ^ 60 | None => True end) /\ zlength (snd (g_path g)) < 2 ^ 59.

Section MW.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable ne : node -> Model -> Prop.
Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation T := (fun (_ : GSt) (_ : Model) (_ : rword) (_ : list event) => True).
Local Notation mspecT := (mspecW ne (fun _ => True)).
Local Notation PostG := (fun (r : G * Z) (_ : GSt) (_ : Model) (_ : rword) (_ : list event) => MBg (fst r)).
Local Notation PostGb := (fun (r : G * bool) (_ : GSt) (_ : Model) (_ : rword) (_ : list event) => MBg (fst r)).
Local Notation PostGo := (fun (r : G * option Z) (_ : GSt) (_ : Model) (_ : rword) (_ : list event) => MBg (fst r)).

Lemma mb_bind_pure : forall {A B} (m : M GSt A) (f : A -> M GSt B) (R : A -> Prop) (Q : B -> assnW (St:=GSt)),
  mspecT T m (fun a _ _ _ _ => R a) -> (forall a, R a -> mspecT T (f a) Q) -> mspecT T (gbind ops1 m f) Q.
Proof.
  intros A B m f R Q H1 H2. eapply mspecW_bind; [exact H1|]. intros a s mo w tr Ha. exact (H2 a Ha s mo w tr I).
Qed.

Lemma mb_bind_any : forall {A B} (m : M GSt A) (f : A -> M GSt B) (Q : B -> assnW (St:=GSt)),
  (forall a, mspecT T (f a) Q) -> mspecT T (gbind ops1 m f) Q.
Proof. intros A B m f Q H. eapply mspecW_bind; [apply mspecW_true|]. intros a. apply H. Qed.

Lemma mb_ret : forall {A} (a : A) (Q : A -> assnW (St:=GSt)), (forall s mo w tr, Q a s mo w tr) -> mspecT T (gret ops1 a) Q.
Proof. intros A a Q H. apply mspecW_ret. intros s mo w tr _. apply H. Qed.

Lemma mb_unr : forall {A} (Q : A -> assnW (St:=GSt)), mspecT T (gunr ops1 (A := A)) Q.
Proof. intros A Q. apply mspecW_munr. Qed.

(** gz_error keeps a short message and path, when its own message is short. *)
Lemma gz_error_MB : forall (g : G) err msg, MBg g -> (forall m, msg = Some m -> zlength m < 2 ^ 58) ->
  mspecT T (gz_error ops1 g err msg) (fun g' _ _ _ _ => MBg g').
Proof.
  intros g err msg [Hm Hp] Hmsg. unfold gz_error.
  apply mb_bind_pure with (R := fun g1 => MBg g1).
  { destruct (g_msg g) as [[p m]|] eqn:E.
    - apply mb_bind_any. intros u. apply mb_ret. intros. unfold MBg. cbn. split; [exact I| exact Hp].
    - apply mb_ret. intros. unfold MBg. rewrite E. split; [exact I| exact Hp]. }
  intros g1 [Hm1 Hp1]. cbv zeta.
  (* zlib 1.4 (      , 2026-11-12): gz_error keeps x.have, so its handle is [set_err err g1] *)
  assert (Hg3 : MBg (set_err err g1)).
  { unfold MBg; cbn; split; assumption. }
  generalize dependent (set_err err g1).
  intros g3 [Hm3 Hp3].
  destruct msg as [m|]; [|apply mb_ret; intros; split; assumption].
  destruct (err =? Z_MEM_ERROR); [apply mb_ret; intros; split; assumption|].
  apply mb_bind_any. intros [q|]; cbv beta iota.
  - apply mb_ret. intros. unfold MBg. cbn - [zlength]. split; [|exact Hp3].
    pose proof (Hmsg m eq_refl) as Hm'. unfold zlength in *. rewrite !length_app. cbn [length]. lia.
  - apply mb_ret. intros. unfold MBg. cbn. split; assumption.
Qed.

Lemma strerr_short : forall e, zlength (gstrerror ops1 e) < 2 ^ 58.
Proof.
  intros e. change (gstrerror ops1 e) with (gm_strerrorW e). pose proof (gm_strerrorW_len e). unfold zlen, zlength in *. lia.
Qed.

Local Ltac lit_short := intros ? E; injection E as <-; unfold zlength; cbn; lia.

Lemma MBg_set : forall (g : G), MBg g -> forall (g' : G), g_msg g' = g_msg g -> g_path g' = g_path g -> MBg g'.
Proof. intros g [Hm Hp] g' E1 E2. unfold MBg. rewrite E1, E2. split; assumption. Qed.

Local Ltac mbs H := apply (MBg_set _ H); reflexivity.

Lemma gz_init_MB : forall (g : G), MBg g -> mspecT T (gz_init ops1 g) PostG.
Proof.
  intros g H. unfold gz_init.
  apply mb_bind_any. intros [pi|]; cbv beta iota.
  2: { apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [exact H| lit_short]|].
       intros g' H'. apply mb_ret. intros. exact H'. }
  apply mb_bind_any. intros inb. cbv zeta.
  destruct (g_direct (set_in (mkBuf (Some pi) inb) g) =? 0).
  2: { apply mb_ret. intros. cbn [fst]. mbs H. }
  apply mb_bind_any. intros [po|]; cbv beta iota.
  2: { apply mb_bind_any. intros u. apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [mbs H| lit_short]|].
       intros g' H'. apply mb_ret. intros. exact H'. }
  apply mb_bind_any. intros outb. cbv zeta.
  apply mb_bind_any. intros [d|e]; cbv beta iota.
  - apply mb_ret. intros. cbn [fst]. mbs H.
  - apply mb_bind_any. intros u. apply mb_bind_any. intros u'.
    apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [mbs H| lit_short]|].
    intros g' H'. apply mb_ret. intros. exact H'.
Qed.

Lemma gz_wloop_MB : forall n (g : G), MBg g -> mspecT T (gz_wloop ops1 n g) PostG.
Proof.
  induction n as [|n IH]; intros g H; cbn [gz_wloop]; [apply mb_unr|]. cbv zeta.
  destruct (x_next (g_x g) <? s_nout (g_strm g)); [|apply mb_ret; intros; exact H].
  apply mb_bind_any. intros [writ|e]; cbv beta iota.
  - apply IH. mbs H.
  - apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [exact H| intros ? E; injection E as <-; apply strerr_short]|].
    intros g' H'. apply mb_ret. intros. exact H'.
Qed.

(** zlib 1.4 (      , 2026-11-12): [GzWrite.in_read] (the input a call reads: the handle's, or a pick when it is
    short) under the trivial spec. *)
Lemma in_read_MB : forall {A} (g : G) (k : list Z -> M GSt A) (Q : A -> assnW (St:=GSt)),
  (forall bs, mspecT T (k bs) Q) -> mspecT T (in_read ops1 g k) Q.
Proof.
  intros A g k Q H. unfold in_read. destruct (in_short g); [apply mb_bind_any; intros bs; apply H| apply H].
Qed.

Lemma gz_direct_loop_MB : forall n (g : G), MBg g -> mspecT T (gz_direct_loop ops1 n g) PostG.
Proof.
  induction n as [|n IH]; intros g H; cbn [gz_direct_loop]; [apply mb_unr|]. cbv zeta.
  destruct (s_ain (g_strm g) =? 0); [apply mb_ret; intros; exact H|].
  apply in_read_MB. intros bs.
  apply mb_bind_any. intros [writ|e]; cbv beta iota.
  - apply IH. unfold in_advance. mbs H.
  - apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [exact H| intros ? E; injection E as <-; apply strerr_short]|].
    intros g' H'. apply mb_ret. intros. exact H'.
Qed.

Lemma gz_dloop_MB : forall n (g : G) flush prev, MBg g -> mspecT T (gz_dloop ops1 gfuel n g flush prev) PostG.
Proof.
  induction n as [|n IH]; intros g flush prev H; cbn [gz_dloop]; [apply mb_unr|]. cbv zeta.
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct ((s_aout (g_strm g) =? 0) || (negb (flush =? Z_NO_FLUSH) && (negb (flush =? Z_FINISH) || (prev =? Z_STREAM_END)))).
    - apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_wloop_MB; exact H|].
      intros [g1 r1] H1. cbn [fst] in H1. cbv beta iota.
      destruct (r1 =? -1); [apply mb_ret; intros; exact H1|].
      destruct (s_aout (g_strm g1) =? 0); apply mb_ret; intros; cbn [fst]; [mbs H1| exact H1].
    - apply mb_ret. intros. exact H. }
  intros [g2 r2] H2. cbn [fst] in H2. cbv beta iota.
  destruct (r2 =? -1); [apply mb_ret; intros; exact H2|].
  destruct (s_z (g_strm g2)) as [|d|i]; [apply mb_unr| |apply mb_unr].
  apply in_read_MB. intros inb.
  destruct (gd_deflate ops1 d inb (s_aout (g_strm g2)) flush) as [[[d' used] outb] rc]. cbv zeta.
  assert (H3 : MBg (out_put outb (in_advance used (set_z (ZDef d') g2)))) by (unfold out_put, in_advance; mbs H2).
  destruct (rc =? Z_STREAM_ERROR).
  - apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [exact H3| lit_short]|].
    intros g' H'. apply mb_ret. intros. exact H'.
  - destruct (_ =? 0); [apply mb_ret; intros; exact H3| apply IH; exact H3].
Qed.

Lemma gz_comp_MB : forall (g : G) flush, MBg g -> mspecT T (gz_comp ops1 gfuel g flush) PostG.
Proof.
  intros g flush H. unfold gz_comp.
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct (g_size g =? 0); [apply gz_init_MB; exact H| apply mb_ret; intros; exact H]. }
  intros [g0 r0] H0. cbn [fst] in H0. cbv beta iota.
  destruct (r0 =? -1); [apply mb_ret; intros; exact H0|].
  destruct (negb (g_direct g0 =? 0)); [apply gz_direct_loop_MB; exact H0|].
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct (negb (g_reset g0 =? 0)); [|apply mb_ret; intros; exact H0].
    destruct ((s_ain (g_strm g0) =? 0) && (flush =? Z_NO_FLUSH)); [apply mb_ret; intros; exact H0|].
    destruct (s_z (g_strm g0)) as [|d|i]; [apply mb_unr| |apply mb_unr]. apply mb_ret. intros. cbn [fst]. mbs H0. }
  intros [g1 stop] H1. cbn [fst] in H1. cbv beta iota.
  destruct stop; [apply mb_ret; intros; exact H1|].
  apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_dloop_MB; exact H1|].
  intros [g2 r2] H2. cbn [fst] in H2. cbv beta iota.
  destruct (r2 =? -1); [apply mb_ret; intros; exact H2|].
  apply mb_ret. intros. cbn [fst]. destruct (flush =? Z_FINISH); [mbs H2| exact H2].
Qed.

(* zlib 1.4 (      , 2026-11-12): gz_zero takes no length (the skip is the handle's); its loop moves skip and pos
   on the handle after each gz_comp; gz_wbuf_loop / gz_wdir_loop answer [option Z] (the bytes left on a failure) *)
Lemma gz_zero_loop_MB : forall n (g : G) first, MBg g -> mspecT T (gz_zero_loop ops1 gfuel n g first) PostG.
Proof.
  induction n as [|n IH]; intros g first H; cbn [gz_zero_loop]; [apply mb_unr|]. cbv zeta.
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { apply gz_comp_MB. destruct first; mbs H. }
  intros [g2 r] H2. cbn [fst] in H2. cbv beta iota.
  destruct (r =? -1); [apply mb_ret; intros; cbn [fst]; mbs H2|].
  destruct (_ =? 0); [apply mb_ret; intros; cbn [fst]; mbs H2| apply IH; mbs H2].
Qed.

Lemma gz_zero_MB : forall (g : G), MBg g -> mspecT T (gz_zero ops1 gfuel g) PostG.
Proof.
  intros g H. unfold gz_zero.
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct (g_size g =? 0); [apply gz_init_MB; exact H| apply mb_ret; intros; exact H]. }
  intros [g0 r0] H0. cbn [fst] in H0. cbv beta iota.
  destruct (r0 =? -1); [apply mb_ret; intros; exact H0|].
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct (negb (s_ain (g_strm g0) =? 0)); [apply gz_comp_MB; exact H0| apply mb_ret; intros; exact H0]. }
  intros [g1 r1] H1. cbn [fst] in H1. cbv beta iota.
  destruct (r1 =? -1); [apply mb_ret; intros; exact H1| apply gz_zero_loop_MB; exact H1].
Qed.

Lemma gz_seek_pending_MB : forall (g : G), MBg g -> mspecT T (gz_seek_pending ops1 gfuel g) PostG.
Proof.
  intros g H. unfold gz_seek_pending.
  destruct (negb (g_skip g =? 0)); [apply gz_zero_MB; exact H| apply mb_ret; intros; exact H].
Qed.

Lemma gz_wbuf_loop_MB : forall n (g : G) buf len, MBg g -> mspecT T (gz_wbuf_loop ops1 gfuel n g buf len) PostGo.
Proof.
  induction n as [|n IH]; intros g buf len H; cbn [gz_wbuf_loop]; [apply mb_unr|]. cbv zeta.
  assert (H1 : MBg (if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g))
    by (destruct (s_ain (g_strm g) =? 0); [mbs H| exact H]).
  set (g1 := if s_ain (g_strm g) =? 0 then set_src (SrcIn 0) g else g) in *. clearbody g1.
  destruct (_ =? 0); [apply mb_ret; intros; cbn [fst]; mbs H1|].
  apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_comp_MB; mbs H1|].
  intros [g3 r] H3. cbn [fst] in H3. cbv beta iota.
  destruct (r =? -1); [apply mb_ret; intros; exact H3| apply IH; exact H3].
Qed.

Lemma gz_wdir_loop_MB : forall n (g : G) len, MBg g -> mspecT T (gz_wdir_loop ops1 gfuel n g len) PostGo.
Proof.
  induction n as [|n IH]; intros g len H; cbn [gz_wdir_loop]; [apply mb_unr|]. cbv zeta.
  apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_comp_MB; mbs H|].
  intros [g2 r] H2. cbn [fst] in H2. cbv beta iota.
  destruct (r =? -1); [apply mb_ret; intros; cbn [fst]; mbs H2|].
  destruct (_ =? 0); [apply mb_ret; intros; cbn [fst]; mbs H2| apply IH; mbs H2].
Qed.

Lemma gz_write_MB : forall (g : G) buf len, MBg g -> mspecT T (gz_write ops1 gfuel g buf len) PostG.
Proof.
  intros g buf len H. unfold gz_write.
  destruct (len =? 0); [apply mb_ret; intros; exact H|].
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct (g_size g =? 0); [apply gz_init_MB; exact H| apply mb_ret; intros; exact H]. }
  intros [g0 r0] H0. cbn [fst] in H0. cbv beta iota.
  destruct (r0 =? -1); [apply mb_ret; intros; exact H0|].
  apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_seek_pending_MB; exact H0|].
  intros [g1 r1] H1. cbn [fst] in H1. cbv beta iota.
  destruct (r1 =? -1); [apply mb_ret; intros; exact H1|].
  destruct (len <? g_size g1).
  - apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_wbuf_loop_MB; exact H1|].
    intros [g2 f] H2. cbn [fst] in H2. cbv beta iota. apply mb_ret. intros. exact H2.
  - apply mb_bind_pure with (R := fun r => MBg (fst r)).
    { destruct (negb (s_ain (g_strm g1) =? 0)); [apply gz_comp_MB; exact H1| apply mb_ret; intros; exact H1]. }
    intros [g2 r2] H2. cbn [fst] in H2. cbv beta iota.
    destruct (r2 =? -1); [apply mb_ret; intros; exact H2|].
    apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_wdir_loop_MB; mbs H2|].
    intros [g3 f] H3. cbn [fst] in H3. cbv beta iota.
    destruct f as [lft|]; apply mb_ret; intros; cbn [fst]; [exact H3| mbs H3].
Qed.

Lemma gzwrite_MB : forall (f : option G) buf len, MBo f ->
  mspecT T (gzwrite ops1 gfuel f buf len) (fun r _ _ _ _ => MBo (fst r)).
Proof.
  intros [g|] buf len H; unfold gzwrite; [|apply mb_ret; intros; exact I].
  change (MBg g) in H.
  destruct (not_writing g); [apply mb_ret; intros; exact H|].
  (* zlib 1.4: gzwrite first clears the error (gz_error(state, Z_OK, NULL)) *)
  apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [exact H| intros ? E; discriminate E]|].
  intros g1 H1.
  destruct (len >? INT_MAX).
  - apply mb_bind_pure with (R := MBg); [apply gz_error_MB; [exact H1| lit_short]|].
    intros g' H'. apply mb_ret. intros. exact H'.
  - apply mb_bind_pure with (R := fun r => MBg (fst r)); [apply gz_write_MB; exact H1|].
    intros [g' r] H'. cbn [fst] in H'. cbv beta iota. apply mb_ret. intros. exact H'.
Qed.

(** On a [Pn ne] path, gzwrite's handle meets [MBo] when its argument does. *)
Lemma MB_WRITE_U : forall (f : option G) buf len s mo w tr r s' mo' w', MBo f ->
  wpathP (Pn ne) (gzwrite ops1 gfuel f buf len s) mo w tr (Ok (r, s')) mo' w' -> MBo (fst r).
Proof.
  intros f buf len s mo w tr r s' mo' w' H Hp.
  pose proof (gzwrite_MB f buf len H s mo w [] I) as Htw.
  exact (twfW_wpathP ne (fun _ => True) _ mo w [] _ tr (r, s') mo' w' Htw Hp).
Qed.

End MW.
