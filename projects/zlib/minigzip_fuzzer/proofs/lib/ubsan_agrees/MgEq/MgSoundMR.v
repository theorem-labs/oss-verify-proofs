(** * MgEq.MgSoundMR — the message bound on the plain handles: gzread (       , 2026-11-03; S5 P5, for IJUNK's
      Route I)

    MgSoundMW's walk for the read path: gz_load(_loop), gz_avail, gz_look, gz_decomp(_loop), gz_fetch(_loop),
    gz_skip(_loop), gz_skip_pending, gz_read(_loop), gzread.  The new message source is inflate's [strm->msg]
    (gz_decomp's Z_DATA_ERROR): GzI/IRealS answers it from GzI/IRealP's table [imsg] (zlib 1.3.1's strings, at most
    36 bytes) or NULL ([gi_inflate_msg_W]).  [MB_READ_U]: on a [Pn ne] path, gzread's handle meets [MBo] when its
    argument does. *)

From Stdlib Require Import ZArith List Lia Bool String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzLib GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require IRealS IRealP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg GzModelsRS GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgPDW MgPDPaths MgRelH MgSoundMB MgSoundMW.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Definition msg_short (o : option (list Z)) : Prop := forall m, o = Some m -> zlength m < 2 ^ 58.

Lemma imsg_bound : forall c, match IRealP.imsg c with Some m => zlength m < 2 ^ 58 | None => True end.
Proof.
  intros c. unfold IRealP.imsg. destruct c as [|p|p]; [unfold zlength; cbn; lia| |exact I].
  repeat (destruct p as [p|p|]; try exact I; try (unfold zlength; cbn; lia)).
Qed.

Lemma imsg_short : forall c, msg_short (IRealP.imsg c).
Proof.
  intros c m E. pose proof (imsg_bound c) as H. rewrite E in H. exact H.
Qed.

Lemma ifin_msg : forall {ptr} (i : IRealS.istate ptr) w r, msg_short (iz_msg (IRealS.ifin i w r)).
Proof. intros ptr i w [s zr]. unfold IRealS.ifin, iz_msg. cbn [snd]. apply imsg_short. Qed.

Section MR.
Context {CE__ : Ceiling}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variable ne : node -> Model -> Prop.
Local Notation ops1 := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Local Notation T := (fun (_ : GSt) (_ : Model) (_ : rword) (_ : list event) => True).
Local Notation mspecT := (mspecW ne (fun _ => True)).

Local Ltac lit_short := intros ? E; injection E as <-; unfold zlength; cbn; lia.
Local Ltac mbs H := apply (MBg_set _ H); reflexivity.
Local Ltac bp := eapply mb_bind_pure.
Local Ltac ba := apply mb_bind_any.
Local Ltac rt := apply mb_ret.
Local Ltac un := apply mb_unr.
Local Ltac ge_tl := first [lit_short | intros ? E; injection E as <-; apply (strerr_short vsnprintf)].
Local Ltac ge_k := intros ? ?Hg; rt; intros; first [exact Hg | (cbn [fst]; exact Hg)].
Local Ltac ge H := bp; [apply gz_error_MB; [exact H| ge_tl]|]; ge_k.
Local Ltac ges H := bp; [apply gz_error_MB; [mbs H| ge_tl]|]; ge_k.
(* zlib 1.4 (      , 2026-11-12): the test at the head of the computation, by its place (the 1.4 model has several
   tests of one shape in a body; a pattern like [_ && _] may find an inner one) *)
Local Ltac dif := match goal with |- mspecW _ _ _ (if ?c then _ else _) _ => destruct c end.

Lemma gi_inflate_msg_W : forall (i : GISR) inb ao,
  mspecT T (gi_inflate ops1 i inb ao) (fun r _ _ _ _ => msg_short (iz_msg r)).
Proof.
  intros i inb ao. change (gi_inflate ops1 i inb ao) with (IRealS.gi_inflate_of g_malloc g_fresh i inb ao).
  unfold IRealS.gi_inflate_of.
  destruct (negb (IRealS.izc_ok inb ao)); [apply mspecW_ret; intros; intros m E; discriminate E|].
  cbv zeta. destruct (IRealS.ii_w i); [apply mspecW_ret; intros; apply ifin_msg|].
  destruct (snd _) as [n|]; [|apply mspecW_ret; intros; apply ifin_msg].
  eapply mspecW_bind; [apply mspecW_true|]. intros [pw|]; cbv beta iota; [|apply mspecW_ret; intros; apply ifin_msg].
  eapply mspecW_bind; [apply mspecW_true|]. intros jw. apply mspecW_ret. intros. apply ifin_msg.
Qed.

Lemma gz_load_loop_MR : forall n (g : G) len acc, MBg g ->
  mspecT T (gz_load_loop ops1 n g len acc) (fun r _ _ _ _ => MBg (fst (fst r))).
Proof.
  induction n as [|n IH]; intros g len acc H; cbn [gz_load_loop]; [un|]. cbv zeta.
  ba. intros [[k bs]|e]; cbv beta iota.
  - destruct k as [|p|p]; cbv beta iota; [rt; intros; cbn [fst]; mbs H| |];
      (destruct (_ <? len); [apply IH; exact H| rt; intros; exact H]).
  - (* zlib 1.4 (      , 2026-11-12): a blocked read sets [again]; after some bytes it is a success *)
    assert (Ha : MBg (if blocked e then set_again 1 g else g)) by (destruct (blocked e); [mbs H| exact H]).
    dif; [rt; intros; exact Ha| ge Ha].
Qed.

Lemma gz_load_MR : forall (g : G) len, MBg g -> mspecT T (gz_load ops1 gfuel g len) (fun r _ _ _ _ => MBg (fst (fst r))).
Proof. intros g len H. unfold gz_load. apply gz_load_loop_MR. mbs H. Qed.

Lemma gz_avail_MR : forall (g : G), MBg g -> mspecT T (gz_avail ops1 gfuel g) (fun r _ _ _ _ => MBg (fst r)).
Proof.
  intros g H. unfold gz_avail.
  destruct (negb _); [rt; intros; exact H|]. destruct (negb (g_eof g =? 0)); [rt; intros; exact H|]. cbv zeta.
  assert (H1 : MBg (if negb (s_ain (g_strm g) =? 0) then set_inb (lput (b_data (g_in g)) 0 (in_avail g)) g else g))
    by (destruct (negb _); [mbs H| exact H]).
  bp; [apply gz_load_MR; exact H1|]. intros [[g2 got] r] H2. cbn [fst] in H2. cbv beta iota.
  destruct (r =? -1); rt; intros; cbn [fst]; mbs H2.
Qed.

Lemma gz_look_MR : forall (g : G), MBg g -> mspecT T (gz_look ops1 gfuel g) (fun r _ _ _ _ => MBg (fst r)).
Proof.
  intros g H. unfold gz_look.
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct (g_size g =? 0); [|rt; intros; exact H].
    ba. intros pi. ba. intros po. destruct pi as [i|], po as [o|]; cbv beta iota.
    - ba. intros inb. ba. intros outb. cbv zeta. ba. intros [is|e]; cbv beta iota.
      + rt. intros. cbn [fst]. mbs H.
      + ba. intros u. ba. intros u'. ges H.
    - ba. intros u. ba. intros u'. ge H.
    - ba. intros u. ba. intros u'. ge H.
    - ba. intros u. ba. intros u'. ge H. }
  intros [g1 r1] H1. cbn [fst] in H1. cbv beta iota.
  destruct (r1 =? -1); [rt; intros; exact H1|].
  (* zlib 1.4 (      , 2026-11-12): 'G' or a later member goes to GZIP at once (after waiting for input); else the
     four header bytes decide GZIP / COPY *)
  dif.
  - apply mb_bind_pure with (R := fun r => MBg (fst (fst r))).
    { dif; [|rt; intros; exact H1].
      bp; [apply gz_avail_MR; exact H1|]. intros [ga ra] Ha. cbn [fst] in Ha. cbv beta iota.
      destruct (ra =? -1); [rt; intros; exact Ha|]. destruct (s_ain (g_strm ga) =? 0); rt; intros; exact Ha. }
    intros [[g2 r2] stop] H2. cbn [fst] in H2. cbv beta iota.
    destruct stop; [rt; intros; exact H2|].
    destruct (s_z (g_strm g2)) as [|d|is]; [un|un|]. rt. intros. cbn [fst]. mbs H2.
  - bp; [apply gz_avail_MR; exact H1|]. intros [g2 r2] H2. cbn [fst] in H2. cbv beta iota.
    destruct (r2 =? -1); [rt; intros; exact H2|].
    dif; [rt; intros; exact H2|]. cbv zeta.
    dif.
    + destruct (s_z (g_strm g2)) as [|d|is]; [un|un|]. rt. intros. cbn [fst]. mbs H2.
    + rt. intros. cbn [fst]. mbs H2.
Qed.

Lemma gz_decomp_loop_MR : forall n (g : G) user acc had rprev, MBg g ->
  mspecT T (gz_decomp_loop ops1 gfuel n g user acc had rprev) (fun r _ _ _ _ => MBg (fst (fst r))).
Proof.
  induction n as [|n IH]; intros g user acc had rprev H; cbn [gz_decomp_loop]; [un|].
  apply mb_bind_pure with (R := fun r => MBg (fst r)).
  { destruct (s_ain (g_strm g) =? 0); [apply gz_avail_MR; exact H| rt; intros; exact H]. }
  intros [g1 r1] H1. cbn [fst] in H1. cbv beta iota.
  destruct (r1 =? -1); [rt; intros; exact H1|].
  destruct (s_ain (g_strm g1) =? 0).
  { (* zlib 1.4: "unexpected end of file" only without a stall *)
    apply mb_bind_pure with (R := MBg).
    - destruct (g_again g1 =? 0); [apply gz_error_MB; [exact H1| lit_short]| rt; intros; exact H1].
    - intros g' Hg'. rt. intros. exact Hg'. }
  destruct (s_z (g_strm g1)) as [|d|is]; [un|un|].
  bp; [apply gi_inflate_msg_W|]. intros [[[[is' used] outb] rc] zmsg] Hz. cbn [iz_msg snd] in Hz. cbv beta iota zeta.
  destruct user; cbv beta iota.
  (* zlib 1.4: any output clears junk *)
  all: match goal with |- context [if ?c then set_junk 0 _ else _] => destruct c end.
  all: destruct ((rc =? Z_STREAM_ERROR) || (rc =? Z_NEED_DICT)); [ges H1|].
  all: destruct (rc =? Z_MEM_ERROR); [ges H1|].
  all: destruct (rc =? Z_DATA_ERROR);
       [ (* zlib 1.4: with junk = 1 this is trailing garbage, no error *)
         dif;
         [ rt; intros; cbn [fst]; mbs H1
         | (bp; [apply gz_error_MB; [mbs H1|]|]);
           [ intros m E; injection E as <-; destruct zmsg as [m'|]; [exact (Hz m' eq_refl)| unfold zlength; cbn; lia]
           | intros g' Hg'; rt; intros; exact Hg' ] ]
       | dif; [apply IH; mbs H1| rt; intros; cbn [fst]; mbs H1] ].
Qed.

Lemma gz_decomp_MR : forall (g : G) user, MBg g ->
  mspecT T (gz_decomp ops1 gfuel g user) (fun r _ _ _ _ => MBg (fst (fst r))).
Proof.
  intros g user H. unfold gz_decomp. cbv zeta.
  bp; [apply gz_decomp_loop_MR; exact H|]. intros [[g1 acc] rc] H1. cbn [fst] in H1. cbv beta iota.
  dif; rt; intros; cbn [fst]; destruct user; mbs H1.
Qed.

Lemma gz_fetch_loop_MR : forall n (g : G), MBg g -> mspecT T (gz_fetch_loop ops1 gfuel n g) (fun r _ _ _ _ => MBg (fst r)).
Proof.
  induction n as [|n IH]; intros g H; cbn [gz_fetch_loop]; [un|].
  apply mb_bind_pure with (R := fun r => MBg (fst (fst r))).
  { destruct (g_how g =? LOOK).
    - bp; [apply gz_look_MR; exact H|]. intros [ga ra] Ha. cbn [fst] in Ha. cbv beta iota.
      destruct (ra =? -1); [rt; intros; exact Ha|]. destruct (g_how ga =? LOOK); rt; intros; exact Ha.
    - destruct (g_how g =? COPY).
      + (* zlib 1.4 (g7): a load that fails after bytes came in is [unr] in the model *)
        bp; [apply gz_load_MR; exact H|]. intros [[ga got] ra] Ha. cbn [fst] in Ha. cbv beta iota.
        dif; [dif; [rt; intros; cbn [fst]; mbs Ha| un]| rt; intros; cbn [fst]; mbs Ha].
      + dif.
        * cbv zeta. bp; [apply gz_decomp_MR; mbs H|]. intros [[gb u] rb] Hb. cbn [fst] in Hb. cbv beta iota.
          destruct (rb =? -1); rt; intros; exact Hb.
        * (* zlib 1.4: an unknown [how] *)
          ge H. }
  intros [[g1 r1] done] H1. cbn [fst] in H1. cbv beta iota.
  destruct done; [rt; intros; exact H1|]. dif; [apply IH; exact H1| rt; intros; exact H1].
Qed.

Lemma gz_fetch_MR : forall (g : G), MBg g -> mspecT T (gz_fetch ops1 gfuel g) (fun r _ _ _ _ => MBg (fst r)).
Proof.
  (* zlib 1.4: after a serious error (no stall) gz_fetch returns -1 at once *)
  intros g H. unfold gz_fetch. dif; [rt; intros; exact H| apply gz_fetch_loop_MR; exact H].
Qed.

(* zlib 1.4 (      , 2026-11-12): gz_skip takes no length; the skip is the handle's, applied by gz_skip_have *)
Lemma gz_skip_have_MB : forall g : G, MBg g -> MBg (gz_skip_have g).
Proof. intros g H. unfold gz_skip_have. mbs H. Qed.

Lemma gz_skip_loop_MR : forall n (g : G), MBg g -> mspecT T (gz_skip_loop ops1 gfuel n g) (fun r _ _ _ _ => MBg (fst r)).
Proof.
  induction n as [|n IH]; intros g H; cbn [gz_skip_loop]; [un|].
  apply mb_bind_pure with (R := fun r => MBg (fst (fst r))).
  { dif; [rt; intros; cbn [fst]; apply gz_skip_have_MB; exact H|].
    dif.
    - apply mb_bind_pure with (R := MBg).
      + dif; [apply gz_error_MB; [exact H| lit_short]| rt; intros; exact H].
      + intros g' Hg'. rt. intros. cbn [fst]. mbs Hg'.
    - bp; [apply gz_fetch_MR; exact H|]. intros [ga ra] Ha. cbn [fst] in Ha. cbv beta iota.
      dif; rt; intros; exact Ha. }
  intros [[g1 r] stop] H1. cbn [fst] in H1. cbv beta iota.
  destruct stop; [rt; intros; exact H1|]. dif; [rt; intros; exact H1| apply IH; exact H1].
Qed.

Lemma gz_skip_pending_MR : forall (g : G), MBg g -> mspecT T (gz_skip_pending ops1 gfuel g) (fun r _ _ _ _ => MBg (fst r)).
Proof.
  intros g H. unfold gz_skip_pending, gz_skip.
  dif; [apply gz_skip_loop_MR; exact H| rt; intros; exact H].
Qed.

Lemma gz_read_loop_MR : forall n (g : G) len acc, MBg g ->
  mspecT T (gz_read_loop ops1 gfuel n g len acc) (fun r _ _ _ _ => MBg (fst (fst r))).
Proof.
  induction n as [|n IH]; intros g len acc H; cbn [gz_read_loop]; [un|]. cbv zeta.
  dif.
  { (* the copy from [out]; 1.4: a deferred error stops the loop after it *)
    dif; [rt; intros; cbn [fst]; mbs H| apply IH; mbs H]. }
  dif.
  { (* zlib 1.4: the end of input inside a gzip member raises "unexpected end of file" *)
    apply mb_bind_pure with (R := MBg).
    - dif; [apply gz_error_MB; [exact H| lit_short]| rt; intros; exact H].
    - intros g' Hg'. rt. intros. exact Hg'. }
  dif.
  { bp; [apply gz_fetch_MR; exact H|]. intros [g1 r1] H1. cbn [fst] in H1. cbv beta iota.
    dif; [rt; intros; exact H1| apply IH; exact H1]. }
  dif.
  - (* zlib 1.4: the bytes a direct load read count even on a failure *)
    bp; [apply gz_load_MR; exact H|]. intros [[g1 got] r1] H1. cbn [fst] in H1. cbv beta iota. cbv zeta.
    dif; [rt; intros; cbn [fst]; mbs H1| apply IH; mbs H1].
  - bp; [apply gz_decomp_MR; mbs H|]. intros [[g1 got] r1] H1. cbn [fst] in H1. cbv beta iota. cbv zeta.
    dif; [rt; intros; cbn [fst]; mbs H1| apply IH; mbs H1].
Qed.

Lemma gz_read_MR : forall (g : G) len, MBg g -> mspecT T (gz_read ops1 gfuel g len) (fun r _ _ _ _ => MBg (fst r)).
Proof.
  intros g len H. unfold gz_read.
  destruct (len =? 0); [rt; intros; exact H|].
  bp; [apply gz_skip_pending_MR; exact H|]. intros [g1 r1] H1. cbn [fst] in H1. cbv beta iota.
  destruct (r1 =? -1); [rt; intros; exact H1|].
  bp; [apply gz_read_loop_MR; exact H1|]. intros [[g2 got] lft] H2. cbn [fst] in H2. cbv beta iota.
  rt. intros. cbn [fst]. destruct (_ && _); [mbs H2| exact H2].
Qed.

(* zlib 1.4: a reading API entry clears a stall first (gz_error(state, Z_OK, NULL)) *)
Lemma read_unstall_MR : forall (g : G), MBg g -> mspecT T (read_unstall ops1 g) (fun g' _ _ _ _ => MBg g').
Proof.
  intros g H. unfold read_unstall.
  dif; [apply gz_error_MB; [exact H| intros ? E; discriminate E]| rt; intros; exact H].
Qed.

Lemma gzread_MR : forall (f : option G) len, MBo f ->
  mspecT T (gzread ops1 gfuel f len) (fun r _ _ _ _ => MBo (fst (fst r))).
Proof.
  intros [g|] len H; unfold gzread; [|rt; intros; exact I].
  change (MBg g) in H.
  destruct (not_reading g); [rt; intros; exact H|].
  apply mb_bind_pure with (R := MBg); [apply read_unstall_MR; exact H|]. intros g0 H0.
  destruct (len >? INT_MAX).
  - (* zlib 1.4: a pending serious error is kept *)
    apply mb_bind_pure with (R := MBg).
    + dif; [apply gz_error_MB; [exact H0| lit_short]| rt; intros; exact H0].
    + intros g' H'. rt. intros. exact H'.
  - bp; [apply gz_read_MR; exact H0|]. intros [g1 got] H1. cbn [fst] in H1. cbv beta iota zeta.
    dif; [rt; intros; exact H1|].
    dif; [|rt; intros; exact H1].
    (* zlib 1.4: a stall after some input but no output *)
    apply mb_bind_pure with (R := MBg);
      [apply gz_error_MB; [exact H1| intros ? E; injection E as <-; apply (strerr_short vsnprintf)]|].
    intros g' H'. rt. intros. exact H'.
Qed.

(** On a [Pn ne] path, gzread's handle meets [MBo] when its argument does. *)
Lemma MB_READ_U : forall (f : option G) len s mo w tr r s' mo' w', MBo f ->
  wpathP (Pn ne) (gzread ops1 gfuel f len s) mo w tr (Ok (r, s')) mo' w' -> MBo (fst (fst r)).
Proof.
  intros f len s mo w tr r s' mo' w' H Hp.
  pose proof (gzread_MR f len H s mo w [] I) as Htw.
  exact (twfW_wpathP ne (fun _ => True) _ mo w [] _ tr (r, s') mo' w' Htw Hp).
Qed.

End MR.
