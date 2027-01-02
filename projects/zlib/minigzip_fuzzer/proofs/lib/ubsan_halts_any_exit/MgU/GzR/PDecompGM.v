(*        2026-11-12 (minigzip at zlib 1.4): REWRITTEN for the 1.4 model of gz_decomp (Gz/GzRead.v gz_decomp_loop /
   gz_decomp; gzread.c 1.4 l.187-247).         's 1.3.1 text (md5 65d1fa4f25c658bee4c12c71864bec5a) stated the 1.3.1
   round twice (one text per destination): (g, acc, r, fin), a failure out with -1 and no tail.  At 1.4 a round
   answers (g, acc, rc) with rc = C's [ret]; any output clears [junk]; end of input raises "unexpected end of file"
   only without [again]; Z_DATA_ERROR with junk = 1 is trailing garbage (how = LOOK, eof, avail_in = 0, Z_OK); and
   gz_decomp's tail runs after every exit.  The round is stated ONCE, for both destinations, by the model's own
   [user] flag ([gd_g3] / [gd_acc]).  The two generic steps [pfdm_gbind] / [pfdm_gret] are stated here (they were
   GzR/PFetchGM's pfm_gbind / pfm_gret, the only things this text took from it), so this text no longer imports
   PFetchGM. *)
(** * GzR.PDecompGM — the model side of gz_decomp's walk (zlib 1.4), for both destinations

    - [gd_g3] / [gd_acc] / [gd_g4]: the handle and the collected bytes after one inflate call (to [out], or to the
      caller's buffer), and the junk rule;
    - [gd_after]: what one round of [GzRead.gz_decomp_loop] does after its gz_avail (or none): out with [g_err] after
      a failed gz_avail; at end of input the BUF arm's gz_error, or nothing when [again] is set, and out with the
      previous answer; else inflate and [gd_infl]: by inflate's result an error arm's gz_error, the
      trailing-garbage exit, the next round, or out;
    - [pfdm_avail] / [pfdm_noavail]: a round, with or without gz_avail;
    - [gdtail], [gdres], [pfdm_decomp]: gz_decomp from its loop's result (x.have; x.next for [out]; junk = 0 and
      how = LOOK after Z_STREAM_END; 0 or -1). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Import ListNotations.
Open Scope Z_scope.

Section DecompM.
Context {St ptr DS IS : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.

Local Notation R := (G * list Z * Z)%type.

Lemma pfdm_gbind : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pfdm_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

(** Any decompressed data marks the member as a real gzip stream: junk = 0 once avail_out is below [had]. *)
Definition gd_g4 (had : Z) (g3 : G) : G := if s_aout (g_strm g3) <? had then set_junk 0 g3 else g3.

(** The handle after one inflate call of a round: the output put into [out] (user = false), or avail_out down by
    the output with [out] untouched (user = true). *)
Definition gd_g3 (user : bool) (g1 : G) (is' : IS) (used : Z) (outb : list Z) : G :=
  if user
  then set_aout (s_aout (g_strm (in_advance used (set_z (ZInf is') g1))) - zlen outb)
         (in_advance used (set_z (ZInf is') g1))
  else out_put outb (in_advance used (set_z (ZInf is') g1)).

(** The bytes collected for the caller's buffer (user = true only). *)
Definition gd_acc (user : bool) (acc outb : list Z) : list Z := if user then acc ++ outb else acc.

(** A round after inflate returned [res]. *)
Definition gd_infl (user : bool) (n : nat) (acc : list Z) (had : Z) (g1 : G) (Q : R -> St -> machine_state -> Prop)
    (res : IS * Z * list Z * Z * option (list Z)) (s' : St) (ms' : machine_state) : Prop :=
  let '(is', used, outb, rc, zmsg) := res in
  ((rc = Z_STREAM_ERROR \/ rc = Z_NEED_DICT) ->
     implM usegs (gz_error gops (gd_g4 had (gd_g3 user g1 is' used outb)) Z_STREAM_ERROR (Some msg_inflate_corrupt)) s'
       (fun g' s'' ms'' => evt usegs (Q (g', gd_acc user acc outb, rc) s'') ms'') ms')
  /\ (rc = Z_MEM_ERROR ->
     implM usegs (gz_error gops (gd_g4 had (gd_g3 user g1 is' used outb)) Z_MEM_ERROR (Some msg_out_of_memory)) s'
       (fun g' s'' ms'' => evt usegs (Q (g', gd_acc user acc outb, rc) s'') ms'') ms')
  /\ (rc = Z_DATA_ERROR -> g_junk (gd_g4 had (gd_g3 user g1 is' used outb)) = 1 ->
     evt usegs (Q (set_how LOOK (set_eof 1 (set_ain 0 (gd_g4 had (gd_g3 user g1 is' used outb)))),
                   gd_acc user acc outb, Z_OK) s') ms')
  /\ (rc = Z_DATA_ERROR -> g_junk (gd_g4 had (gd_g3 user g1 is' used outb)) <> 1 ->
     implM usegs (gz_error gops (gd_g4 had (gd_g3 user g1 is' used outb)) Z_DATA_ERROR
                    (Some (match zmsg with Some m => m | None => msg_data_error end))) s'
       (fun g' s'' ms'' => evt usegs (Q (g', gd_acc user acc outb, rc) s'') ms'') ms')
  /\ (rc <> Z_STREAM_ERROR -> rc <> Z_NEED_DICT -> rc <> Z_MEM_ERROR -> rc <> Z_DATA_ERROR ->
      s_aout (g_strm (gd_g4 had (gd_g3 user g1 is' used outb))) <> 0 -> rc <> Z_STREAM_END ->
      implM usegs (gz_decomp_loop gops gfuel n (gd_g4 had (gd_g3 user g1 is' used outb)) user (gd_acc user acc outb)
                     had rc) s' Q ms')
  /\ (rc <> Z_STREAM_ERROR -> rc <> Z_NEED_DICT -> rc <> Z_MEM_ERROR -> rc <> Z_DATA_ERROR ->
      (s_aout (g_strm (gd_g4 had (gd_g3 user g1 is' used outb))) = 0 \/ rc = Z_STREAM_END) ->
      evt usegs (Q (gd_g4 had (gd_g3 user g1 is' used outb), gd_acc user acc outb, rc) s') ms').

(** A round after its gz_avail (or none) gave [(g1, r1)]; [rprev] is the previous answer. *)
Definition gd_after (user : bool) (n : nat) (acc : list Z) (had rprev : Z) (g1 : G) (r1 : Z) (s : St)
    (Q : R -> St -> machine_state -> Prop) (ms : machine_state) : Prop :=
  (r1 = -1 -> evt usegs (Q (g1, acc, g_err g1) s) ms)
  /\ (r1 <> -1 -> s_ain (g_strm g1) = 0 -> g_again g1 = 0 ->
      implM usegs (gz_error gops g1 Z_BUF_ERROR (Some msg_unexpected_eof)) s
        (fun g' s' ms' => evt usegs (Q (g', acc, rprev) s') ms') ms)
  /\ (r1 <> -1 -> s_ain (g_strm g1) = 0 -> g_again g1 <> 0 -> evt usegs (Q (g1, acc, rprev) s) ms)
  /\ (r1 <> -1 -> s_ain (g_strm g1) <> 0 -> forall is, s_z (g_strm g1) = ZInf is ->
      implM usegs (gi_inflate gops is (in_avail g1) (s_aout (g_strm g1))) s (gd_infl user n acc had g1 Q) ms).

(** The dispatch on inflate's result, on the model's text with the round's handle and bytes named. *)
Lemma pfdm_dispatch : forall user n acc had (g1 : G) is' used outb rc zmsg s' Q ms',
  gd_infl user n acc had g1 Q (is', used, outb, rc, zmsg) s' ms' ->
  implM usegs
    (if (rc =? Z_STREAM_ERROR) || (rc =? Z_NEED_DICT) then
       gbind gops (gz_error gops (gd_g4 had (gd_g3 user g1 is' used outb)) Z_STREAM_ERROR (Some msg_inflate_corrupt))
         (fun g' => gret gops (g', gd_acc user acc outb, rc))
     else if rc =? Z_MEM_ERROR then
       gbind gops (gz_error gops (gd_g4 had (gd_g3 user g1 is' used outb)) Z_MEM_ERROR (Some msg_out_of_memory))
         (fun g' => gret gops (g', gd_acc user acc outb, rc))
     else if rc =? Z_DATA_ERROR then
       if g_junk (gd_g4 had (gd_g3 user g1 is' used outb)) =? 1
       then gret gops (set_how LOOK (set_eof 1 (set_ain 0 (gd_g4 had (gd_g3 user g1 is' used outb)))),
                       gd_acc user acc outb, Z_OK)
       else
         gbind gops (gz_error gops (gd_g4 had (gd_g3 user g1 is' used outb)) Z_DATA_ERROR
                       (Some (match zmsg with Some m => m | None => msg_data_error end)))
           (fun g' => gret gops (g', gd_acc user acc outb, rc))
     else if negb (s_aout (g_strm (gd_g4 had (gd_g3 user g1 is' used outb))) =? 0) && negb (rc =? Z_STREAM_END)
     then gz_decomp_loop gops gfuel n (gd_g4 had (gd_g3 user g1 is' used outb)) user (gd_acc user acc outb) had rc
     else gret gops (gd_g4 had (gd_g3 user g1 is' used outb), gd_acc user acc outb, rc)) s' Q ms'.
Proof.
  intros user n acc had g1 is' used outb rc zmsg s' Q ms' K.
  unfold gd_infl in K. cbv beta iota zeta in K.
  set (g4 := gd_g4 had (gd_g3 user g1 is' used outb)) in *.
  destruct K as (K1 & K2 & K3t & K3 & K4 & K5).
  destruct (Z.eq_dec rc Z_STREAM_ERROR) as [E1|N1]; [| destruct (Z.eq_dec rc Z_NEED_DICT) as [E2|N2]].
  - replace (rc =? Z_STREAM_ERROR) with true by (symmetry; apply Z.eqb_eq; exact E1). cbn [orb].
    apply pfdm_gbind. eapply implM_mono; [exact (K1 (or_introl E1))|].
    intros g' s'' ms'' Hq. apply pfdm_gret. exact Hq.
  - replace (rc =? Z_NEED_DICT) with true by (symmetry; apply Z.eqb_eq; exact E2). rewrite orb_true_r.
    apply pfdm_gbind. eapply implM_mono; [exact (K1 (or_intror E2))|].
    intros g' s'' ms'' Hq. apply pfdm_gret. exact Hq.
  - replace (rc =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N1).
    replace (rc =? Z_NEED_DICT) with false by (symmetry; apply Z.eqb_neq; exact N2). cbn [orb].
    destruct (Z.eq_dec rc Z_MEM_ERROR) as [E3|N3].
    + replace (rc =? Z_MEM_ERROR) with true by (symmetry; apply Z.eqb_eq; exact E3).
      apply pfdm_gbind. eapply implM_mono; [exact (K2 E3)|].
      intros g' s'' ms'' Hq. apply pfdm_gret. exact Hq.
    + replace (rc =? Z_MEM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N3).
      destruct (Z.eq_dec rc Z_DATA_ERROR) as [E4|N4].
      * replace (rc =? Z_DATA_ERROR) with true by (symmetry; apply Z.eqb_eq; exact E4).
        destruct (Z.eq_dec (g_junk g4) 1) as [Ej|Ej].
        -- rewrite Ej, Z.eqb_refl. apply pfdm_gret. exact (K3t E4 Ej).
        -- replace (g_junk g4 =? 1) with false by (symmetry; apply Z.eqb_neq; exact Ej).
           apply pfdm_gbind. eapply implM_mono; [exact (K3 E4 Ej)|].
           intros g' s'' ms'' Hq. apply pfdm_gret. exact Hq.
      * replace (rc =? Z_DATA_ERROR) with false by (symmetry; apply Z.eqb_neq; exact N4).
        destruct (Z.eq_dec (s_aout (g_strm g4)) 0) as [E5|N5].
        -- rewrite E5. cbn [Z.eqb negb andb]. apply pfdm_gret. exact (K5 N1 N2 N3 N4 (or_introl E5)).
        -- replace (s_aout (g_strm g4) =? 0) with false by (symmetry; apply Z.eqb_neq; exact N5).
           destruct (Z.eq_dec rc Z_STREAM_END) as [E6|N6].
           ++ replace (rc =? Z_STREAM_END) with true by (symmetry; apply Z.eqb_eq; exact E6).
              cbn [negb andb]. apply pfdm_gret. exact (K5 N1 N2 N3 N4 (or_intror E6)).
           ++ replace (rc =? Z_STREAM_END) with false by (symmetry; apply Z.eqb_neq; exact N6).
              cbn [negb andb]. exact (K4 N1 N2 N3 N4 N5 N6).
Qed.

Lemma pfdm_after : forall user n acc had rprev (g1 : G) r1 s Q ms,
  (s_ain (g_strm g1) <> 0 -> exists is, s_z (g_strm g1) = ZInf is) ->
  gd_after user n acc had rprev g1 r1 s Q ms ->
  implM usegs (if r1 =? -1 then gret gops (g1, acc, g_err g1)
               else if s_ain (g_strm g1) =? 0 then
                 gbind gops (if g_again g1 =? 0 then gz_error gops g1 Z_BUF_ERROR (Some msg_unexpected_eof)
                             else gret gops g1)
                   (fun g' => gret gops (g', acc, rprev))
               else
                 match s_z (g_strm g1) with
                 | ZInf is =>
                     gbind gops (gi_inflate gops is (in_avail g1) (s_aout (g_strm g1)))
                       (fun q => let '(is', used, outb, rc, zmsg) := q in
                        let g2 := in_advance used (set_z (ZInf is') g1) in
                        let '(g3, acc') :=
                          if user then (set_aout (s_aout (g_strm g2) - zlen outb) g2, acc ++ outb)
                          else (out_put outb g2, acc) in
                        let g4 := if s_aout (g_strm g3) <? had then set_junk 0 g3 else g3 in
                        if (rc =? Z_STREAM_ERROR) || (rc =? Z_NEED_DICT) then
                          gbind gops (gz_error gops g4 Z_STREAM_ERROR (Some msg_inflate_corrupt))
                            (fun g' => gret gops (g', acc', rc))
                        else if rc =? Z_MEM_ERROR then
                          gbind gops (gz_error gops g4 Z_MEM_ERROR (Some msg_out_of_memory))
                            (fun g' => gret gops (g', acc', rc))
                        else if rc =? Z_DATA_ERROR then
                          if g_junk g4 =? 1 then gret gops (set_how LOOK (set_eof 1 (set_ain 0 g4)), acc', Z_OK)
                          else
                            gbind gops (gz_error gops g4 Z_DATA_ERROR
                                          (Some (match zmsg with Some m => m | None => msg_data_error end)))
                              (fun g' => gret gops (g', acc', rc))
                        else if negb (s_aout (g_strm g4) =? 0) && negb (rc =? Z_STREAM_END)
                        then gz_decomp_loop gops gfuel n g4 user acc' had rc
                        else gret gops (g4, acc', rc))
                 | _ => gunr gops
                 end) s Q ms.
Proof.
  intros user n acc had rprev g1 r1 s Q ms Hz (H1 & H2 & H2' & H3).
  destruct (Z.eq_dec r1 (-1)) as [Er|Er].
  - subst r1. replace (-1 =? -1) with true by reflexivity. apply pfdm_gret. exact (H1 eq_refl).
  - replace (r1 =? -1) with false by (symmetry; apply Z.eqb_neq; exact Er).
    destruct (Z.eq_dec (s_ain (g_strm g1)) 0) as [Ea|Ea].
    + rewrite Ea, Z.eqb_refl. apply pfdm_gbind.
      destruct (Z.eq_dec (g_again g1) 0) as [Eg|Eg].
      * rewrite Eg, Z.eqb_refl. eapply implM_mono; [exact (H2 Er Ea Eg)|].
        intros g' s' ms' Hq. apply pfdm_gret. exact Hq.
      * replace (g_again g1 =? 0) with false by (symmetry; apply Z.eqb_neq; exact Eg).
        apply pfdm_gret. apply evt_done. cbv beta. apply pfdm_gret. exact (H2' Er Ea Eg).
    + replace (s_ain (g_strm g1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ea).
      destruct (Hz Ea) as (is & Ez). rewrite Ez.
      apply pfdm_gbind. eapply implM_mono; [exact (H3 Er Ea is Ez)|].
      intros [[[[is' used] outb] rc] zmsg] s' ms' K.
      destruct user; cbv beta iota zeta.
      * exact (pfdm_dispatch true n acc had g1 is' used outb rc zmsg s' Q ms' K).
      * exact (pfdm_dispatch false n acc had g1 is' used outb rc zmsg s' Q ms' K).
Qed.

(** A round with avail_in = 0: gz_avail first. *)
Lemma pfdm_avail : forall user n acc had rprev (g : G) s Q ms, s_ain (g_strm g) = 0 ->
  implM usegs (gz_avail gops gfuel g) s
    (fun z s' ms' => (s_ain (g_strm (fst z)) <> 0 -> exists is, s_z (g_strm (fst z)) = ZInf is)
                     /\ gd_after user n acc had rprev (fst z) (snd z) s' Q ms') ms ->
  implM usegs (gz_decomp_loop gops gfuel (S n) g user acc had rprev) s Q ms.
Proof.
  intros user n acc had rprev g s Q ms Ea H. cbn [gz_decomp_loop]. rewrite Ea, Z.eqb_refl. apply pfdm_gbind.
  eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' [Hz Ha]. cbn [fst snd] in Hz, Ha. cbv beta iota.
  exact (pfdm_after user n acc had rprev g1 r1 s' Q ms' Hz Ha).
Qed.

(** A round with input: inflate at once. *)
Lemma pfdm_noavail : forall user n acc had rprev (g : G) s Q ms, s_ain (g_strm g) <> 0 ->
  (exists is, s_z (g_strm g) = ZInf is) -> gd_after user n acc had rprev g 0 s Q ms ->
  implM usegs (gz_decomp_loop gops gfuel (S n) g user acc had rprev) s Q ms.
Proof.
  intros user n acc had rprev g s Q ms Ea Hz Ha. cbn [gz_decomp_loop].
  replace (s_ain (g_strm g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ea).
  apply pfdm_gbind. apply pfdm_gret. apply evt_done. cbv beta iota.
  exact (pfdm_after user n acc had rprev g 0 s Q ms (fun _ => Hz) Ha).
Qed.

(** No fuel: the model is undefined, nothing to show. *)
Lemma pfdm_nofuel : forall user acc had rprev (g : G) s Q ms,
  implM usegs (gz_decomp_loop gops gfuel O g user acc had rprev) s Q ms.
Proof. intros user acc had rprev g s Q ms. cbn [gz_decomp_loop]. rewrite gunr_munr. apply implM_unr. Qed.

(** gz_decomp's result from the loop's answer: 0 after Z_STREAM_END or Z_OK, -1 otherwise. *)
Definition gdres (rc : Z) : Z := if rc =? Z_STREAM_END then 0 else if rc =? Z_OK then 0 else -1.

(** gz_decomp's tail, run after every exit of the loop: x.have = what was produced; x.next = where it starts in
    [out] (user = false only); after Z_STREAM_END junk = 0 and how = LOOK. *)
Definition gdtail (user : bool) (had : Z) (g1 : G) (rc : Z) : G :=
  if rc =? Z_STREAM_END
  then set_how LOOK (set_junk 0
         (if user then set_have (had - s_aout (g_strm g1)) g1
          else set_xnext (s_nout (g_strm (set_have (had - s_aout (g_strm g1)) g1)) - (had - s_aout (g_strm g1)))
                 (set_have (had - s_aout (g_strm g1)) g1)))
  else if user then set_have (had - s_aout (g_strm g1)) g1
       else set_xnext (s_nout (g_strm (set_have (had - s_aout (g_strm g1)) g1)) - (had - s_aout (g_strm g1)))
              (set_have (had - s_aout (g_strm g1)) g1).

Lemma pfdm_decomp : forall user (g : G) s Q ms,
  implM usegs (gz_decomp_loop gops gfuel gfuel g user [] (s_aout (g_strm g)) Z_OK) s
    (fun res s' ms' =>
       evt usegs (Q (gdtail user (s_aout (g_strm g)) (fst (fst res)) (snd res), snd (fst res), gdres (snd res)) s')
         ms')
    ms ->
  implM usegs (gz_decomp gops gfuel g user) s Q ms.
Proof.
  intros user g s Q ms H. unfold gz_decomp. cbv zeta. apply pfdm_gbind. eapply implM_mono; [exact H|].
  intros [[g1 acc] rc] s' ms' H1. cbn [fst snd] in H1. cbv beta iota zeta.
  unfold gdtail, gdres in H1. revert H1.
  destruct (rc =? Z_STREAM_END); intros H1; apply pfdm_gret; exact H1.
Qed.

End DecompM.
