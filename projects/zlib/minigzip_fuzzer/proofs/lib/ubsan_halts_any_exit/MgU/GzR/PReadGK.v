(** * MgU.GzR.PReadGK — the kit of gz_read's walk at zlib 1.4 on minigzip's UBSan image MU: FIRST PARTS, the model
      and the relation lemma (             S3, 2026-11-13).  The plain kit GzR/PReadGK (S6's, union u6) is this
      text's donor:
    - its handle lemmas (Section Handles: [pr_upd], [ps_upd], [ps_end] and their gz_ok / er_rd / gz_fields facts)
      name no image and are USED FROM IT ([Require Import] below), not copied;
    - its 1.4 model lemmas ([pr_read_have] / [_end] / [_fetch] / [_copy] / [_gzip], [pr_skip_have] / [_end] /
      [_fetch], [pr_model_read], [pr_fin] and the four [pr_implM_*]) and [pr_rel_hd], [pr_rd_same], [pr_used0],
      [pr_zs_out] are over [psegs] and its class [RCtx]: they are restated here over [usegs] and section
      variables (the plain text's lines 484-661 and 663-770, the image renamed: s3/edits/pread-k1).
    STILL OWED for MU's gz_read P level (MgU/GzR/PReadG is the 1.3.1 text): the context (the plain's [RCtx] with
    MU's stack premises: gz_read's frame is 80 bytes, gz_load and gz_skip run out of line under it), the
    invariant and its lemmas at that frame, the COPY arm over MgU.GzR.RLoad, the skip arm over MgU.GzR.RSkip, the
    main walk. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Exec Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzFrame GzContracts GzEnvLaws
  GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require Import GzCall GzKeep GzHead14 GzErrno14.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import GiKit.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import GzReadContracts GzRFrame GzReadCalls GzReadContractsG
  GzReadCallsG GzReadContractsGN GzReadContractsGNr.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require GzContractsRs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzR Require Import PReadGK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation mem := (word -> option byte).

Section ReadMU.
Context {St ptr DS IS Cl : Type}.
Local Notation G := (gzst ptr DS IS).
Variable gops : gz_ops (@M St) ptr DS IS.
Hypothesis gret_mret : forall (A : Type) (a : A), gret gops a = mret a.
Hypothesis gbind_mbind : forall (A B : Type) (x : @M St A) (f : A -> @M St B), gbind gops x f = mbind x f.
Hypothesis gunr_munr : forall (A : Type), gunr gops (A:=A) = @munr St A.
Variable gfuel : nat.

Lemma pr_implM_gbind' : forall {A B} (x : @M St A) (f : A -> @M St B) s Q ms,
  implM usegs x s (fun a s' ms' => implM usegs (f a) s' Q ms') ms -> implM usegs (gbind gops x f) s Q ms.
Proof. intros A B x f s Q ms H. rewrite gbind_mbind. eapply implM_bind; [exact H|]. intros a s' ms' H'. exact H'. Qed.

Lemma pr_implM_gret : forall {A} (a : A) s Q ms, evt usegs (Q a s) ms -> implM usegs (gret gops a) s Q ms.
Proof. intros A a s Q ms H. rewrite gret_mret. apply implM_ret. exact H. Qed.

Lemma pr_implM_gunr : forall {A} s (Q : A -> St -> machine_state -> Prop) ms, implM usegs (gunr gops (A:=A)) s Q ms.
Proof. intros A s Q ms. rewrite gunr_munr. apply implM_unr. Qed.

Lemma pr_implM_of_evt : forall {A} (x : @M St A) s Q ms, evt usegs (fun ms' => implM usegs x s Q ms') ms ->
  implM usegs x s Q ms.
Proof. intros A x s Q ms H. eapply implM_evt; [exact H|]. intros ms' H'. exact H'. Qed.

(** gz_read's result from its loop's: [past] set when bytes were still wanted at the end of the file. *)
Definition pr_fin (x : G * list Z * Z) : G * list Z :=
  (if negb (snd x =? 0) && negb (g_eof (fst (fst x)) =? 0) then set_past 1 (fst (fst x)) else fst (fst x),
   snd (fst x)).

(** The copy loop's arms. *)
Lemma pr_read_have : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) <> 0 ->
  (if (len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)
   then evt usegs (Q (pr_upd g (Z.min len (x_have (g_x g))),
                      acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))),
                      len - Z.min len (x_have (g_x g))) s) ms
   else implM usegs (gz_read_loop gops gfuel n (pr_upd g (Z.min len (x_have (g_x g))))
                       (len - Z.min len (x_have (g_x g)))
                       (acc ++ lsub (b_data (g_out g)) (x_next (g_x g)) (Z.min len (x_have (g_x g))))) s Q ms) ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh H. cbn [gz_read_loop].
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv beta iota zeta. unfold pr_upd in H. cbn [g_err set_pos set_have set_xnext set_x].
  revert H. destruct ((len - Z.min len (x_have (g_x g)) =? 0) || negb (g_err g =? Z_OK)); intros H;
    [apply pr_implM_gret; exact H| exact H].
Qed.

Lemma pr_read_end : forall n (g : G) len acc s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM usegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt usegs (Q (g', acc, len) s') ms') ms ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hh He Ha H. cbn [gz_read_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'. apply pr_implM_gret. exact H'.
Qed.

(** [out] empty and not at the end ([eof = 0] or input pending): the copy loop's three arms. *)
Lemma pr_notend : forall g : G, (g_eof g = 0 \/ s_ain (g_strm g) <> 0) ->
  negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0) = false.
Proof.
  intros g [E|E]; [rewrite E; reflexivity|]. rewrite (proj2 (Z.eqb_neq _ _) E). apply andb_false_r.
Qed.

Lemma pr_read_fetch : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 ->
  (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> (g_how g = LOOK \/ len < g_size g * 2) ->
  implM usegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt usegs (Q (fst r, acc, len) s') ms'
                     else implM usegs (gz_read_loop gops gfuel n (fst r) len acc) s' Q ms') ms ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh He Hw H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He).
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with true
    by (destruct Hw as [E|E]; [rewrite E; reflexivity| symmetry; apply orb_true_iff; right; apply Z.ltb_lt; exact E]).
  cbv beta iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)); [apply pr_implM_gret; exact H'| exact H'].
Qed.

(** [how = COPY], [len >= 2 * size]: gz_load into the caller's buffer; the bytes read count on a failure too. *)
Lemma pr_read_copy : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 ->
  (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g = COPY -> g_size g * 2 <= len ->
  implM usegs (gz_load gops gfuel g len) s
    (fun r s' ms' =>
       if (len - zlen (snd (fst r)) =? 0) || (snd r =? -1)
       then evt usegs (Q (set_pos (x_pos (g_x (fst (fst r))) + zlen (snd (fst r))) (fst (fst r)), acc ++ snd (fst r),
                          len - zlen (snd (fst r))) s') ms'
       else implM usegs (gz_read_loop gops gfuel n (set_pos (x_pos (g_x (fst (fst r))) + zlen (snd (fst r))) (fst (fst r)))
                           (len - zlen (snd (fst r))) (acc ++ snd (fst r))) s' Q ms') ms ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh He Hw Hn H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He).
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with false
    by (rewrite Hw, (proj2 (Z.ltb_ge _ _) Hn); reflexivity).
  replace (g_how g =? COPY) with true by (rewrite Hw; reflexivity).
  cbv beta iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [[g1 got] r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota zeta. destruct ((len - zlen got =? 0) || (r1 =? -1)); [apply pr_implM_gret; exact H'| exact H'].
Qed.

(** [how = GZIP], [len >= 2 * size]: gz_decomp into the caller's buffer; x.have = 0 after both results. *)
Lemma pr_read_gzip : forall n (g : G) len acc s Q ms, 0 < len < 2 ^ 31 -> x_have (g_x g) = 0 ->
  (g_eof g = 0 \/ s_ain (g_strm g) <> 0) -> g_how g <> LOOK -> g_how g <> COPY -> g_size g * 2 <= len ->
  implM usegs (gz_decomp gops gfuel (set_aout len g) true) s
    (fun r s' ms' =>
       if (len - x_have (g_x (fst (fst r))) =? 0) || (snd r =? -1)
       then evt usegs (Q (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r))))
                            (set_have 0 (fst (fst r))), acc ++ snd (fst r), len - x_have (g_x (fst (fst r)))) s') ms'
       else implM usegs (gz_read_loop gops gfuel n
                           (set_pos (x_pos (g_x (fst (fst r))) + x_have (g_x (fst (fst r)))) (set_have 0 (fst (fst r))))
                           (len - x_have (g_x (fst (fst r)))) (acc ++ snd (fst r))) s' Q ms') ms ->
  implM usegs (gz_read_loop gops gfuel (S n) g len acc) s Q ms.
Proof.
  intros n g len acc s Q ms Hl Hh He Hw Hc Hs H. cbn [gz_read_loop]. cbv zeta.
  replace (Z.min len UINT_MAX) with len by (unfold UINT_MAX; lia).
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He).
  replace ((g_how g =? LOOK) || (len <? g_size g * 2)) with false
    by (symmetry; apply orb_false_iff; split; [apply Z.eqb_neq; exact Hw| apply Z.ltb_ge; lia]).
  replace (g_how g =? COPY) with false by (symmetry; apply Z.eqb_neq; exact Hc).
  cbv beta iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [[g1 got] r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota zeta.
  destruct ((len - x_have (g_x g1) =? 0) || (r1 =? -1)); [apply pr_implM_gret; exact H'| exact H'].
Qed.

(** The skip loop's arms. *)
Lemma pr_skip_have : forall n (g : G) s Q ms, x_have (g_x g) <> 0 ->
  (if g_skip (gz_skip_have g) =? 0 then evt usegs (Q (gz_skip_have g, 0) s) ms
   else implM usegs (gz_skip_loop gops gfuel n (gz_skip_have g)) s Q ms) ->
  implM usegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh H. cbn [gz_skip_loop].
  replace (negb (x_have (g_x g) =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) Hh); reflexivity).
  cbv iota. apply pr_implM_gbind'. apply pr_implM_gret. apply evt_done. cbv beta iota.
  destruct (g_skip (gz_skip_have g) =? 0); [apply pr_implM_gret; exact H| exact H].
Qed.

Lemma pr_skip_end : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> g_eof g <> 0 -> s_ain (g_strm g) = 0 ->
  implM usegs (if (g_how g =? GZIP) && (g_err g =? Z_OK) then gz_error gops g Z_BUF_ERROR (Some msg_unexpected_eof)
               else gret gops g) s
    (fun g' s' ms' => evt usegs (Q (ps_end g', 0) s') ms') ms ->
  implM usegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He Ha H. cbn [gz_skip_loop].
  rewrite Hh, Ha. replace (negb (g_eof g =? 0)) with true by (rewrite (proj2 (Z.eqb_neq _ _) He); reflexivity).
  cbn [negb andb orb Z.eqb]. cbv beta iota zeta.
  apply pr_implM_gbind'. apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros g' s' ms' H'.
  apply pr_implM_gret. apply evt_done. cbv beta iota. apply pr_implM_gret. exact H'.
Qed.

Lemma pr_skip_fetch : forall n (g : G) s Q ms, x_have (g_x g) = 0 -> (g_eof g = 0 \/ s_ain (g_strm g) <> 0) ->
  implM usegs (gz_fetch gops gfuel g) s
    (fun r s' ms' => if (snd r =? -1) && (x_have (g_x (fst r)) =? 0) then evt usegs (Q (fst r, -1) s') ms'
                     else if g_skip (fst r) =? 0 then evt usegs (Q (fst r, 0) s') ms'
                     else implM usegs (gz_skip_loop gops gfuel n (fst r)) s' Q ms') ms ->
  implM usegs (gz_skip_loop gops gfuel (S n) g) s Q ms.
Proof.
  intros n g s Q ms Hh He H. cbn [gz_skip_loop].
  rewrite Hh. cbn [negb Z.eqb]. rewrite (pr_notend g He). cbv beta iota zeta.
  apply pr_implM_gbind'. apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'.
  cbn [fst snd] in H'. cbv beta iota.
  destruct ((r1 =? -1) && (x_have (g_x g1) =? 0)).
  - apply pr_implM_gret. apply evt_done. cbv beta iota. apply pr_implM_gret. exact H'.
  - apply pr_implM_gret. apply evt_done. cbv beta iota.
    destruct (g_skip g1 =? 0); [apply pr_implM_gret; exact H'| exact H'].
Qed.

Lemma pr_model_read : forall (g : G) len s Q ms, len <> 0 ->
  implM usegs (gz_skip_pending gops gfuel g) s
    (fun r s' ms' => if snd r =? -1 then evt usegs (Q (fst r, []) s') ms'
                     else implM usegs (gz_read_loop gops gfuel gfuel (fst r) len []) s'
                            (fun x s'' ms'' => evt usegs (Q (pr_fin x) s'') ms'') ms') ms ->
  implM usegs (gz_read gops gfuel g len) s Q ms.
Proof.
  intros g len s Q ms Hl H. unfold gz_read.
  replace (len =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hl). cbv iota.
  apply pr_implM_gbind'. eapply implM_mono; [exact H|]. intros [g1 r1] s' ms' H'. cbn [fst snd] in H'.
  cbv beta iota. destruct (r1 =? -1); [apply pr_implM_gret; exact H'|].
  apply pr_implM_gbind'. eapply implM_mono; [exact H'|]. intros [[g2 got] lft] s'' ms'' H''.
  cbv beta iota. apply pr_implM_gret. exact H''.
Qed.

(* ------------------------------------------------------------------------- *)
(* The relation: its parameters (as the plain kit's class RCtx names them)   *)
(* ------------------------------------------------------------------------- *)

Variable addr : ptr -> Z.
Variable zrd : bool -> mem -> Z -> DS -> Prop.
Variable zri : mem -> Z -> IS -> Prop.
Variables (d_tin d_tout : DS -> Z) (i_tin i_tout : IS -> Z).
Variables (dblocks : DS -> list (ptr * Z)) (iblocks : IS -> list (ptr * Z)).
Variable rd_file : St -> Z -> Prop.
Hypothesis zrd_frame : forall b W m m' S d, zrd b m S d -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (dblocks d)) ->
  zrd b m' S d.
Hypothesis zri_frame : forall W m m' S i, zri m S i -> munch W m m' -> wmono usegs m m' ->
  disjoint_from W (S + ZSTREAM_PUB) (ZSTREAM_SIZE - ZSTREAM_PUB) ->
  Forall (fun iv => disjoint_from W (fst iv) (snd iv - fst iv)) (fp_of addr (iblocks i)) ->
  zri m' S i.

Local Notation gzh := (gzf usegs addr zrd zri d_tin d_tout i_tin i_tout dblocks iblocks).
Local Notation own := (owned dblocks iblocks).


(** The head and stream-head cells change (inside [(Ag, Ag + 184)]) to those of [g'], the input kept (pending in
    [in]): the handle is [g'] (       's pg_rel_zs, with the head's next / skip / eof / past words changing too). *)
Lemma pr_rel_hd : forall (st : St) (m m' : mem) (g g' : G) Ag nxt nxt' inp outp start skip skip' ni no no' ti to how
    eof eof' past past' rst ao ao' pad0 pad1 p1 p2,
  Ag = addr (g_self g) -> gz_ok g' -> 0 < Ag -> Ag + GZ_STATE_SIZE < 2 ^ 63 ->
  gz_fields addr g inp outp nxt start skip ni no how eof past rst ao ->
  gz_mem usegs addr dblocks iblocks m g inp outp ni ->
  gz_zstate usegs zrd zri d_tin d_tout i_tin i_tout m (Ag + GZ_OFF_STRM) g ti to ->
  ivs_disjoint (gz_fp addr dblocks iblocks g) ->
  Forall (fun iv => 0 < fst iv /\ snd iv < 2 ^ 63) (gz_fp addr dblocks iblocks g) ->
  (s_ain (g_strm g) <> 0 -> exists off, s_src (g_strm g) = SrcIn off) ->
  munch [(Ag, Ag + 184)] m m' -> wmono usegs m m' ->
  rw_cells usegs m' Ag
    (gz_head (x_have (g_x g')) nxt' (x_pos (g_x g')) (g_mode g') (g_fd g') (addr (fst (g_path g')))
             (g_size g') (g_want g') inp outp (g_direct g') how start eof' past'
             (g_level g') (g_strategy g') rst skip' (g_seek g') (g_err g') (msg_addr addr g') (pad0_14 g' pad0) pad1) ->
  rw_cells usegs m' (Ag + GZ_OFF_STRM) (zs_head ni (s_ain (g_strm g')) ti no' ao' to p1 p2) ->
  gz_fields addr g' inp outp nxt' start skip' ni no' how eof' past' rst ao' ->
  g_self g' = g_self g -> g_in g' = g_in g -> g_out g' = g_out g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) -> s_ain (g_strm g') = s_ain (g_strm g) ->
  s_src (g_strm g') = s_src (g_strm g) -> g_size g' = g_size g -> g_mode g' = g_mode g -> g_direct g' = g_direct g ->
  gz_live g' = gz_live g ->
  gzh st m' Ag (Some g').
Proof.
  intros st m m' g g' Ag nxt nxt' inp outp start skip skip' ni no no' ti to how eof eof' past past' rst ao ao' pad0 pad1
         p1 p2 Hfile Hok' HA HA63 Hf Hmem Hz Hdisj Hrng Hsrc Hmu0 Hwm Hhead' Hzs' Hf' Eself Ein Eout Epath Emsg Ez Eain
         Esrc Esize Emode Edirect Elive.
  split; [split; [rewrite Eself; exact Hfile|]|].
  2: { intros g1 E. injection E as <-. exact (conj Hok' (conj HA HA63)). }
  assert (Hmu : munch (hz_iv addr g) m m').
  { eapply munch_weaken; [|exact Hmu0]. intros x Hx. unfold hz_iv in Hx. cbn [outside] in Hx |- *.
    rewrite <- Hfile in Hx. unfold GZ_OFF_STRM, ZSTREAM_PUB in Hx. destruct Hx as [Hx _]. split; [lia| exact I]. }
  rewrite Hfile in Hhead', Hzs', Hz |- *.
  assert (Efp : gz_fp addr dblocks iblocks g' = gz_fp addr dblocks iblocks g).
  { unfold gz_fp, gz_allocs, gz_owned, z_allocs. rewrite Eself, Ein, Eout, Epath, Emsg, Ez, Esize. reflexivity. }
  assert (Eol : out_live g' -> out_live g).
  { unfold out_live. rewrite Esize, Emode, Edirect. tauto. }
  exists nxt', inp, outp, start, skip', ni, no', ti, to, how, eof', past', rst, ao', pad0, pad1, p1, p2.
  split; [exact Hhead'|].
  split; [exact Hzs'|].
  split; [exact Hf'|].
  split.
  { destruct Hmem as (Hin & Hout & Huser & Hpath & Hmsg). destruct Hf as (Hfi & Hfo & _).
    split; [|split; [|split; [|split]]].
    - intros Hs. rewrite Esize in Hs. rewrite Ein. destruct (Hfi Hs) as (p & Ep & ->).
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen (b_data (g_in g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_in g)))). apply in_owned_in; [exact Hs| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hin. exact Hs.
    - intros Hol. apply Eol in Hol. rewrite Eout. destruct (Hfo Hol) as (p & Ep & ->).
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen (b_data (g_out g)))); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen (b_data (g_out g)))).
        apply in_owned_out; [exact (proj1 Hol)| exact Ep].
      + unfold zlen. reflexivity.
      + apply Hout. exact Hol.
    - rewrite Eain, Esrc. intros Ha. specialize (Huser Ha). destruct (Hsrc Ha) as [off Eoff].
      rewrite Eoff in Huser |- *. rewrite Ein. exact Huser.
    - rewrite Epath.
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' (fst (g_path g)) (zlen (snd (g_path g)) + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (fst (g_path g), zlen (snd (g_path g)) + 1)). apply in_owned_path.
      + rewrite <- zlen_app1. reflexivity.
    - intros p bs Em. rewrite Emsg in Em.
      apply (u8arr_owned_hz usegs addr dblocks iblocks g m m' p (zlen bs + 1)); try assumption.
      + apply (in_fp addr (gz_owned dblocks iblocks g) (p, zlen bs + 1)). apply (in_owned_msg dblocks iblocks g p bs Em).
      + rewrite <- zlen_app1. reflexivity.
      + apply (Hmsg p bs Em). }
  split.
  { unfold gz_zstate in Hz |- *. rewrite Ez.
    assert (Hz_sep : forall l, (forall pn, In pn l -> In pn (z_allocs dblocks iblocks g)) ->
              Forall (fun iv => disjoint_from (hz_iv addr g) (fst iv) (snd iv - fst iv)) (fp_of addr l)).
    { intros l Hl. apply Forall_forall. intros iv Hiv. apply (owned_sep_hz addr dblocks iblocks g iv Hdisj).
      unfold fp_of in Hiv. apply in_map_iff in Hiv. destruct Hiv as (pn & <- & Hpn).
      apply in_fp. apply in_owned_z. apply Hl. exact Hpn. }
    destruct (s_z (g_strm g)) as [|d|i] eqn:Ezz.
    - destruct Hz as [j Hj]. exists j. eapply rw_cells_transport; [exact Hj| exact Hmu| exact Hwm|].
      cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB. split; [lia|exact I].
    - destruct Hz as (Hd & Eti & Eto). split; [|split; assumption]. rewrite Elive.
      eapply zrd_frame; [exact Hd| exact Hmu| exact Hwm| |].
      + cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn.
    - destruct Hz as (Hi & Eti & Eto). split; [|split; assumption].
      eapply zri_frame; [exact Hi| exact Hmu| exact Hwm| |].
      + cbn. unfold GZ_OFF_STRM, ZSTREAM_PUB, ZSTREAM_SIZE. split; [lia|exact I].
      + apply Hz_sep. intros pn Hpn. unfold z_allocs. rewrite Ezz. exact Hpn. }
  rewrite Efp. split; assumption.
Qed.

Lemma pr_rd_same : forall (g g' : G) st, rd_okG rd_file (Some g) st -> g_fd g' = g_fd g -> g_mode g' = g_mode g ->
  rd_okG rd_file (Some g') st.
Proof.
  intros g g' st H Efd Em g1 E Hm1. injection E as <-. rewrite Efd. rewrite Em in Hm1. exact (H g eq_refl Hm1).
Qed.

Lemma pr_used0 : forall g : G, g_seek g = 0 -> gz_used g = x_pos (g_x g).
Proof. intros g H. unfold gz_used. rewrite H. cbn [Z.eqb]. lia. Qed.

(** next_out / avail_out as their own cells (gz_decomp's precondition). *)
Lemma pr_zs_out : forall (m : mem) S ni ai ti no ao to p1 p2,
  rw_cells usegs m S (zs_head ni ai ti no ao to p1 p2) -> rw_cells usegs m (S + 24) [C8 (wz no); C4 (wz ao)].
Proof.
  intros m S ni ai ti no ao to p1 p2 H. unfold zs_head in H.
  change [C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti); C8 (wz no); C4 (wz ao); CB 4 p2; C8 (wz to)]
    with ([C8 (wz ni); C4 (wz ai); CB 4 p1; C8 (wz ti)] ++ [C8 (wz no); C4 (wz ao)] ++ [CB 4 p2; C8 (wz to)]) in H.
  apply GzContractsRs.rw_cells_app_rs in H. destruct H as [_ H]. apply GzContractsRs.rw_cells_app_rs in H.
  destruct H as [H _]. exact H.
Qed.


End ReadMU.
