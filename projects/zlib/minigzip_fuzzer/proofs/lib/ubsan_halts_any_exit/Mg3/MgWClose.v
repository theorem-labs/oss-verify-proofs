(** * Mg3.MgWClose — gzclose of a write handle's session, at minigzip's instance (       , minigzip S3, 2026-11-03)

    [wsessF]: [MgWSess.wsess] with Z_FINISH calls allowed and the stream maybe finished (then nothing is pending).
    [dloop_fin]: gz_comp's deflate loop at Z_FINISH ends with every byte written ([out] has nothing pending), nothing
    pending in [in], and its last call returned Z_STREAM_END.  It takes two facts of one S5 Z_FINISH call with room
    as section hypotheses ([FIN1], [FIN2];        's J2-M1 Z_FINISH-call facts, through J2-M4, discharge them):
    from a live stream it writes a byte; it never answers Z_BUF_ERROR, and its Z_OK fills the room.
    [gzclose_w_ok]: gzclose on such a handle leaves the file at [p] holding the whole session's output. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite GzModelE GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgS5Sess MgS5Call MgGzLemmas MgWSess
  MgWWrite MgWInit.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** After a Z_FINISH op every later op adds no bytes (            's J2Top.S5Sess.fin_tail, word for word, the
    premise of J2_top_s5f). *)
Fixpoint fin_tail (ops : list s5op) : Prop :=
  match ops with
  | [] => True
  | o :: os => (op_flush o = Z_FINISH -> Forall (fun o' => op_extra o' = []) os) /\ fin_tail os
  end.

Definition has_fin (ops : list s5op) : Prop := Exists (fun o => op_flush o = Z_FINISH) ops.

(** The session's ops have that shape, and once a Z_FINISH op is in, nothing is added. *)
Definition ftail (ops : list s5op) (added : list Z) : Prop := fin_tail ops /\ (has_fin ops -> added = []).

Lemma ftail_nf : forall ops added,
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ op_flush o = Z_NO_FLUSH) ops -> ftail ops added.
Proof.
  intros ops added H. split.
  - induction H as [|o os [_ Ho] _ IH]; [exact I|]. split; [| exact IH].
    intros E. rewrite Ho in E. discriminate E.
  - intros Hx. exfalso. induction H as [|o os [_ Ho] _ IH]; [inversion Hx|].
    inversion Hx as [o' os' E|o' os' E]; subst; [rewrite Ho in E; discriminate E| exact (IH E)].
Qed.

Lemma fin_tail_snoc : forall ops o, fin_tail ops -> (has_fin ops -> op_extra o = []) -> fin_tail (ops ++ [o]).
Proof.
  induction ops as [|o0 os IH]; intros o H Hx.
  - split; [intros _; constructor| exact I].
  - destruct H as [H0 Hs]. cbn [app fin_tail]. split.
    + intros E. apply Forall_app. split; [exact (H0 E)|]. constructor; [| constructor].
      apply Hx. apply Exists_cons_hd. exact E.
    + apply IH; [exact Hs|]. intros Hx'. apply Hx. apply Exists_cons_tl. exact Hx'.
Qed.

Lemma ftail_snoc_fin : forall ops added ao, ftail ops added -> ftail (ops ++ [mkOp added ao Z_FINISH]) [].
Proof.
  intros ops added ao [Hf Hx]. split; [| intros _; reflexivity].
  apply fin_tail_snoc; [exact Hf|]. cbn [op_extra]. exact Hx.
Qed.

(** One S5 Z_FINISH call with room, from a state an S5 session reaches from [x0]: from a live stream it writes a
    byte; it never answers Z_BUF_ERROR, and a Z_OK fills the room.  SESSION FORM (       , B6, 2026-11-03): the
    earlier [forall x, dinvq x -> ..] forms hold of no proof; J2-M1's Z_FINISH facts hold of session states, and
    J2Top/S5Fin's [fin1_sess] / [fin2_sess] carry them to S5 (discharged in Mg3/MgS3Fin).  The fed bytes are bytes and
    at most MG_MAXSIZE (1048576), as the harness feeds its input. *)
Definition FIN1_at (x0 : deflate_state) : Prop :=
  forall (ops : list s5op) (x : deflate_state) (u codes outs added : list Z) (ao : Z),
    s5_run x0 [] ops = (x, u, codes, outs) ->
    Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops ->
    fin_tail (ops ++ [mkOp added ao Z_FINISH]) ->
    bytes_ok (s5_fed ops ++ added) -> zlen (s5_fed ops ++ added) <= 1048576 ->
    0 < ao < 2 ^ 31 -> ds_status x <> FINISH_STATE ->
    0 < zlen (s5_out (fst (s5_call x (u ++ added) ao Z_FINISH))).
Definition FIN2_at (x0 : deflate_state) : Prop :=
  forall (ops : list s5op) (x : deflate_state) (u codes outs added : list Z) (ao : Z),
    s5_run x0 [] ops = (x, u, codes, outs) ->
    Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops ->
    fin_tail (ops ++ [mkOp added ao Z_FINISH]) ->
    bytes_ok (s5_fed ops ++ added) -> zlen (s5_fed ops ++ added) <= 1048576 ->
    0 < ao < 2 ^ 31 -> (ds_status x <> FINISH_STATE \/ u ++ added = []) ->
    snd (s5_call x (u ++ added) ao Z_FINISH) <> Z_BUF_ERROR
    /\ (snd (s5_call x (u ++ added) ao Z_FINISH) = Z_OK ->
        zlen (s5_out (fst (s5_call x (u ++ added) ao Z_FINISH))) = ao).

(** At every deflateInit2 state gz_init can reach: level 0-9, strategy 0-Z_FIXED. *)
Definition FIN1T : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z), 0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> FIN1_at (dinitG2_of Gj cs0 lv st).
Definition FIN2T : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z), 0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> FIN2_at (dinitG2_of Gj cs0 lv st).

Section WClose.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
(* #2049 (       m5): the .gz file is named by its inode (MgWFile m3) *)
Variable p : Fs.ino.
Variable x0 : deflate_state.

Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
(** [x0] is such a deflateInit2 state. *)
Hypothesis X0 : exists (Gj : N -> Z -> Z) (lv st : Z),
  0 <= lv <= 9 /\ 0 <= st <= Z_FIXED /\ x0 = dinitG2_of Gj cs0 lv st.
Definition wsessF (g : G) (s : GSt) (fed : list Z) : Prop :=
  exists (d : GDS) (ops : list s5op) (u codes outs added : list Z),
    s_z (g_strm g) = ZDef d /\ s5_run x0 [] ops = (dd_x d, u, codes, outs)
    /\ dinvq (dd_x d) /\ (ds_status (dd_x d) <> FINISH_STATE \/ in_avail g = [])
    /\ Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops
    /\ ftail ops added
    /\ fed = s5_fed ops ++ added /\ in_avail g = u ++ added /\ bytes_ok (u ++ added)
    /\ hshape g /\ wfile_w s (g_fd g) p
    /\ (zlen outs < 2 ^ 62 -> exists file, outs = file ++ out_pend g /\ wfile s (g_fd g) p file).

Lemma wsess_F : forall g s fed, wsess p x0 g s fed -> wsessF g s fed.
Proof.
  intros g s fed (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & R).
  exists d, ops, u, codes, outs, added. split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|].
  split; [left; exact Hst|]. split; [| split; [apply ftail_nf; exact Hops| exact R]].
  eapply Forall_impl; [| exact Hops]. intros o [H1 H2]. split; [exact H1| left; exact H2].
Qed.

(** One deflate call of gz_comp's loop at Z_FINISH, from a session with room in [out]. *)
Lemma dcall_fin : forall (g2 : G) (s2 : GSt) (fed : list Z) (d : GDS) (r : deflate_state * Z),
  wsessF g2 s2 fed -> s_z (g_strm g2) = ZDef d -> 0 < s_aout (g_strm g2) ->
  r = s5_call (dd_x d) (in_avail g2) (s_aout (g_strm g2)) Z_FINISH ->
  bytes_ok fed -> zlen fed <= 1048576 ->
  (snd r = Z_OK \/ snd r = Z_STREAM_END)
  /\ (snd r = Z_OK -> zlen (s5_out (fst r)) = s_aout (g_strm g2))
  /\ (ds_status (dd_x d) <> FINISH_STATE -> 0 < zlen (s5_out (fst r)))
  /\ s_aout (g_strm (g_after g2 d r)) = s_aout (g_strm g2) - zlen (s5_out (fst r))
  /\ exists ops u codes outs,
       s_z (g_strm (g_after g2 d r)) = ZDef (set_dx d (fst r))
       /\ s5_run x0 [] ops = (fst r, u, codes ++ [snd r], outs) /\ dinvq (fst r)
       /\ (ds_status (fst r) <> FINISH_STATE \/ in_avail (g_after g2 d r) = [])
       /\ Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops
       /\ ftail ops []
       /\ fed = s5_fed ops /\ in_avail (g_after g2 d r) = u /\ bytes_ok u
       /\ hshape (g_after g2 d r) /\ wfile_w s2 (g_fd (g_after g2 d r)) p
       /\ (zlen outs < 2 ^ 62 -> exists file, outs = file ++ out_pend (g_after g2 d r)
                                              /\ wfile s2 (g_fd (g_after g2 d r)) p file)
       /\ (zlen outs < 2 ^ 62 -> out_pend g2 = [] -> zlen (s5_out (fst r)) = 0 ->
                                 exists file, outs = file /\ wfile s2 (g_fd (g_after g2 d r)) p file).
Proof.
  intros g2 s2 fed d0 r Hs Ez0 Hpos Er HB HL.
  destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Hft & Efed & Eav & Hby & Hsh & Hw
                  & Hfile).
  rewrite Ez0 in Ez. injection Ez as Ed. subst d0.
  destruct Hsh as (Hsz & Hol & Hx & Hna & Ha0 & Hfd & Hain & Hain31 & Hoff).
  rewrite Eav in Er.
  assert (Hinl : zlen (u ++ added) < 2 ^ 31) by (rewrite <- Eav, Hain; lia).
  assert (Hpre : ds_status (dd_x d) <> FINISH_STATE \/ u ++ added = []) by (rewrite <- Eav; exact Hst).
  pose proof (s5_call_facts (dd_x d) (u ++ added) (s_aout (g_strm g2)) Z_FINISH Hq Hinl ltac:(lia)
                ltac:(unfold Z_FINISH, Z_BLOCK; lia)) as F.
  pose proof X0 as (Gj & lv & st & Hlv & Hst0 & Ex0).
  assert (Erun0 : s5_run (dinitG2_of Gj cs0 lv st) [] ops = (dd_x d, u, codes, outs)) by (rewrite <- Ex0; exact Erun).
  assert (Hfin : fin_tail (ops ++ [mkOp added (s_aout (g_strm g2)) Z_FINISH]))
    by exact (proj1 (ftail_snoc_fin ops added (s_aout (g_strm g2)) Hft)).
  assert (HB' : bytes_ok (s5_fed ops ++ added)) by (rewrite <- Efed; exact HB).
  assert (HL' : zlen (s5_fed ops ++ added) <= 1048576) by (rewrite <- Efed; exact HL).
  destruct (FIN2 Gj lv st Hlv Hst0 ops (dd_x d) u codes outs added (s_aout (g_strm g2)) Erun0 Hops Hfin HB' HL'
              ltac:(lia) Hpre) as [Fnb Fok].
  pose proof (FIN1 Gj lv st Hlv Hst0 ops (dd_x d) u codes outs added (s_aout (g_strm g2)) Erun0 Hops Hfin HB' HL'
                ltac:(lia)) as F1.
  rewrite <- Er in F, Fnb, Fok, F1. cbv zeta in F.
  destruct F as (Fq & Fu & Fo & Fa & Frc4 & Fse & Fall & Fbuf & Flive & Ffin).
  assert (Hrc : snd r <> Z_STREAM_ERROR) by (apply Fse; right; reflexivity).
  assert (Hob : 0 <= zlen (s5_out (fst r)) <= s_aout (g_strm g2)) by (unfold zlen in *; lia).
  destruct Hob as [Hob0 Hob1]. destruct Hx as [Hx0 Hx1]. destruct Hsz as [Hsz0 Hsz1].
  destruct Hain31 as [Hi0 Hi1]. destruct Fu as [Fu0 Fu1]. pose proof (conj Fu0 Fu1) as Fu.
  assert (Hob : 0 <= zlen (s5_out (fst r)) <= s_aout (g_strm g2)) by (split; assumption).
  assert (Hx : 0 <= x_next (g_x g2) <= s_nout (g_strm g2)) by (split; assumption).
  assert (Hsz : 0 < g_size g2 < 2 ^ 30) by (split; assumption).
  assert (Hain31 : 0 <= s_ain (g_strm g2) < 2 ^ 31) by (split; assumption).
  assert (Eav3 : in_avail (g_after g2 d r) = skipn (Z.to_nat (s5_used (fst r))) (u ++ added)).
  { rewrite ga_avail by (first [exact Hoff | clear -Fu; lia]). rewrite Eav. reflexivity. }
  split.
  { destruct Frc4 as [E| [E| [E| E]]]; [contradiction| contradiction| left; exact E| right; exact E]. }
  split; [exact Fok|]. split; [exact F1|]. split; [apply ga_aout|].
  exists (ops ++ [mkOp added (s_aout (g_strm g2)) Z_FINISH]),
    (skipn (Z.to_nat (s5_used (fst r))) (u ++ added)), codes, (outs ++ s5_out (fst r)).
  split; [apply ga_z|]. split.
  { rewrite s5_run_snoc, Erun. cbn [op_extra op_ao op_flush]. rewrite <- Er. reflexivity. }
  split; [exact Fq|].
  split.
  { destruct (Z.eq_dec (ds_status (fst r)) FINISH_STATE) as [EF| NF]; [right| left; exact NF].
    rewrite Eav3, (Ffin EF Hpre). unfold zlen. rewrite Nat2Z.id. apply skipn_all. }
  split; [apply Forall_app; split; [exact Hops| constructor; [cbn; split; [lia| right; reflexivity]| constructor]]|]. split; [apply ftail_snoc_fin; exact Hft|].
  split; [rewrite s5_fed_snoc; cbn [op_extra]; exact Efed|].
  split; [exact Eav3|].
  split; [apply bytes_ok_skipn; exact Hby|].
  split.
  { unfold hshape. rewrite ga_size, ga_outb, ga_xnext, ga_nout, ga_aout, ga_fd, ga_ain, ga_srcoff.
    split; [exact Hsz|]. split; [rewrite zlen_lput by (clear -Hx0 Hx1 Hna Hol Hob0 Hob1; lia); exact Hol|].
    split; [clear -Hx Hob; lia|]. split; [clear -Hna; lia|]. split; [clear -Hob; lia|]. split; [exact Hfd|].
    split; [rewrite Eav3, zlen_skipn by (clear -Fu; lia); rewrite <- Eav, Hain; reflexivity|].
    split; [clear -Fu Hain31 Hain Eav; rewrite Eav in Hain; lia| clear -Fu Hoff; lia]. }
  split; [rewrite ga_fd; exact Hw|].
  split.
  - intros Hlt. destruct (Hfile ltac:(unfold zlen in *; rewrite length_app in Hlt; lia)) as (file & Eo & Hwf).
    exists file. split; [| rewrite ga_fd; exact Hwf].
    rewrite Eo, <- app_assoc. f_equal. symmetry. apply ga_pend; lia.
  - intros Hlt Hp0 Ho0. destruct (Hfile ltac:(unfold zlen in *; rewrite length_app in Hlt; lia)) as (file & Eo & Hwf).
    exists file. split; [| rewrite ga_fd; exact Hwf].
    rewrite Eo, Hp0. destruct (s5_out (fst r)) eqn:E0; [rewrite !app_nil_r; reflexivity| unfold zlen in Ho0; cbn in Ho0; lia].
Qed.

(** A session that ended: its last call returned Z_STREAM_END, and the file holds all its output. *)
Definition wsessE (g : G) (s : GSt) (fed : list Z) : Prop :=
  exists (d : GDS) (ops : list s5op) (u codes outs : list Z),
    s_z (g_strm g) = ZDef d /\ s5_run x0 [] ops = (dd_x d, u, codes, outs) /\ dinvq (dd_x d)
    /\ last codes Z_OK = Z_STREAM_END
    /\ Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops
    /\ fin_tail ops
    /\ fed = s5_fed ops /\ in_avail g = u /\ hshape g /\ wfile_w s (g_fd g) p
    /\ (zlen outs < 2 ^ 62 -> wfile s (g_fd g) p outs).

Lemma last_snoc : forall (l : list Z) a d, last (l ++ [a]) d = a.
Proof. intros l a d. apply last_last. Qed.

(** gz_comp's deflate loop at Z_FINISH. *)
Theorem dloop_fin : forall (n : nat) (g : G) (s0 : GSt) (fed : list Z) (prev : Z),
  bytes_ok fed -> zlen fed <= 1048576 ->
  wsessF g s0 fed ->
  (prev = Z_STREAM_END \/ s_aout (g_strm g) = 0
   \/ forall d, s_z (g_strm g) = ZDef d -> ds_status (dd_x d) <> FINISH_STATE) ->
  SALL (fun s => s = s0) (gz_dloop gops gfuel n g Z_FINISH prev)
    (fun r s' => snd r = 0 /\ wsessE (fst r) s' fed /\ gcore (fst r) = gcore g).
Proof.
  induction n as [|n IH]; intros g s0 fed prev HB HL Hs Hpre.
  - cbn [gz_dloop]. apply SALL_unr.
  - assert (STEP : forall (g2 : G) (s2 : GSt), wsessF g2 s2 fed -> 0 < s_aout (g_strm g2) -> gcore g2 = gcore g ->
      (out_pend g2 = [] \/ forall d, s_z (g_strm g2) = ZDef d -> ds_status (dd_x d) <> FINISH_STATE) ->
      SALL (fun s => s = s2)
        (match s_z (g_strm g2) with
         | ZDef d =>
             in_read gops g2 (fun inb =>
             let have := s_aout (g_strm g2) in
             let '(d', used, outb, rc) := gd_deflate gops d inb have Z_FINISH in
             let g3 := out_put outb (in_advance used (set_z (ZDef d') g2)) in
             if rc =? Z_STREAM_ERROR
             then gbind gops (gz_error gops g3 Z_STREAM_ERROR (Some msg_deflate_corrupt)) (fun g' => gret gops (g', -1))
             else if have - s_aout (g_strm g3) =? 0 then gret gops (g3, 0) else gz_dloop gops gfuel n g3 Z_FINISH rc)
         | _ => gunr gops
         end)
        (fun r s' => snd r = 0 /\ wsessE (fst r) s' fed /\ gcore (fst r) = gcore g)).
    { intros g2 s2 Hs2 Hpos Hc2 Hpd.
      pose proof Hs2 as (d & _ & _ & _ & _ & _ & Ez & _ & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
      rewrite Ez. cbv beta iota.
      (* zlib 1.4 line of the model: deflate's input is read through [in_read]; this handle's source is long *)
      rewrite in_read_long by exact (hshape_long g2 Hsh2). cbv beta zeta.
      change (gd_deflate gops d) with (gd_deflate_of d). rewrite gd_deflate_s5.
      remember (s5_call (dd_x d) (in_avail g2) (s_aout (g_strm g2)) Z_FINISH) as r eqn:Er.
      cbv beta iota.
      change (out_put (s5_out (fst r)) (in_advance (s5_used (fst r)) (set_z (ZDef (set_dx d (fst r))) g2)))
        with (g_after g2 d r).
      destruct (dcall_fin g2 s2 fed d r Hs2 Ez Hpos Er HB HL)
        as (Hrc & Hok & Hlive & Ha3 & ops & u & codes & outs & Ez3 & Erun3 & Hq3 & Hst3 & Hops3 & Hft3 & Efed3 & Eav3
            & Hby3 & Hsh3 & Hw3 & Hf3 & Hfe3).
      replace (snd r =? Z_STREAM_ERROR) with false
        by (symmetry; apply Z.eqb_neq; destruct Hrc as [E| E]; rewrite E; discriminate).
      rewrite Ha3. replace (s_aout (g_strm g2) - (s_aout (g_strm g2) - zlen (s5_out (fst r))))
        with (zlen (s5_out (fst r))) by lia.
      assert (HsF3 : wsessF (g_after g2 d r) s2 fed).
      { exists (set_dx d (fst r)), ops, u, (codes ++ [snd r]), outs, [].
        split; [exact Ez3|]. split; [exact Erun3|]. split; [exact Hq3|]. split; [exact Hst3|]. split; [exact Hops3|]. split; [exact Hft3|].
        split; [rewrite app_nil_r; exact Efed3|]. split; [rewrite app_nil_r; exact Eav3|].
        split; [rewrite app_nil_r; exact Hby3|]. split; [exact Hsh3|]. split; [exact Hw3|].
        exact Hf3. }
      destruct (zlen (s5_out (fst r)) =? 0) eqn:E0.
      - apply Z.eqb_eq in E0.
        assert (Ese : snd r = Z_STREAM_END).
        { destruct Hrc as [E| E]; [| exact E]. pose proof (Hok E). lia. }
        assert (Hp0 : out_pend g2 = []).
        { destruct Hpd as [H| H]; [exact H|]. pose proof (Hlive (H d Ez)). lia. }
        apply SALL_ret. intros s ->. cbn [fst snd].
        split; [reflexivity|]. split; [| rewrite ga_core; exact Hc2].
        exists (set_dx d (fst r)), ops, u, (codes ++ [snd r]), outs.
        split; [exact Ez3|]. split; [exact Erun3|]. split; [exact Hq3|]. split; [rewrite last_snoc; exact Ese|].
        split; [exact Hops3|]. split; [exact (proj1 Hft3)|]. split; [exact Efed3|]. split; [exact Eav3|]. split; [exact Hsh3|]. split; [exact Hw3|].
        intros Hlt. destruct (Hfe3 Hlt Hp0 E0) as (file & -> & Hwf). exact Hwf.
      - apply Z.eqb_neq in E0.
        assert (Hpre3 : snd r = Z_STREAM_END \/ s_aout (g_strm (g_after g2 d r)) = 0
                        \/ forall d', s_z (g_strm (g_after g2 d r)) = ZDef d' -> ds_status (dd_x d') <> FINISH_STATE).
        { destruct Hrc as [E| E]; [right; left; rewrite Ha3, (Hok E); lia| left; exact E]. }
        eapply SALL_mono; [exact (IH (g_after g2 d r) s2 fed (snd r) HB HL HsF3 Hpre3)|].
        intros r' s' (E1 & E2 & E3). split; [exact E1|]. split; [exact E2|]. rewrite E3, ga_core. exact Hc2. }
    pose proof Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Hft & Efed & Eav & Hby & Hsh & Hw
                      & Hfile).
    pose proof Hsh as (Hsz & Hol & Hx & Hna & Ha0 & Hfd & Hain & Hain31 & Hoff).
    (* #2049 (       m5): the output so far fits, so the fd's file is known (wloop_ok's new premise) *)
    assert (Hlt0 : zlen outs < 2 ^ 62).
    { apply (MgWSess.outs_small x0 X0 ops (dd_x d) u codes outs Erun Hops).
      pose proof HL as HL0. rewrite Efed, zlen_app' in HL0. assert (0 <= zlen added) by (unfold zlen; lia). lia. }
    destruct (Hfile Hlt0) as (file0 & Eo0 & Hwf0).
    assert (Hb0 : zlen file0 + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62).
    { assert (Hp0 : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
      rewrite <- Hp0, <- zlen_app', <- Eo0. exact Hlt0. }
    (* zlib 1.4 (s2): gz_wloop's handle is [g] with some [again] (MgWLoop.wl_g) *)
    pose proof (wloop_ok vsnprintf gfuel g p s0 file0 Hwf0 Hfd Hx ltac:(lia) Hb0) as WL.
    destruct (wl_g_eq g) as [ag Eag]. rewrite Eag in WL. clear Eag.
    cbn [gz_dloop].
    replace (negb (Z_FINISH =? Z_NO_FLUSH)) with true by reflexivity.
    replace (negb (Z_FINISH =? Z_FINISH)) with false by reflexivity. cbn [andb orb].
    (* the write-out, when out is full or the last call ended the stream *)
    assert (WOUT : forall (g2 : G), (s_aout (g_strm g) = 0 /\ g2 = set_xnext 0 (set_nout 0
                                       (set_aout (g_size (set_xnext (s_nout (g_strm g)) (set_again ag g))) (set_xnext (s_nout (g_strm g)) (set_again ag g)))))
                                  \/ (s_aout (g_strm g) <> 0 /\ g2 = set_xnext (s_nout (g_strm g)) (set_again ag g)) ->
             forall s1, wfile_w s1 (g_fd g) p ->
             (forall file, wfile s0 (g_fd g) p file -> zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
                wfile s1 (g_fd g) p (file ++ out_pend g)) ->
             wsessF g2 s1 fed /\ 0 < s_aout (g_strm g2) /\ gcore g2 = gcore g /\ out_pend g2 = []).
    { intros g2 Hg2 s1 Hw1 Hf1.
      assert (Ep2 : out_pend g2 = []).
      { destruct Hg2 as [[_ ->]| [_ ->]]; unfold out_pend; cbn; [reflexivity| rewrite Z.sub_diag; reflexivity]. }
      assert (Ef2 : g_fd g2 = g_fd g) by (destruct Hg2 as [[_ ->]| [_ ->]]; reflexivity).
      assert (Ei2 : in_avail g2 = in_avail g) by (destruct Hg2 as [[_ ->]| [_ ->]]; reflexivity).
      split; [| split; [| split; [destruct Hg2 as [[_ ->]| [_ ->]]; reflexivity| exact Ep2]]].
      - exists d, ops, u, codes, outs, added.
        split; [destruct Hg2 as [[_ ->]| [_ ->]]; exact Ez|]. split; [exact Erun|]. split; [exact Hq|].
        split; [rewrite Ei2; exact Hst|]. split; [exact Hops|]. split; [exact Hft|]. split; [exact Efed|]. split; [rewrite Ei2; exact Eav|].
        split; [exact Hby|].
        split.
        + destruct Hg2 as [[Ea ->]| [Ea ->]]; unfold hshape; cbn [g_size g_out g_x x_next g_strm s_nout s_aout g_fd s_ain
            set_xnext set_nout set_aout set_x set_strm set_again].
          * change (in_avail (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
              with (in_avail g).
            change (src_off (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
              with (src_off g).
            split; [exact Hsz|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hfd|].
            split; [exact Hain|]. split; [exact Hain31| exact Hoff].
          * change (in_avail (set_xnext (s_nout (g_strm g)) (set_again ag g))) with (in_avail g).
            change (src_off (set_xnext (s_nout (g_strm g)) (set_again ag g))) with (src_off g).
            split; [exact Hsz|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hfd|].
            split; [exact Hain|]. split; [exact Hain31| exact Hoff].
        + split; [rewrite Ef2; exact Hw1|].
          intros Hlt. destruct (Hfile Hlt) as (file & Eo & Hwf).
          exists (file ++ out_pend g). split.
          * rewrite Eo, Ep2, app_nil_r. reflexivity.
          * rewrite Ef2. apply Hf1; [exact Hwf|].
            assert (Hp : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
            rewrite Eo in Hlt. unfold zlen in Hlt, Hp |- *. rewrite length_app in Hlt. lia.
      - destruct Hg2 as [[Ea ->]| [Ea ->]]; cbn; lia. }
    destruct (s_aout (g_strm g) =? 0) eqn:Ea.
    + apply Z.eqb_eq in Ea. cbn [orb].
      set (g2 := set_xnext 0 (set_nout 0 (set_aout (g_size (set_xnext (s_nout (g_strm g)) (set_again ag g)))
                                                  (set_xnext (s_nout (g_strm g)) (set_again ag g))))).
      eapply (SALL_bind (fun s => s = s0)) with
        (Q := fun r s => r = (g2, 0) /\ wfile_w s (g_fd g) p
              /\ forall file, wfile s0 (g_fd g) p file -> zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
                   wfile s (g_fd g) p (file ++ out_pend g)).
      { eapply SALL_bind; [exact WL|].
        intros [g1 r1]. cbv beta iota. intros s H. cbn [fst snd] in H. destruct H as (-> & -> & Hw1 & Hf1).
        replace (0 =? -1) with false by reflexivity.
        change (s_aout (g_strm (set_xnext (s_nout (g_strm g)) (set_again ag g)))) with (s_aout (g_strm g)). rewrite Ea.
        cbv iota. cbn [gret gr_opsMg gzopsMg]. unfold mret. cbn [all_ret okS].
        split; [reflexivity|]. split; [exact Hw1| exact Hf1]. }
      intros [g2' r2] s (E2 & Hw1 & Hf1). injection E2 as -> ->.
      replace (0 =? -1) with false by reflexivity. cbv iota.
      destruct (WOUT g2 (or_introl (conj Ea eq_refl)) s Hw1 Hf1) as (Hs2 & Hp2 & Hc2 & Hd2).
      exact (STEP g2 s Hs2 Hp2 Hc2 (or_introl Hd2) s eq_refl).
    + apply Z.eqb_neq in Ea. cbn [orb].
      destruct (prev =? Z_STREAM_END) eqn:Ep.
      * set (g2 := set_xnext (s_nout (g_strm g)) (set_again ag g)).
        eapply (SALL_bind (fun s => s = s0)) with
          (Q := fun r s => r = (g2, 0) /\ wfile_w s (g_fd g) p
                /\ forall file, wfile s0 (g_fd g) p file -> zlen file + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62 ->
                     wfile s (g_fd g) p (file ++ out_pend g)).
        { eapply SALL_bind; [exact WL|].
          intros [g1 r1]. cbv beta iota. intros s H. cbn [fst snd] in H. destruct H as (-> & -> & Hw1 & Hf1).
          replace (0 =? -1) with false by reflexivity.
          change (s_aout (g_strm (set_xnext (s_nout (g_strm g)) (set_again ag g)))) with (s_aout (g_strm g)).
          replace (s_aout (g_strm g) =? 0) with false by (symmetry; apply Z.eqb_neq; exact Ea).
          cbv iota. cbn [gret gr_opsMg gzopsMg]. unfold mret. cbn [all_ret okS].
          split; [reflexivity|]. split; [exact Hw1| exact Hf1]. }
        intros [g2' r2] s (E2 & Hw1 & Hf1). injection E2 as -> ->.
        replace (0 =? -1) with false by reflexivity. cbv iota.
        destruct (WOUT g2 (or_intror (conj Ea eq_refl)) s Hw1 Hf1) as (Hs2 & Hp2 & Hc2 & Hd2).
        exact (STEP g2 s Hs2 Hp2 Hc2 (or_introl Hd2) s eq_refl).
      * apply Z.eqb_neq in Ep.
        eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, 0) /\ s = s0).
        { cbn [gret gr_opsMg gzopsMg]. apply SALL_ret. intros s ->. split; reflexivity. }
        intros [g' r'] s [E ->]. injection E as -> ->. cbv beta iota.
        replace (0 =? -1) with false by reflexivity. cbv iota.
        assert (Hd : forall d', s_z (g_strm g) = ZDef d' -> ds_status (dd_x d') <> FINISH_STATE).
        { destruct Hpre as [H| [H| H]]; [contradiction| contradiction| exact H]. }
        exact (STEP g s0 Hs ltac:(lia) eq_refl (or_intror Hd) s0 eq_refl).
Qed.

(** gz_comp at Z_FINISH on a write handle's session. *)
Theorem comp_fin : forall (g : G) (s0 : GSt) (fed : list Z),
  bytes_ok fed -> zlen fed <= 1048576 ->
  wsess p x0 g s0 fed -> g_direct g = 0 -> g_reset g = 0 ->
  SALL (fun s => s = s0) (gz_comp gops gfuel g Z_FINISH)
    (fun r s' => snd r = 0 /\ wsessE (fst r) s' fed /\ g_fd (fst r) = g_fd g /\ g_size (fst r) = g_size g
                 /\ g_direct (fst r) = g_direct g /\ g_path (fst r) = g_path g /\ g_self (fst r) = g_self g).
Proof.
  intros g s0 fed HB HL Hs Hd Hr.
  pose proof Hs as (d & ops & u & codes & outs & added & Ez & _ & _ & Hst & _ & _ & _ & _ & Hsh & _).
  pose proof Hsh as ((Hsz0 & Hsz1) & _).
  unfold gz_comp. cbn [gbind gret gr_opsMg gzopsMg].
  replace (g_size g =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g0 r0] s [E ->]. injection E as -> ->. cbv beta iota.
  replace (0 =? -1) with false by reflexivity. rewrite Hd. cbv iota. cbn [negb Z.eqb].
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, false) /\ s = s0); [| | reflexivity].
  { rewrite Hr. cbn [negb Z.eqb]. apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g1 st] s [E ->]. injection E as -> ->. cbv beta iota.
  assert (Hpre : Z_OK = Z_STREAM_END \/ s_aout (g_strm g) = 0
                 \/ forall d', s_z (g_strm g) = ZDef d' -> ds_status (dd_x d') <> FINISH_STATE).
  { right. right. intros d' E'. rewrite Ez in E'. injection E' as <-. exact Hst. }
  eapply SALL_bind; [exact (dloop_fin gfuel g s0 fed Z_OK HB HL (wsess_F g s0 fed Hs) Hpre)| | reflexivity].
  intros [g2 r2] s (E1 & E2 & E3). cbn [fst snd] in E1, E2, E3. subst r2.
  cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
  replace (Z_FINISH =? Z_FINISH) with true by reflexivity. cbv iota.
  unfold mret. cbn [all_ret okS fst snd].
  unfold gcore in E3. injection E3 as F1 F2 F3 F4 F5 F6 F7 F8 F9 F10 F11 F12 F13 F14 F15 F16 F17 F18 F19 F20 F21 F22.
  split; [reflexivity|]. split; [exact E2|]. cbn. split; [exact F3|]. split; [exact F5|].
  split; [rewrite F9; first [exact Hd | reflexivity]|].
  split; [exact F4| exact F1].
Qed.

Lemma SALL_at : forall {A} (Inv : GSt -> Prop) (m : @M GSt A) (P : A -> GSt -> Prop) (s : GSt),
  Inv s -> SALL Inv m P -> all_ret (okS P) (m s).
Proof. intros A Inv m P s Hs H. exact (H s Hs). Qed.

Lemma SALL_hypC : forall {A} (Inv : GSt -> Prop) (P : Prop) (m : @M GSt A) (Q : A -> GSt -> Prop),
  (P -> SALL Inv m Q) -> SALL (fun s => Inv s /\ P) m Q.
Proof. intros A Inv P m Q H s [Hs HP]. exact (H HP s Hs). Qed.

Lemma gd_end_gq : forall (s0 : GSt) (d : GDS), SALL (gq s0) (gd_end_of g_free d) (fun _ => gq s0).
Proof.
  intros s0 d. unfold gd_end_of.
  do 5 (eapply SALL_bind; [apply g_free_gq| intros []]). apply ret_gq.
Qed.

Lemma gz_error_ok_gq : forall (s0 : GSt) (g : G),
  SALL (gq s0) (gz_error gops g Z_OK None)
    (fun g' s => gq s0 s /\ g_fd g' = g_fd g /\ g_path g' = g_path g /\ g_self g' = g_self g).
Proof.
  intros s0 g. unfold gz_error. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun g1 s => gq s0 s /\ g_fd g1 = g_fd g /\ g_path g1 = g_path g /\ g_self g1 = g_self g).
  - destruct (g_msg g) as [[q bs]|].
    + eapply SALL_bind with (Q := fun _ s => gq s0 s).
      * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply g_free_gq| apply ret_gq].
      * intros []. apply SALL_ret. intros s Hs. split; [exact Hs| repeat split].
    + apply SALL_ret. intros s Hs. split; [exact Hs| repeat split].
  - (* zlib 1.4: gz_error has no x.have branch *)
    intros g1. cbv beta iota zeta.
    apply SALL_ret. intros s (Hs & E1 & E2 & E3). split; [exact Hs|]. cbn. split; [exact E1|]. split; [exact E2| exact E3].
Qed.

Lemma c_close_fs : forall (F : Fs.Fs) (fd : Z),
  SALL (fun s => gs_fs s = F) (c_close gops fd) (fun _ s => gs_fs s = F).
Proof.
  intros F fd. unfold c_close. cbn [gsys_close gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun _ s => gs_fs s = F).
  - unfold g_sys_close. destruct ((fd =? -1) || fd_rangeb fd); [| apply SALL_unr].
    eapply SALL_bind with (Q := fun _ s => gs_fs s = F).
    + apply SALL_sys. intros s rsp a Hs _. exact Hs.
    + intros v. destruct (v =? 0).
      * eapply SALL_bind with (Q := fun _ s => gs_fs s = F).
        -- apply SALL_upd. intros s Hs. exact Hs.
        -- intros []. apply SALL_ret. intros s Hs. exact Hs.
      * apply SALL_ret. intros s Hs. exact Hs.
  - intros r. apply SALL_ret. intros s Hs. exact Hs.
Qed.

(** gzclose on a write handle's session: the file at [p] holds the whole session's output, which ended.
    #2049 (       m5): [p] is the file's inode; the conclusion reads its bytes ([fs_ino_data], was [fs_lookup]). *)
Theorem gzclose_ok : forall (g : G) (s0 : GSt) (fed : list Z),
  bytes_ok fed -> zlen fed <= 1048576 ->
  (* zlib 1.4 (s2): the pending seek gzclose_w tests is [skip] (1.3.1: [seek]) *)
  wsess p x0 g s0 fed -> g_mode g = GZ_WRITE -> g_direct g = 0 -> g_reset g = 0 -> g_skip g = 0 ->
  SALL (fun s => s = s0) (gzclose gops gfuel (Some g))
    (fun r s' => fst r = None
       /\ exists (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
            s5_run x0 [] ops = (xe, u, codes, outs) /\ last codes Z_OK = Z_STREAM_END
            /\ Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops
            /\ fin_tail ops
            /\ fed = s5_fed ops
            /\ (zlen outs < 2 ^ 62 -> fs_ino_data (gs_fs s') p = gz_bytes outs)).
Proof.
  intros g s0 fed HB HL Hs Hm1 Hd Hr Hk.
  unfold gzclose. replace (g_mode g =? GZ_READ) with false by (rewrite Hm1; reflexivity). cbv iota.
  unfold gzclose_w. replace (negb (g_mode g =? GZ_WRITE)) with false by (rewrite Hm1; reflexivity). cbv iota.
  cbn [gbind gret gr_opsMg gzopsMg].
  unfold gz_seek_pending. rewrite Hk. cbn [negb Z.eqb].
  eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, 0) /\ s = s0).
  { apply SALL_ret. intros s ->. split; reflexivity. }
  intros [g1 r1] s [E ->]. injection E as -> ->. cbv beta iota zeta.
  eapply SALL_bind; [exact (comp_fin g s0 fed HB HL Hs Hd Hr)| | reflexivity].
  intros [g2 r2] s (E1 & E2 & Efd & Esz & Edir & Epath & Eself). cbn [fst snd] in *. subst r2. cbv beta iota zeta.
  destruct E2 as (d & ops & u & codes & outs & Ez & Erun & Hq & Hlast & Hops & Hft & Efed & Eav & Hsh & Hw & Hfile).
  pose proof Hsh as ((Hsz0 & _) & _).
  set (Fin := fun s' : GSt => fs_ino_data (gs_fs s') p = gz_bytes outs).
  (* everything after gz_comp keeps the file system *)
  apply (SALL_at (fun s' => gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s'))).
  { split; [apply gq_refl|]. intros Hlt. pose proof (Hfile Hlt) as (_ & F & _). exact F. }
  replace (negb (g_size g2 =? 0)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; lia).
  rewrite Edir, Hd. cbv iota. rewrite Ez. cbv iota.
  assert (KEEP : forall (A : Type) (m : @M GSt A), SALL (gq s) m (fun _ => gq s) ->
            SALL (fun s' => gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s')) m
                 (fun _ s' => gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s'))).
  { intros A m H s' [Hq' Hf']. eapply all_ret_mono; [| exact (H s' Hq')].
    intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros Hq''. split; [exact Hq''|].
    intros Hlt. specialize (Hf' Hlt). unfold Fin in *. destruct Hq' as [_ E1]. destruct Hq'' as [_ E2].
    rewrite E2, <- E1. exact Hf'. }
  eapply SALL_bind.
  { apply KEEP.
    eapply SALL_bind with (Q := fun _ => gq s); [| intros []; apply g_free_gq].
    eapply SALL_bind with (Q := fun _ => gq s); [| intros []; apply g_free_gq].
    eapply SALL_bind with (Q := fun _ => gq s); [apply gd_end_gq| intros _; apply ret_gq]. }
  intros [].
  eapply SALL_bind with (Q := fun g3 s' => (gq s s' /\ (zlen outs < 2 ^ 62 -> Fin s')) /\ g_fd g3 = g_fd g2
                                              /\ g_path g3 = g_path g2 /\ g_self g3 = g_self g2).
  { intros s' [Hq' Hf']. eapply all_ret_mono; [| exact (gz_error_ok_gq s g2 s' Hq')].
    intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros (Hq'' & E1 & E2 & E3). split; [| split; [exact E1| split; assumption]].
    split; [exact Hq''|]. intros Hlt. specialize (Hf' Hlt). unfold Fin in *. destruct Hq' as [_ F1]. destruct Hq'' as [_ F2].
    rewrite F2, <- F1. exact Hf'. }
  intros g3. apply SALL_hypC. intros _.
  eapply SALL_bind; [apply KEEP; apply g_free_gq|]. intros [].
  eapply SALL_bind with (Q := fun _ s' => zlen outs < 2 ^ 62 -> Fin s').
  { intros s' [Hq' Hf']. eapply all_ret_mono; [| exact (c_close_fs (gs_fs s') (g_fd g3) s' eq_refl)].
    intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros E Hlt. unfold Fin. rewrite E. exact (Hf' Hlt). }
  intros rc. eapply SALL_bind with (Q := fun _ s' => zlen outs < 2 ^ 62 -> Fin s').
  { intros s' Hf'. eapply all_ret_mono; [| exact (g_free_gq s' (Some (g_self g3)) s' (gq_refl s'))].
    intros [|[a s'']]; cbn [okS]; [intros; exact I|]. intros [_ E] Hlt. unfold Fin in *. rewrite E. exact (Hf' Hlt). }
  intros []. apply SALL_ret. intros s' Hf'. split; [reflexivity|].
  exists ops, (dd_x d), u, codes, outs. split; [exact Erun|]. split; [exact Hlast|]. split; [exact Hops|]. split; [exact Hft|].
  split; [exact Efed| exact Hf'].
Qed.

End WClose.
