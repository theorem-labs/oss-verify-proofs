(** * Mg3.MgWSess — a write handle's S5 deflate session, at minigzip's instance (       , minigzip S3, 2026-11-03)

    [wsess g s fed]: the handle [g] (writing, buffers allocated, its stream at [d]) is an S5 deflate session from [x0]
    ([MgS5Sess.s5_run]): its calls, all Z_NO_FLUSH with room, were fed [fed] minus the bytes pending in [in] since the
    last call; their output is the file at [p] followed by [out]'s pending bytes, as long as it fits below 2^62
    (beyond that only "a write fd on [p]" is kept: lps answers every write of a write fd).
    [dloop_nf]: gz_comp's deflate loop at Z_NO_FLUSH keeps [wsess], returns 0, and leaves nothing pending in [in]
    (a call that leaves room used all its input: GzW/DSpecsI's facts, MgS5Call).
    The call's result [r] stays a variable in the proofs ([g_after]): nothing ever reduces [deflate_core]. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite GzModelE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgS5Sess MgS5Call MgGzLemmas.
(* #2049 (       m6): the session's output bound (TdS5Bud.s5_dout2), for lps's position test on the .gz writes *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require TdS5Bud.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** The handle after one deflate call with result [r] (GzWrite's [gz_dloop]: [out_put outb (in_advance used ..)]). *)
Definition g_after (g : gzst gptr GDS GISR) (d : GDS) (r : deflate_state * Z) : gzst gptr GDS GISR :=
  out_put (s5_out (fst r)) (in_advance (s5_used (fst r)) (set_z (ZDef (set_dx d (fst r))) g)).

Section GA.
Variables (g : gzst gptr GDS GISR) (d : GDS) (r : deflate_state * Z).
Lemma ga_size : g_size (g_after g d r) = g_size g. Proof. reflexivity. Qed.
Lemma ga_outb : b_data (g_out (g_after g d r)) = lput (b_data (g_out g)) (s_nout (g_strm g)) (s5_out (fst r)).
Proof. reflexivity. Qed.
Lemma ga_xnext : x_next (g_x (g_after g d r)) = x_next (g_x g). Proof. reflexivity. Qed.
Lemma ga_nout : s_nout (g_strm (g_after g d r)) = s_nout (g_strm g) + zlen (s5_out (fst r)). Proof. reflexivity. Qed.
Lemma ga_aout : s_aout (g_strm (g_after g d r)) = s_aout (g_strm g) - zlen (s5_out (fst r)). Proof. reflexivity. Qed.
Lemma ga_fd : g_fd (g_after g d r) = g_fd g. Proof. reflexivity. Qed.
Lemma ga_ain : s_ain (g_strm (g_after g d r)) = s_ain (g_strm g) - s5_used (fst r). Proof. reflexivity. Qed.
Lemma ga_z : s_z (g_strm (g_after g d r)) = ZDef (set_dx d (fst r)). Proof. reflexivity. Qed.
Lemma ga_core : gcore (g_after g d r) = gcore g. Proof. reflexivity. Qed.
Lemma ga_srckeep : srckeep g (g_after g d r).
Proof.
  unfold g_after. apply srckeep_put.
  apply (srckeep_trans g (set_z (ZDef (set_dx d (fst r))) g)); [apply srckeep_refl; reflexivity| apply srckeep_advance].
Qed.
Lemma ga_srcoff : src_off (g_after g d r) = src_off g + s5_used (fst r).
Proof. unfold g_after. rewrite src_off_put, src_off_advance, src_off_z. reflexivity. Qed.
Lemma ga_avail : 0 <= src_off g -> 0 <= s5_used (fst r) ->
  in_avail (g_after g d r) = skipn (Z.to_nat (s5_used (fst r))) (in_avail g).
Proof.
  intros H0 H1. unfold g_after. rewrite in_avail_put, in_avail_advance; [apply f_equal, in_avail_z| exact H0| exact H1].
Qed.
Lemma ga_pend : 0 <= x_next (g_x g) <= s_nout (g_strm g) ->
  s_nout (g_strm g) + zlen (s5_out (fst r)) <= zlen (b_data (g_out g)) ->
  out_pend (g_after g d r) = out_pend g ++ s5_out (fst r).
Proof. intros H0 H1. unfold g_after. rewrite out_pend_put by exact H1 || exact H0. reflexivity. Qed.
End GA.

Section WSess.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
(* #2049 (       m6): the .gz file is named by its inode (MgWFile m3) *)
Variable p : Fs.ino.
Variable x0 : deflate_state.
(** #2049 (       m6): [x0] is a deflateInit2 state (MgWClose's [X0], moved here), for the output bound. *)
Hypothesis X0 : exists (Gj : N -> Z -> Z) (lv st : Z),
  0 <= lv <= 9 /\ 0 <= st <= Z_FIXED /\ x0 = dinitG2_of Gj cs0 lv st.

(** #2049 (       m6): a session's output so far stays below 2^62 (TdS5Bud.s5_dout2 at [x0]), so every write of
    it ends below lps's position limit. NEW. *)
Lemma outs_small : forall ops x u codes outs, s5_run x0 [] ops = (x, u, codes, outs) ->
  Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ (op_flush o = Z_NO_FLUSH \/ op_flush o = Z_FINISH)) ops ->
  zlen (s5_fed ops) <= 1048576 -> zlen outs < 2 ^ 62.
Proof.
  intros ops x u codes outs E Hops Hf. destruct X0 as (Gj & lv & st & Hlv & Hst & Ex0). rewrite Ex0 in E.
  pose proof (TdS5Bud.s5_dout2 Gj cs0 lv st Hlv ltac:(unfold Z_FIXED in Hst; lia) ops x u codes outs E Hops
                ltac:(unfold MgHarness.MG_MAXSIZE; lia)) as H.
  unfold TdS5Bud.S5B, MgHarness.MG_MAXSIZE in H. lia.
Qed.

(** The handle's buffer shape between calls. *)
Definition hshape (g : G) : Prop :=
  0 < g_size g < 2 ^ 30 /\ zlen (b_data (g_out g)) = g_size g
  /\ 0 <= x_next (g_x g) <= s_nout (g_strm g) /\ s_nout (g_strm g) + s_aout (g_strm g) = g_size g
  /\ 0 <= s_aout (g_strm g) /\ fd_rangeb (g_fd g) = true
  /\ zlen (in_avail g) = s_ain (g_strm g) /\ 0 <= s_ain (g_strm g) < 2 ^ 31 /\ 0 <= src_off g.

Definition wsess (g : G) (s : GSt) (fed : list Z) : Prop :=
  exists (d : GDS) (ops : list s5op) (u codes outs added : list Z),
    s_z (g_strm g) = ZDef d /\ s5_run x0 [] ops = (dd_x d, u, codes, outs)
    /\ dinvq (dd_x d) /\ ds_status (dd_x d) <> FINISH_STATE
    /\ Forall (fun o => 0 < op_ao o < 2 ^ 31 /\ op_flush o = Z_NO_FLUSH) ops
    /\ fed = s5_fed ops ++ added /\ in_avail g = u ++ added /\ bytes_ok (u ++ added)
    /\ hshape g /\ wfile_w s (g_fd g) p
    /\ (zlen outs < 2 ^ 62 -> exists file, outs = file ++ out_pend g /\ wfile s (g_fd g) p file).

(** zlib 1.4 line of the gz model (    , s2 2026-11-12): gz_comp reads deflate's input through [in_read], which is
    the model's bytes unless the source is a stale caller's buffer ([in_short]).  A handle of this shape holds its
    pending bytes ([zlen (in_avail g) = avail_in]), so its source is never short. *)
Lemma hshape_long : forall g : G, hshape g -> in_short g = false.
Proof.
  intros g (_ & _ & _ & _ & _ & _ & Hain & Hain31 & Hoff). revert Hain Hoff.
  unfold in_short, in_avail, src_off.
  destruct (s_src (g_strm g)); cbv beta iota; intros Hain Hoff; [reflexivity|].
  destruct (s_ain (g_strm g) =? 0) eqn:E0; cbn [negb andb]; [reflexivity|].
  apply Z.eqb_neq in E0. apply Z.ltb_ge.
  unfold lsub, zlen in *. rewrite length_firstn, length_skipn in Hain. lia.
Qed.

Lemma zlen_skipn : forall (l : list Z) k, 0 <= k <= zlen l -> zlen (skipn (Z.to_nat k) l) = zlen l - k.
Proof. intros l k H. unfold zlen in *. rewrite length_skipn. lia. Qed.

(** One deflate call of gz_comp's loop at Z_NO_FLUSH, from a session with room in [out]. *)
Lemma dcall_nf : forall (g2 : G) (s2 : GSt) (fed : list Z) (d : GDS) (r : deflate_state * Z),
  wsess g2 s2 fed -> s_z (g_strm g2) = ZDef d -> 0 < s_aout (g_strm g2) ->
  r = s5_call (dd_x d) (in_avail g2) (s_aout (g_strm g2)) Z_NO_FLUSH ->
  snd r <> Z_STREAM_ERROR /\ wsess (g_after g2 d r) s2 fed
  /\ s_aout (g_strm (g_after g2 d r)) = s_aout (g_strm g2) - zlen (s5_out (fst r))
  /\ (zlen (s5_out (fst r)) = 0 -> in_avail (g_after g2 d r) = []).
Proof.
  intros g2 s2 fed d0 r Hs Ez0 Hpos Er.
  destruct Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hw
                  & Hfile).
  rewrite Ez0 in Ez. injection Ez as Ed. subst d0.
  destruct Hsh as (Hsz & Hol & Hx & Hna & Ha0 & Hfd & Hain & Hain31 & Hoff).
  rewrite Eav in Er.
  assert (Hinl : zlen (u ++ added) < 2 ^ 31) by (rewrite <- Eav, Hain; lia).
  pose proof (s5_call_facts (dd_x d) (u ++ added) (s_aout (g_strm g2)) Z_NO_FLUSH Hq Hinl ltac:(lia)
                ltac:(unfold Z_NO_FLUSH, Z_BLOCK; lia)) as F.
  rewrite <- Er in F. cbv zeta in F.
  destruct F as (Fq & Fu & Fo & Fa & Frc4 & Fse & Fall & Fbuf & Flive & _).
  assert (Hrc : snd r <> Z_STREAM_ERROR) by (apply Fse; left; exact Hst).
  assert (Hob : 0 <= zlen (s5_out (fst r)) <= s_aout (g_strm g2)) by (unfold zlen in *; lia).
  destruct Hob as [Hob0 Hob1]. destruct Hx as [Hx0 Hx1]. destruct Hsz as [Hsz0 Hsz1].
  destruct Hain31 as [Hi0 Hi1]. destruct Fu as [Fu0 Fu1]. pose proof (conj Fu0 Fu1) as Fu.
  assert (Hob : 0 <= zlen (s5_out (fst r)) <= s_aout (g_strm g2)) by (split; assumption).
  assert (Hx : 0 <= x_next (g_x g2) <= s_nout (g_strm g2)) by (split; assumption).
  assert (Hsz : 0 < g_size g2 < 2 ^ 30) by (split; assumption).
  assert (Hain31 : 0 <= s_ain (g_strm g2) < 2 ^ 31) by (split; assumption).
  assert (Eav3 : in_avail (g_after g2 d r) = skipn (Z.to_nat (s5_used (fst r))) (u ++ added)).
  { rewrite ga_avail by (first [exact Hoff | clear -Fu; lia]). rewrite Eav. reflexivity. }
  split; [exact Hrc|]. split.
  - exists (set_dx d (fst r)), (ops ++ [mkOp added (s_aout (g_strm g2)) Z_NO_FLUSH]),
      (skipn (Z.to_nat (s5_used (fst r))) (u ++ added)), (codes ++ [snd r]), (outs ++ s5_out (fst r)), [].
    split; [apply ga_z|]. split.
    { rewrite s5_run_snoc, Erun. cbn [op_extra op_ao op_flush]. rewrite <- Er. reflexivity. }
    split; [exact Fq|]. split; [exact (Flive Hst ltac:(unfold Z_NO_FLUSH, Z_FINISH; lia))|].
    split; [apply Forall_app; split; [exact Hops| constructor; [cbn; split; [lia| reflexivity]| constructor]]|].
    split; [rewrite s5_fed_snoc, app_nil_r; cbn [op_extra]; exact Efed|].
    split; [rewrite app_nil_r; exact Eav3|].
    split; [rewrite app_nil_r; apply bytes_ok_skipn; exact Hby|].
    split.
    { unfold hshape. rewrite ga_size, ga_outb, ga_xnext, ga_nout, ga_aout, ga_fd, ga_ain, ga_srcoff.
      split; [exact Hsz|]. split; [rewrite zlen_lput by (clear -Hx0 Hx1 Hna Hol Hob0 Hob1; lia); exact Hol|].
      split; [clear -Hx Hob; lia|]. split; [clear -Hna; lia|]. split; [clear -Hob; lia|]. split; [exact Hfd|].
      split; [rewrite Eav3, zlen_skipn by (clear -Fu; lia); rewrite <- Eav, Hain; reflexivity|].
      split; [clear -Fu Hain31 Hain Eav; rewrite Eav in Hain; lia| clear -Fu Hoff; lia]. }
    split; [rewrite ga_fd; exact Hw|].
    intros Hlt. destruct (Hfile ltac:(unfold zlen in *; rewrite length_app in Hlt; lia)) as (file & Eo & Hwf).
    exists file. split; [| rewrite ga_fd; exact Hwf].
    rewrite Eo, <- app_assoc. f_equal. symmetry. apply ga_pend; lia.
  - split; [apply ga_aout|].
    intros H0. rewrite Eav3.
    destruct Frc4 as [Eb| [Es| Eok]].
    + rewrite (Fbuf Eb Hst Hpos). destruct (Z.to_nat (s5_used (fst r))); reflexivity.
    + contradiction.
    + rewrite (Fall Eok ltac:(lia)). unfold zlen. rewrite Nat2Z.id. apply skipn_all.
Qed.

(** gz_comp's deflate loop at Z_NO_FLUSH. *)
Theorem dloop_nf : forall (n : nat) (g : G) (s0 : GSt) (fed : list Z) (prev : Z),
  (* #2049 (       m6): the fed bound, for the output bound *)
  zlen fed <= 1048576 ->
  wsess g s0 fed ->
  SALL (fun s => s = s0) (gz_dloop gops gfuel n g Z_NO_FLUSH prev)
    (fun r s' => snd r = 0 /\ wsess (fst r) s' fed /\ in_avail (fst r) = [] /\ gcore (fst r) = gcore g
                 /\ srckeep g (fst r)).
Proof.
  induction n as [|n IH]; intros g s0 fed prev HL Hs.
  - cbn [gz_dloop]. apply SALL_unr.
  - (* the deflate call and what follows, from the state after the write-out *)
    assert (STEP : forall (g2 : G) (s2 : GSt), wsess g2 s2 fed -> 0 < s_aout (g_strm g2) -> gcore g2 = gcore g ->
      srckeep g g2 ->
      SALL (fun s => s = s2)
        (match s_z (g_strm g2) with
         | ZDef d =>
             in_read gops g2 (fun inb =>
             let have := s_aout (g_strm g2) in
             let '(d', used, outb, rc) := gd_deflate gops d inb have Z_NO_FLUSH in
             let g3 := out_put outb (in_advance used (set_z (ZDef d') g2)) in
             if rc =? Z_STREAM_ERROR
             then gbind gops (gz_error gops g3 Z_STREAM_ERROR (Some msg_deflate_corrupt)) (fun g' => gret gops (g', -1))
             else if have - s_aout (g_strm g3) =? 0 then gret gops (g3, 0) else gz_dloop gops gfuel n g3 Z_NO_FLUSH rc)
         | _ => gunr gops
         end)
        (fun r s' => snd r = 0 /\ wsess (fst r) s' fed /\ in_avail (fst r) = [] /\ gcore (fst r) = gcore g
                     /\ srckeep g (fst r))).
    { intros g2 s2 Hs2 Hpos Hc2 Hk2.
      pose proof Hs2 as (d & _ & _ & _ & _ & _ & Ez & _ & _ & _ & _ & _ & _ & _ & Hsh2 & _).
      rewrite Ez. cbv beta iota.
      (* zlib 1.4 line of the model: deflate's input is read through [in_read]; this handle's source is long *)
      rewrite in_read_long by exact (hshape_long g2 Hsh2). cbv beta zeta.
      change (gd_deflate gops d) with (gd_deflate_of d). rewrite gd_deflate_s5.
      remember (s5_call (dd_x d) (in_avail g2) (s_aout (g_strm g2)) Z_NO_FLUSH) as r eqn:Er.
      cbv beta iota.
      change (out_put (s5_out (fst r)) (in_advance (s5_used (fst r)) (set_z (ZDef (set_dx d (fst r))) g2)))
        with (g_after g2 d r).
      destruct (dcall_nf g2 s2 fed d r Hs2 Ez Hpos Er) as (Hrc & Hs3 & Ha3 & Hemp).
      replace (snd r =? Z_STREAM_ERROR) with false by (symmetry; apply Z.eqb_neq; exact Hrc).
      rewrite Ha3. replace (s_aout (g_strm g2) - (s_aout (g_strm g2) - zlen (s5_out (fst r))))
        with (zlen (s5_out (fst r))) by lia.
      destruct (zlen (s5_out (fst r)) =? 0) eqn:E0.
      - apply Z.eqb_eq in E0. apply SALL_ret. intros s ->. cbn [fst snd].
        split; [reflexivity|]. split; [exact Hs3|]. split; [exact (Hemp E0)|]. split; [rewrite ga_core; exact Hc2|].
        exact (srckeep_trans _ _ _ Hk2 (ga_srckeep g2 d r)).
      - eapply SALL_mono; [exact (IH (g_after g2 d r) s2 fed (snd r) HL Hs3)|].
        intros r' s' (E1 & E2 & E3 & E4 & E5). split; [exact E1|]. split; [exact E2|]. split; [exact E3|].
        split; [rewrite E4, ga_core; exact Hc2|].
        exact (srckeep_trans _ _ _ (srckeep_trans _ _ _ Hk2 (ga_srckeep g2 d r)) E5). }
    pose proof Hs as (d & ops & u & codes & outs & added & Ez & Erun & Hq & Hst & Hops & Efed & Eav & Hby & Hsh & Hw
                      & Hfile).
    pose proof Hsh as (Hsz & Hol & Hx & Hna & Ha0 & Hfd & Hain & Hain31 & Hoff).
    (* #2049 (       m6): the output so far fits, so the fd's file is known (wloop_ok's new premise) *)
    assert (Hlt0 : zlen outs < 2 ^ 62).
    { apply (outs_small ops (dd_x d) u codes outs Erun).
      - eapply Forall_impl; [| exact Hops]. intros o [H1 H2]. split; [exact H1| left; exact H2].
      - pose proof HL as HL0. rewrite Efed, zlen_app' in HL0. assert (0 <= zlen added) by (unfold zlen; lia). lia. }
    destruct (Hfile Hlt0) as (file0 & Eo0 & Hwf0).
    assert (Hb0 : zlen file0 + (s_nout (g_strm g) - x_next (g_x g)) < 2 ^ 62).
    { assert (Hp0 : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
      rewrite <- Hp0, <- zlen_app', <- Eo0. exact Hlt0. }
    (* zlib 1.4 (s2): gz_wloop's handle is [g] with some [again] (MgWLoop.wl_g) *)
    pose proof (wloop_ok vsnprintf gfuel g p s0 file0 Hwf0 Hfd Hx ltac:(lia) Hb0) as WL.
    destruct (wl_g_eq g) as [ag Eag]. rewrite Eag in WL. clear Eag.
    cbn [gz_dloop]. rewrite Z.eqb_refl. cbn [negb andb]. rewrite orb_false_r.
    destruct (s_aout (g_strm g) =? 0) eqn:Ea.
    + (* out is full: write it out first, then reset it *)
      apply Z.eqb_eq in Ea.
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
      intros [g2' r2]. cbv beta iota. intros s (E2 & Hw1 & Hf1). injection E2 as -> ->.
      replace (0 =? -1) with false by reflexivity. cbv iota.
      apply (STEP g2 s); [| unfold g2; cbn; lia | reflexivity | apply srckeep_refl; reflexivity | reflexivity].
      exists d, ops, u, codes, outs, added.
      split; [exact Ez|]. split; [exact Erun|]. split; [exact Hq|]. split; [exact Hst|]. split; [exact Hops|].
      split; [exact Efed|]. split; [exact Eav|]. split; [exact Hby|].
      split.
      { unfold hshape. unfold g2. cbn [g_size g_out g_x x_next g_strm s_nout s_aout g_fd s_ain set_xnext set_nout set_aout
          set_x set_strm set_again].
        change (in_avail (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
          with (in_avail g).
        change (src_off (set_xnext 0 (set_nout 0 (set_aout (g_size g) (set_xnext (s_nout (g_strm g)) (set_again ag g))))))
          with (src_off g).
        split; [exact Hsz|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hfd|].
        split; [exact Hain|]. split; [exact Hain31| exact Hoff]. }
      split; [exact Hw1|].
      intros Hlt. destruct (Hfile Hlt) as (file & Eo & Hwf).
      exists (file ++ out_pend g). split.
      * rewrite Eo. unfold g2, out_pend at 2. cbn. rewrite app_nil_r. reflexivity.
      * apply Hf1; [exact Hwf|].
        assert (Hp : zlen (out_pend g) = s_nout (g_strm g) - x_next (g_x g)) by (unfold out_pend; apply lsub_len; lia).
        rewrite Eo in Hlt. unfold zlen in Hlt, Hp |- *. rewrite length_app in Hlt. lia.
    + (* room in out: deflate now *)
      apply Z.eqb_neq in Ea.
      eapply (SALL_bind (fun s => s = s0)) with (Q := fun r s => r = (g, 0) /\ s = s0).
      { cbn [gret gr_opsMg gzopsMg]. apply SALL_ret. intros s ->. split; reflexivity. }
      intros [g' r'] s [E ->]. injection E as -> ->. cbv beta iota.
      replace (0 =? -1) with false by reflexivity. cbv iota.
      exact (STEP g s0 Hs ltac:(lia) eq_refl (srckeep_refl g g eq_refl eq_refl) s0 eq_refl).
Qed.

End WSess.
