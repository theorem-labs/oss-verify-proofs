(** * Mg3.MgWFirst — the first gzwrite on a fresh write handle: gz_init and its failure (       , minigzip S3,
      2026-11-03)

    [wfresh g s]: the handle gzopen(path, "wb..") returns (no buffers yet, writing with no error, nothing pending,
    its fd a write fd on the empty file [p]).  [gz_init_ok]: gz_init either allocates and starts the session at
    deflateInit2's state [dinitG2_of G cs0 lv st] (MgWInit) with nothing fed ([MgWWrite.wstate]), or fails with
    Z_MEM_ERROR and no buffers ([wfail]); the ghost's files are kept either way.  [gzwrite_first_ok]: the first
    gzwrite then returns [len] with the session fed the bytes, or 0 on a failed handle. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c DInit2Call.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite GzModelE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgS5Sess MgGzLemmas MgWSess MgWWrite
  MgWInit.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WFirst.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
(* #2049 (       m7): the .gz file is named by its inode (MgWFile m3) *)
Variable p : Fs.ino.

(** The fields gz_error and a failed gz_init keep.  zlib 1.4 (s2, 2026-11-12): [g_skip] where the 1.3.1 text had
    [g_seek] (the writing entries test state->skip; g_seek is a ghost at 1.4). *)
Definition gkeepf (g g' : G) : Prop :=
  g_size g' = g_size g /\ g_mode g' = g_mode g /\ g_fd g' = g_fd g /\ g_want g' = g_want g
  /\ g_direct g' = g_direct g /\ g_skip g' = g_skip g /\ g_reset g' = g_reset g /\ g_level g' = g_level g
  /\ g_strategy g' = g_strategy g /\ g_strm g' = g_strm g.

(** gzopen(path, "wb..")'s handle.  zlib 1.4: APPENDED [g_again g = 0] (gz_reset sets it; with a pending error a
    writing entry returns at once only when [again] is 0: [GzWrite.not_writing]). *)
Definition wfresh (g : G) (s : GSt) : Prop :=
  g_size g = 0 /\ g_want g = GZBUFSIZE /\ wmode g /\ s_ain (g_strm g) = 0 /\ 0 <= src_off g
  /\ (forall off, s_src (g_strm g) = SrcIn off -> off <= GZBUFSIZE) /\ fd_rangeb (g_fd g) = true
  /\ wfile s (g_fd g) p [] /\ 0 <= g_strategy g <= Z_FIXED /\ g_again g = 0.

(** A handle whose gz_init failed: no buffers, err = Z_MEM_ERROR, otherwise the fresh handle's fields.  zlib 1.4:
    APPENDED [g_again g = 0] (so that the next gzwrite returns 0 at once). *)
Definition wfail (g0 g : G) : Prop := gkeepf g0 g /\ g_err g = Z_MEM_ERROR /\ g_again g = 0.

Lemma gz_error_mem : forall (s0 : GSt) (g : G) (m : list Z),
  SALL (gq s0) (gz_error gops g Z_MEM_ERROR (Some m))
    (fun g' s => gq s0 s /\ gkeepf g g' /\ g_err g' = Z_MEM_ERROR /\ g_again g' = g_again g).
Proof.
  intros s0 g m. unfold gz_error. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun g1 s => gq s0 s /\ gkeepf g g1 /\ g_again g1 = g_again g).
  - destruct (g_msg g) as [[q bs]|].
    + eapply SALL_bind with (Q := fun _ s => gq s0 s).
      * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply g_free_gq| apply ret_gq].
      * intros []. apply SALL_ret. intros s Hs. split; [exact Hs| repeat split].
    + apply SALL_ret. intros s Hs. split; [exact Hs| repeat split].
  - (* zlib 1.4: gz_error has no x.have branch (a fatal error keeps x.have) *)
    intros g1. cbv zeta.
    replace (Z_MEM_ERROR =? Z_MEM_ERROR) with true by reflexivity. cbv iota.
    apply SALL_ret. intros s (Hs & K & Ea). split; [exact Hs|]. split; [| split; [reflexivity| exact Ea]].
    destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10).
    repeat split; assumption.
Qed.

Lemma SALL_hyp : forall {A} (Inv : GSt -> Prop) (P : Prop) (m : @M GSt A) (Q : A -> GSt -> Prop),
  (P -> SALL Inv m Q) -> SALL (fun s => Inv s /\ P) m Q.
Proof. intros A Inv P m Q H s [Hs HP]. exact (H HP s Hs). Qed.

Lemma SALL_hyp' : forall {A} (Inv : GSt -> Prop) (P : Prop) (m : @M GSt A) (Q : A -> GSt -> Prop),
  SALL Inv m Q -> SALL (fun s => Inv s /\ P) m Q.
Proof. intros A Inv P m Q H s [Hs _]. exact (H s Hs). Qed.

Lemma in_avail_zero : forall (g : G), s_ain (g_strm g) = 0 -> in_avail g = [].
Proof. intros g E. unfold in_avail. rewrite E. destruct (s_src (g_strm g)); reflexivity. Qed.

Definition lv_of (level : Z) : Z := if level =? Z_DEFAULT_COMPRESSION then 6 else level.

(** gz_init on a fresh handle. *)
Theorem gz_init_ok : forall (g : G) (s0 : GSt),
  wfresh g s0 ->
  SALL (fun s => s = s0) (gz_init gops g)
    (fun r s' => gq s0 s'
                 /\ ((snd r = 0 /\ exists Gj, wstate p (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) (fst r) s' []
                                  /\ g_fd (fst r) = g_fd g)
                     \/ (snd r = -1 /\ wfail g (fst r)))).
Proof.
  intros g s0 Hf.
  destruct Hf as (Hsz & Hwant & Hm & Hain & Hoff & Hio & Hfd & Hwf & Hst & Hag0).
  pose proof Hm as (Hm1 & Hm2 & Hm3 & Hm4 & Hm5).
  apply SALL_pre with (Inv := gq s0); [intros s ->; apply gq_refl|].
  unfold gz_init. cbn [gbind gret gr_opsMg gzopsMg].
  assert (FAILED : forall (g1 : G), gkeepf g g1 -> g_again g1 = 0 ->
            SALL (gq s0) (gbind gops (gz_error gops g1 Z_MEM_ERROR (Some msg_out_of_memory)) (fun g' => gret gops (g', -1)))
              (fun r s' => gq s0 s'
                 /\ ((snd r = 0 /\ exists Gj, wstate p (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) (fst r) s' []
                                  /\ g_fd (fst r) = g_fd g)
                     \/ (snd r = -1 /\ wfail g (fst r))))).
  { intros g1 K1 Ka1. cbn [gbind gret gr_opsMg gzopsMg].
    eapply SALL_bind; [apply gz_error_mem|]. intros g'. apply SALL_ret. intros s (Hs & K & E & Ea).
    split; [exact Hs|]. right. split; [reflexivity|].
    split; [| split; [exact E| cbn [fst]; rewrite Ea; exact Ka1]].
    destruct K1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
    destruct K as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    unfold gkeepf. cbn [fst]. repeat split; congruence. }
  eapply SALL_bind; [apply g_malloc_gq|]. intros [pi|].
  2:{ apply FAILED; [repeat split| exact Hag0]. }
  eapply SALL_bind; [apply (g_fresh_gq s0 pi (g_want g * 2) ltac:(rewrite Hwant; unfold GZBUFSIZE; lia))|].
  intros inb. apply SALL_hyp. intros [Hil Hib]. cbv zeta.
  replace (g_direct (set_in (mkBuf (Some pi) inb) g) =? 0) with true by (cbn; rewrite Hm3; reflexivity).
  eapply SALL_bind; [apply g_malloc_gq|]. intros [po|].
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. apply FAILED; [repeat split| exact Hag0]. }
  eapply SALL_bind; [apply (g_fresh_gq s0 po (g_want (set_in (mkBuf (Some pi) inb) g))
                             ltac:(cbn; rewrite Hwant; unfold GZBUFSIZE; lia))|].
  intros outb. apply SALL_hyp. intros [Hol Hob].
  change (gd_init2 gops) with (gd_init2_of g_malloc g_free g_fresh).
  eapply SALL_bind; [apply gd_init2_gq|]. intros [d|e].
  2:{ apply SALL_hyp'. eapply SALL_bind; [apply g_free_gq|]. intros []. eapply SALL_bind; [apply g_free_gq|]. intros [].
      apply FAILED; [repeat split| exact Hag0]. }
  apply SALL_hyp. intros Hd. destruct (Hd d eq_refl) as (Gj & Ed & Hlv & Hst2). clear Hd.
  cbv zeta. apply SALL_ret. intros s Hs. split; [exact Hs|]. left. split; [reflexivity|].
  exists Gj. split; [| reflexivity].
  cbn [g_level g_strategy set_out set_in] in Ed, Hlv, Hst2. change (lv_of (g_level g)) with
    (if g_level g =? Z_DEFAULT_COMPRESSION then 6 else g_level g). rewrite <- Ed.
  set (g3 := set_xnext 0 (set_nout 0 (set_aout (g_size (set_size (g_want (set_out (mkBuf (Some po) outb)
               (set_in (mkBuf (Some pi) inb) g))) (set_z (ZDef d) (set_out (mkBuf (Some po) outb)
               (set_in (mkBuf (Some pi) inb) g)))))
               (set_size (g_want (set_out (mkBuf (Some po) outb) (set_in (mkBuf (Some pi) inb) g)))
                  (set_z (ZDef d) (set_out (mkBuf (Some po) outb) (set_in (mkBuf (Some pi) inb) g))))))).
  change (fst (g3, 0)) with g3.
  assert (Ea3 : s_ain (g_strm g3) = 0) by exact Hain.
  assert (Ez3 : in_avail g3 = []) by (apply in_avail_zero; exact Ea3).
  assert (Esz : g_size g3 = GZBUFSIZE) by exact Hwant.
  split; [| split; [| split]].
  - exists d, [], [], [], [], [].
    split; [reflexivity|]. split; [reflexivity|].
    split; [rewrite Ed; unfold dinitG2_of; apply dinvq_init; [exact Hlv| unfold Z_FIXED in Hst2; lia]|].
    split; [rewrite Ed; apply dinitG2_live|]. split; [constructor|]. split; [reflexivity|].
    split; [exact Ez3|]. split; [constructor|].
    split.
    + unfold hshape. rewrite Esz, Ez3, Ea3.
      change (b_data (g_out g3)) with outb. change (x_next (g_x g3)) with 0. change (s_nout (g_strm g3)) with 0.
      change (s_aout (g_strm g3)) with (g_want g). change (g_fd g3) with (g_fd g). change (src_off g3) with (src_off g).
      rewrite Hwant. cbn in Hol. rewrite Hwant in Hol.
      unfold GZBUFSIZE in *. split; [lia|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|].
      split; [exact Hfd|]. split; [reflexivity|]. split; [lia| exact Hoff].
    + split; [change (g_fd g3) with (g_fd g); exact (wfile_w_gq s0 s _ p Hs (wfile_wfile_w _ _ _ _ Hwf))|].
      intros _. exists []. split; [reflexivity|]. change (g_fd g3) with (g_fd g). exact (wfile_gq s0 s _ p [] Hs Hwf).
  - exact Hm.
  - unfold ishape. rewrite Esz. change (b_data (g_in g3)) with inb. cbn in Hil. rewrite Hwant in Hil.
    split; [unfold GZBUFSIZE in *; lia|]. split; [exact Hib|].
    intros off E. rewrite Ea3. change (s_src (g_strm g3)) with (s_src (g_strm g)) in E. pose proof (Hio off E). lia.
  - intros Hn. exfalso. apply Hn. exact Ea3.
Qed.

(** gz_write on a fresh handle (the body of the first gzwrite; zlib 1.4 (s2, 2026-11-12): split off, because gzwrite
    now calls gz_error(state, Z_OK, NULL) before it). *)
Lemma gz_write_first_ok : forall (g : G) (s0 : GSt) (buf : list Z),
  (* #2049 (       m7): the level's range and the fed bound, for the output bound (MgWWrite's X0, HLf) *)
  wfresh g s0 -> 0 <= lv_of (g_level g) <= 9 -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 -> zlen buf <= 1048576 ->
  SALL (fun s => s = s0) (gz_write gops gfuel g buf (zlen buf))
    (fun r s' => (snd r = zlen buf /\ exists Gj,
                    wstate p (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) (fst r) s' buf)
                 \/ (snd r = 0 /\ wfail g (fst r) /\ gq s0 s')).
Proof.
  intros g s0 buf Hf Hlv Hb Hl HLb.
  pose proof Hf as (_ & _ & _ & _ & _ & _ & _ & _ & Hstr & _).
  pose proof Hf as (Hsz & _ & (Hm1 & Hm2 & _) & _).
  cbn [gbind gret gr_opsMg gzopsMg].
  unfold gz_write. replace (zlen buf =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  rewrite Hsz. cbn [Z.eqb]. cbv iota.
  eapply SALL_bind; [exact (gz_init_ok g s0 Hf)|].
  intros [g0 r0] s (Hq & [(E0 & Gj & Hw0 & Efd)| (E0 & Hf0)]); cbn [fst snd] in *; subst r0.
  - (* the session started: gz_write's rest is gz_write on the handle with buffers *)
    assert (HX0 : exists (Gj' : N -> Z -> Z) (lv' st' : Z),
              0 <= lv' <= 9 /\ 0 <= st' <= Z_FIXED
              /\ dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g) = dinitG2_of Gj' cs0 lv' st')
      by (exists Gj, (lv_of (g_level g)), (g_strategy g); split; [exact Hlv|]; split; [exact Hstr| reflexivity]).
    pose proof (gz_write_ok vsnprintf gfuel p (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) HX0 g0 s [] buf
                  Hw0 Hb Hl ltac:(rewrite app_nil_l; exact HLb)) as H.
    pose proof Hw0 as ((d & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ((Hsz0 & _) & _) & _) & _).
    unfold gz_write in H. replace (zlen buf =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia).
    replace (g_size g0 =? 0) with false in H by (symmetry; apply Z.eqb_neq; lia). cbn [gbind gret gr_opsMg gzopsMg] in H.
    cbv beta iota. replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply all_ret_mono; [| exact (H s eq_refl)].
    intros [|[[g1 r1] s1]]; cbn [okS]; [intros; exact I|]. intros (E1 & E2). cbn [fst snd] in E1, E2.
    left. split; [exact E1|]. exists Gj. exact E2.
  - cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota. unfold mret. cbn [all_ret okS fst snd].
    right. split; [reflexivity|]. split; [exact Hf0| exact Hq].
Qed.

(** The first gzwrite on a fresh handle.  zlib 1.4: gz_error(state, Z_OK, NULL) first ([MgWWrite.gz_error_ok_w]:
    the handle but for err / msg, the state but for the allocator's ghost), then [gz_write_first_ok]. *)
Theorem gzwrite_first_ok : forall (g : G) (s0 : GSt) (buf : list Z),
  (* #2049 (       m7): as gz_write_first_ok *)
  wfresh g s0 -> 0 <= lv_of (g_level g) <= 9 -> bytes_ok buf -> 0 < zlen buf < 2 ^ 31 -> zlen buf <= 1048576 ->
  SALL (fun s => s = s0) (gzwrite gops gfuel (Some g) buf (zlen buf))
    (fun r s' => (snd r = zlen buf /\ exists g' Gj, fst r = Some g'
                   /\ wstate p (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) g' s' buf)
                 \/ (snd r = 0 /\ exists g', fst r = Some g' /\ wfail g g' /\ gq s0 s')).
Proof.
  intros g s0 buf Hf Hlv Hb Hl HLb.
  pose proof Hf as (Hsz & Hwant & Hm & Hain & Hoff & Hio & Hfd & Hwf & Hst).
  pose proof Hm as (Hm1 & Hm2 & Hm3 & Hm4 & Hm5).
  unfold gzwrite. replace (not_writing g) with false by (unfold not_writing; rewrite Hm1, Hm2; reflexivity).
  replace (zlen buf >? INT_MAX) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; unfold INT_MAX; lia).
  cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind; [exact (gz_error_ok_w vsnprintf s0 g)|].
  intros g1 s (HQ & Eg1). cbv beta iota.
  assert (Hf1 : wfresh g1 s).
  { destruct Eg1 as [-> | ->];
      (split; [exact Hsz|]; split; [exact Hwant|];
       split; [split; [exact Hm1| split; [reflexivity| split; [exact Hm3| split; [exact Hm4| exact Hm5]]]]|];
       split; [exact Hain|]; split; [exact Hoff|]; split; [exact Hio|]; split; [exact Hfd|];
       split; [exact (wfile_gq s0 s _ p [] HQ Hwf)| exact Hst]). }
  assert (Hlv1 : 0 <= lv_of (g_level g1) <= 9) by (destruct Eg1 as [-> | ->]; first [exact Hlv | (cbn; exact Hlv)]).
  eapply (SALL_bind (fun s' => s' = s)); [exact (gz_write_first_ok g1 s buf Hf1 Hlv1 Hb Hl HLb)| | reflexivity].
  intros [g' r] s' H. cbv beta iota. unfold mret. cbn [all_ret okS fst snd] in H |- *.
  destruct H as [(E & Gj & Hw')| (E & Hf' & Hq)].
  - left. split; [exact E|]. exists g', Gj. split; [reflexivity|].
    destruct Eg1 as [-> | ->]; exact Hw'.
  - right. split; [exact E|]. exists g'. split; [reflexivity|].
    split; [destruct Eg1 as [-> | ->]; exact Hf'|].
    destruct HQ as [A1 A2]. destruct Hq as [B1 B2]. split; [rewrite B1; exact A1| rewrite B2; exact A2].
Qed.

End WFirst.
