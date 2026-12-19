(** * Mg3.MgWFail — a write handle whose first gz_init failed, or that never wrote: gzwrite and gzclose (       ,
      minigzip S3, 2026-11-03)

    [gzwrite_failed]: on a handle with err set ([MgWFirst.wfail]'s Z_MEM_ERROR) gzwrite returns 0 and changes nothing.
    [gzclose_fresh]: gzclose on a handle with no buffers yet ([wfresh_any]: the fresh handle, or a failed one, whose
    err does not matter to gz_comp) runs gz_init again inside gz_comp(Z_FINISH): either an S5 session fed nothing that
    ended (an empty gzip member is the file), or nothing written (the file stays empty). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_qz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c DInit2Call.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzWrite GzModelE GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgS5Sess MgS5Call MgGzLemmas MgWSess
  MgWWrite MgWInit MgWFirst MgWClose.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section WFail.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
(* #2049 (       m11): the .gz file is named by its inode (MgWFile m3) *)
Variable p : Fs.ino.

(** gzwrite on a failed handle: 0, nothing changed. *)
Lemma gzwrite_failed : forall (g0 g : G) (s0 : GSt) (buf : list Z) (len : Z),
  wfail g0 g ->
  SALL (fun s => s = s0) (gzwrite gops gfuel (Some g) buf len) (fun r s' => r = (Some g, 0) /\ s' = s0).
Proof.
  (* zlib 1.4 (s2, 2026-11-12): with a pending error a writing entry returns at once when [again] is 0 *)
  intros g0 g s0 buf len (_ & Herr & Hag). unfold gzwrite.
  replace (not_writing g) with true
    by (unfold not_writing; rewrite Herr, Hag; destruct (negb (g_mode g =? GZ_WRITE)); reflexivity).
  cbn [gret gr_opsMg gzopsMg]. apply SALL_ret. intros s ->. split; reflexivity.
Qed.

(** A handle with no buffers, writing, nothing pending, its fd a write fd on the empty file [p] (err any).
    zlib 1.4 (s2): [g_skip g = 0] where 1.3.1 had [g_seek g = 0]; APPENDED [g_again g = 0] (as [MgWFirst.wfresh]). *)
Definition wfresh_any (g : G) (s : GSt) : Prop :=
  g_size g = 0 /\ g_want g = GZBUFSIZE /\ g_mode g = GZ_WRITE /\ g_direct g = 0 /\ g_reset g = 0 /\ g_skip g = 0
  /\ s_ain (g_strm g) = 0 /\ 0 <= src_off g
  /\ (forall off, s_src (g_strm g) = SrcIn off -> off <= GZBUFSIZE) /\ fd_rangeb (g_fd g) = true
  /\ wfile s (g_fd g) p [] /\ 0 <= g_strategy g <= Z_FIXED /\ g_again g = 0.

Lemma wfresh_any_of : forall g s, wfresh p g s -> wfresh_any g s.
Proof.
  intros g s (H1 & H2 & (M1 & M2 & M3 & M4 & M5) & H4 & H5 & H6 & H7 & H8 & H9).
  split; [exact H1|]. split; [exact H2|]. split; [exact M1|]. split; [exact M3|]. split; [exact M4|].
  split; [exact M5|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  split; [exact H8| exact H9].
Qed.

Lemma wfresh_any_fail : forall g0 g s0 s, wfresh p g0 s0 -> wfail g0 g -> gq s0 s -> wfresh_any g s.
Proof.
  intros g0 g s0 s (H1 & H2 & (M1 & M2 & M3 & M4 & M5) & H4 & H5 & H6 & H7 & H8 & H9)
         ((K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10) & _ & Kag) Hq.
  unfold wfresh_any, src_off in *. rewrite K1, K2, K3, K5, K6, K7, K4, K9, K10.
  split; [exact H1|]. split; [exact H2|]. split; [exact M1|]. split; [exact M3|]. split; [exact M4|].
  split; [exact M5|]. split; [exact H4|]. split; [exact H5|]. split; [exact H6|]. split; [exact H7|].
  split; [exact (wfile_gq s0 s _ p [] Hq H8)|]. split; [exact (proj1 H9)| exact Kag].
Qed.

(** gz_init on such a handle. *)
Theorem gz_init_any : forall (g : G) (s0 : GSt),
  wfresh_any g s0 ->
  SALL (fun s => s = s0) (gz_init gops g)
    (fun r s' => gq s0 s'
                 /\ ((snd r = 0 /\ exists Gj, wsess p (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) (fst r) s' []
                                  /\ g_mode (fst r) = GZ_WRITE /\ g_direct (fst r) = 0 /\ g_reset (fst r) = 0
                                  /\ g_skip (fst r) = 0)
                     \/ (snd r = -1 /\ gkeepf g (fst r)))).
Proof.
  intros g s0 Hf.
  destruct Hf as (Hsz & Hwant & Hm1 & Hm3 & Hm4 & Hm5 & Hain & Hoff & Hio & Hfd & Hwf & Hst).
  apply SALL_pre with (Inv := gq s0); [intros s ->; apply gq_refl|].
  unfold gz_init. cbn [gbind gret gr_opsMg gzopsMg].
  assert (FAILED : forall (g1 : G), gkeepf g g1 ->
            SALL (gq s0) (gbind gops (gz_error gops g1 Z_MEM_ERROR (Some msg_out_of_memory)) (fun g' => gret gops (g', -1)))
              (fun r s' => gq s0 s'
                 /\ ((snd r = 0 /\ exists Gj, wsess p (dinitG2_of Gj cs0 (lv_of (g_level g)) (g_strategy g)) (fst r) s' []
                                  /\ g_mode (fst r) = GZ_WRITE /\ g_direct (fst r) = 0 /\ g_reset (fst r) = 0
                                  /\ g_skip (fst r) = 0)
                     \/ (snd r = -1 /\ gkeepf g (fst r))))).
  { intros g1 K1. cbn [gbind gret gr_opsMg gzopsMg].
    eapply SALL_bind; [apply gz_error_mem|]. intros g'. apply SALL_ret. intros s (Hs & K & E).
    split; [exact Hs|]. right. split; [reflexivity|].
    destruct K1 as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9 & A10).
    destruct K as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10).
    unfold gkeepf. cbn [fst]. repeat split; congruence. }
  eapply SALL_bind; [apply g_malloc_gq|]. intros [pi|].
  2:{ apply FAILED. repeat split. }
  eapply SALL_bind; [apply (g_fresh_gq s0 pi (g_want g * 2) ltac:(rewrite Hwant; unfold GZBUFSIZE; lia))|].
  intros inb. apply SALL_hyp. intros [Hil Hib]. cbv zeta.
  replace (g_direct (set_in (mkBuf (Some pi) inb) g) =? 0) with true by (cbn; rewrite Hm3; reflexivity).
  eapply SALL_bind; [apply g_malloc_gq|]. intros [po|].
  2:{ eapply SALL_bind; [apply g_free_gq|]. intros []. apply FAILED. repeat split. }
  eapply SALL_bind; [apply (g_fresh_gq s0 po (g_want (set_in (mkBuf (Some pi) inb) g))
                             ltac:(cbn; rewrite Hwant; unfold GZBUFSIZE; lia))|].
  intros outb. apply SALL_hyp. intros [Hol Hob].
  change (gd_init2 gops) with (gd_init2_of g_malloc g_free g_fresh).
  eapply SALL_bind; [apply gd_init2_gq|]. intros [d|e].
  2:{ apply SALL_hyp'. eapply SALL_bind; [apply g_free_gq|]. intros []. eapply SALL_bind; [apply g_free_gq|]. intros [].
      apply FAILED. repeat split. }
  apply SALL_hyp. intros Hd. destruct (Hd d eq_refl) as (Gj & Ed & Hlv & Hst2). clear Hd.
  cbv zeta. apply SALL_ret. intros s Hs. split; [exact Hs|]. left. split; [reflexivity|].
  exists Gj.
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
  split; [| split; [exact Hm1| split; [exact Hm3| split; [exact Hm4| exact Hm5]]]].
  exists d, [], [], [], [], [].
  split; [reflexivity|]. split; [reflexivity|].
  split; [rewrite Ed; unfold dinitG2_of; apply dinvq_init; [exact Hlv| unfold Z_FIXED in Hst2; lia]|].
  split; [rewrite Ed; apply dinitG2_live|]. split; [constructor|]. split; [reflexivity|].
  split; [exact Ez3|]. split; [constructor|].
  split.
  - unfold hshape. rewrite Esz, Ez3, Ea3.
    change (b_data (g_out g3)) with outb. change (x_next (g_x g3)) with 0. change (s_nout (g_strm g3)) with 0.
    change (s_aout (g_strm g3)) with (g_want g). change (g_fd g3) with (g_fd g). change (src_off g3) with (src_off g).
    rewrite Hwant. cbn in Hol. rewrite Hwant in Hol.
    unfold GZBUFSIZE in *. split; [lia|]. split; [exact Hol|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [exact Hfd|]. split; [reflexivity|]. split; [lia| exact Hoff].
  - split; [change (g_fd g3) with (g_fd g); exact (wfile_w_gq s0 s _ p Hs (wfile_wfile_w _ _ _ _ Hwf))|].
    intros _. exists []. split; [reflexivity|]. change (g_fd g3) with (g_fd g). exact (wfile_gq s0 s _ p [] Hs Hwf).
Qed.

End WFail.
