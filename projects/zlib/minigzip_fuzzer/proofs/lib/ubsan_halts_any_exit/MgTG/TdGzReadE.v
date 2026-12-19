(** * MgTG.TdGzReadE —         (minigzip (b), 2026-11-03, TL 12:07Z item 2): S3's TD_gzread at        's
      [MgT.TdW.tdoW], the handle's blocks taken and given

    - [td_gz_fetch_loop]: gz_fetch's loop, by the phase rank [frank] (gzopen's handle 3, a session 2, an ended
      handle 1). A round that goes on moves down: a fresh handle's gz_look reaches a session or stops; a session's
      gz_decomp that produced nothing either ended the stream (an ended handle) or stopped at the end of the input,
      where the loop stops ([TdGzReadD.dec_res]); an ended handle's gz_look cannot start a session, since it would have
      read a byte past the file's end ([TdGzReadC.look_res], [TdGzReadD.rfile_off_uniq]). The loop answers 0 with
      bytes in [out] or at the end of the input ([fetch_res]).
    - [td_gz_read_loop]: gz_read's loop, by [rmeas] (4 per byte still wanted, plus the phase when [out] is empty, 0
      at the end of the input): the copy arm takes a byte, a fetch leaves bytes in [out] or ends the input, a direct
      gz_decomp takes a byte, ends the stream or ends the input.
    - [td_gzread] and [tdW_gzread]: gzread(file, MG_BUFLENW) on a handle in        's read invariant
      ([MgRInv.rph]), S3's text (s3j Mg3/MgS3J, with the fit items                            / -flen).
    The values come from        's SALL facts (MgRLook / MgRRead) through [tdoW_sall]. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRead GzRel GzContracts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MHandle MApi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgGzLemmas MgIStep MgISess
  MgRFile MgRLoad MgRInv MgRLook MgRDecomp MgRRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzWrite TdGzInit TdGzWriteTop TdGzReadA TdGzReadB
  TdGzReadC TdGzReadD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation G := (gzst gptr GDS GISR).

(** gz_fetch's rank: gzopen's handle 3, a session 2, an ended handle 1. *)
Definition frank (g : G) : Z := if g_how g =? LOOK then (if g_size g =? 0 then 3 else 1) else 2.

Lemma frank_le : forall g, 1 <= frank g <= 3.
Proof. intros g. unfold frank. destruct (g_how g =? LOOK); [destruct (g_size g =? 0)|]; lia. Qed.

(** gz_fetch's answer 0: bytes in [out], or the end of the input (eof flag set, nothing in [in]). *)
Definition fetch_res (r : G * Z) : Prop :=
  snd r = 0 -> x_have (g_x (fst r)) <> 0 \/ (g_eof (fst r) <> 0 /\ s_ain (g_strm (fst r)) = 0).

(** gz_read's measure. *)
Definition rmeas (g : G) (len : Z) : Z :=
  if negb (x_have (g_x g) =? 0) then 4 * len
  else if negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0) then 0
  else if g_how g =? LOOK then (if g_size g =? 0 then 4 * len + 3 else 4 * len + 1)
  else 4 * len + 2.

Lemma rmeas_le : forall g len, 0 <= len -> 0 <= rmeas g len <= 4 * len + 3.
Proof.
  intros g len H. unfold rmeas.
  destruct (negb (x_have (g_x g) =? 0)); [lia|].
  destruct (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)); [lia|].
  destruct (g_how g =? LOOK); [destruct (g_size g =? 0)|]; lia.
Qed.

Lemma rmeas_have : forall g len, x_have (g_x g) <> 0 -> rmeas g len = 4 * len.
Proof. intros g len H. unfold rmeas. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

Lemma rmeas_end : forall g len, 0 <= len -> g_eof g <> 0 -> s_ain (g_strm g) = 0 -> rmeas g len <= 4 * len.
Proof.
  intros g len H0 He Ha. unfold rmeas. apply Z.eqb_neq in He. rewrite He, Ha.
  destruct (negb (x_have (g_x g) =? 0)); cbn; lia.
Qed.

Lemma rmeas_open : forall g len, 0 <= len -> x_have (g_x g) = 0 -> ~ (g_eof g <> 0 /\ s_ain (g_strm g) = 0) ->
  4 * len + 1 <= rmeas g len.
Proof.
  intros g len H0 Hx Hn. unfold rmeas. rewrite Hx. cbn [Z.eqb negb].
  destruct (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)) eqn:E.
  - exfalso. apply Hn. apply andb_true_iff in E as [E1 E2]. apply negb_true_iff, Z.eqb_neq in E1.
    apply Z.eqb_eq in E2. split; [exact E1| exact E2].
  - destruct (g_how g =? LOOK); [destruct (g_size g =? 0)|]; lia.
Qed.

Lemma rmeas_ended : forall g len, 0 <= len -> x_have (g_x g) = 0 -> g_how g = LOOK -> g_size g <> 0 ->
  rmeas g len <= 4 * len + 1.
Proof.
  intros g len H0 Hx Hh Hs. unfold rmeas. rewrite Hx, Hh. apply Z.eqb_neq in Hs. rewrite Hs.
  destruct (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)); cbn; lia.
Qed.

Lemma rmeas_gzip : forall g len, x_have (g_x g) = 0 -> (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)) = false ->
  g_how g = GZIP -> rmeas g len = 4 * len + 2.
Proof. intros g len Hx He Hh. unfold rmeas. rewrite Hx, He, Hh. reflexivity. Qed.

Section ReadE.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).
Variable fd : Z.
Variable p : Fs.ino.
Variable F x : list Z.
Hypothesis FDR : fd_rangeb fd = true.
Hypothesis HFL : zlen F <= 4294967290.
Hypothesis FM : fmagic F.
Hypothesis R2 : F <> [] -> r2_fit F x.
Hypothesis IS : F <> [] -> istep_fit F.
Hypothesis PG : F <> [] -> istep_prog F.

Lemma GF31e : 2 ^ 31 <= Z.of_nat gfuel.
Proof. lia. Qed.

(* zlib 1.4 (s2, 2026-11-12): the loop is entered from a LIVE phase ([MgRInv.rph3]: gz_fetch returns -1 at once after
   a serious error), and a round that goes on is in a live phase again. *)
Theorem td_gz_fetch_loop : forall (n : nat) (g : G) (sb s1 : GSt) (off : Z) (R : list Z),
  rst fd p F sb off s1 -> rph3 fd F x g off R -> x_have (g_x g) = 0 -> frank g < Z.of_nat n ->
  tdoW (hb g) (fun s => s = s1) (gz_fetch_loop gops gfuel n g) (fun r => hb (fst r)) (fun r _ => fetch_res r).
Proof.
  induction n as [|n IH]; intros g sb s1 off R Hs1 Hph Hx0 Hm.
  { exfalso. pose proof (frank_le g). cbn [Z.of_nat] in Hm. lia. }
  cbn [gz_fetch_loop]. cbn [gbind gret gunr gzopsMg].
  pose proof Hph as (Hc & He & Hphs).
  eapply tdoW_bind with (O1 := fun r => hb (fst (fst r)))
    (Q := fun r s => (snd r = true -> fetch_res (fst r))
                     /\ (snd r = false -> exists off1, rst fd p F sb off1 s /\ rph3 fd F x (fst (fst r)) off1 R
                           /\ (x_have (g_x (fst (fst r))) = 0 ->
                               (g_eof (fst (fst r)) = 0 \/ s_ain (g_strm (fst (fst r))) <> 0) ->
                               frank (fst (fst r)) < frank g))).
  { destruct Hphs as [Hfr | [Hend | Hgz]].
    - (* gzopen's handle *)
      pose proof Hfr as (Hsz & Hh & _).
      replace (g_how g =? LOOK) with true by (rewrite Hh; reflexivity). cbv iota.
      eapply tdoW_bind.
      { eapply tdoW_sall.
        { exact (td_gz_look vsnprintf gfuel GF31e fd p F FDR g sb s1 off Hs1 (look_pre_fresh fd g off R Hc He Hfr)). }
        apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
        exact (gz_look_fresh vsnprintf gfuel fd p F x FM g sb off R Hc He Hfr). }
      intros [ga ra]. apply tdoW_pointwise. intros s2 (Hlr & off1 & Hs2 & Hlp).
      unfold look_res in Hlr. cbn [fst snd] in Hlr, Hlp.
      destruct Hlp as [(-> & _) | (-> & Hph1)].
      + replace (-1 =? -1) with true by reflexivity. cbv iota. apply tdoW_ret'; [reflexivity|].
        intros s _. cbn [fst snd]. split; [intros _; unfold fetch_res; cbn [snd]; intros E; discriminate E|].
        intros Hf; discriminate Hf.
      + replace (0 =? -1) with false by reflexivity. cbv iota.
        destruct (g_how ga =? LOOK) eqn:Eh; cbv iota.
        * apply Z.eqb_eq in Eh. apply tdoW_ret'; [reflexivity|]. intros s _. cbn [fst snd].
          split; [| intros Hf; discriminate Hf]. intros _. unfold fetch_res. cbn [fst snd]. intros _.
          right. exact (proj1 (Hlr eq_refl) Eh).
        * apply tdoW_ret'; [reflexivity|]. intros s Es. subst s. cbn [fst snd].
          split; [intros Hf; discriminate Hf|]. intros _. exists off1. split; [exact Hs2|]. split; [exact Hph1|].
          intros _ _. unfold frank. rewrite Eh, Hh, Hsz. cbn. lia.
    - (* an ended handle *)
      pose proof Hend as (Hb & Hh & Ha & Ho & _).
      replace (g_how g =? LOOK) with true by (rewrite Hh; reflexivity). cbv iota.
      eapply tdoW_bind.
      { eapply tdoW_sall.
        { exact (td_gz_look vsnprintf gfuel GF31e fd p F FDR g sb s1 off Hs1 (look_pre_ended fd F x g off R Hc He Hend)). }
        apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
        exact (gz_look_ended vsnprintf gfuel fd p F x g sb off R Hc He Hend Hx0). }
      intros [ga ra]. apply tdoW_pointwise. intros s2 (Hlr & off1 & Hs2 & Hlp).
      unfold look_res in Hlr. cbn [fst snd] in Hlr, Hlp.
      destruct Hlp as [(-> & _) | (-> & Hph1)].
      + replace (-1 =? -1) with true by reflexivity. cbv iota. apply tdoW_ret'; [reflexivity|].
        intros s _. cbn [fst snd]. split; [intros _; unfold fetch_res; cbn [snd]; intros E; discriminate E|].
        intros Hf; discriminate Hf.
      + replace (0 =? -1) with false by reflexivity. cbv iota.
        destruct (g_how ga =? LOOK) eqn:Eh; cbv iota.
        * apply Z.eqb_eq in Eh. apply tdoW_ret'; [reflexivity|]. intros s _. cbn [fst snd].
          split; [| intros Hf; discriminate Hf]. intros _. unfold fetch_res. cbn [fst snd]. intros _.
          right. exact (proj1 (Hlr eq_refl) Eh).
        * (* a session would have read past the file's end *)
          exfalso. apply Z.eqb_neq in Eh. destruct (proj2 (Hlr eq_refl) Eh) as (k & Hk & Hrk).
          pose proof (rfile_off_uniq fd p F HFL s2 off1 (off + k) (proj1 Hs2) (proj1 Hrk)) as Eo.
          pose proof (rst_off fd p F sb off1 s2 Hs2) as Hb1. lia.
    - (* a session: gz_decomp to [out] *)
      pose proof Hgz as (_ & Hh & _).
      replace (g_how g =? LOOK) with false by (rewrite Hh; reflexivity).
      replace (g_how g =? COPY) with false by (rewrite Hh; reflexivity).
      replace (g_how g =? GZIP) with true by (rewrite Hh; reflexivity).  (* 1.4: the GZIP test is explicit *)
      cbv iota zeta.
      eapply tdoW_bind.
      { eapply tdoW_sall.
        { exact (td_gz_decomp_out vsnprintf gfuel GFUEL fd p F x FDR HFL R2 IS PG g sb s1 off R Hs1 Hc He Hgz Hx0). }
        apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
        exact (gz_decomp_out vsnprintf gfuel fd p F x R2 IS g sb off R Hc He Hgz Hx0). }
      intros [[gb ob] rb]. apply tdoW_pointwise. intros s2 (Hdr & off1 & Hs2 & Hdp).
      unfold dec_res in Hdr. cbn [fst snd] in Hdr, Hdp.
      destruct Hdp as [(-> & Hph1) | (-> & _)].
      + replace (0 =? -1) with false by reflexivity. cbv iota.
        apply tdoW_ret'; [reflexivity|]. intros s Es. subst s. cbn [fst snd].
        split; [intros Hf; discriminate Hf|]. intros _. exists off1. split; [exact Hs2|]. split; [exact Hph1|].
        intros Hx Hcond. destruct (Hdr eq_refl) as (Hszb & Hfb).
        destruct (g_how gb =? LOOK) eqn:Ehb.
        * apply Z.eqb_eq in Ehb. unfold frank. rewrite Ehb, Hszb, Hh. cbn. lia.
        * exfalso. apply Z.eqb_neq in Ehb. destruct (Hfb Hx Ehb) as (He1 & Ha1).
          destruct Hcond as [E|E]; [exact (He1 E)| exact (E Ha1)].
      + replace (-1 =? -1) with true by reflexivity. cbv iota. apply tdoW_ret'; [reflexivity|].
        intros s _. cbn [fst snd]. split; [intros _; unfold fetch_res; cbn [snd]; intros E; discriminate E|].
        intros Hf; discriminate Hf. }
  intros [[g1 r1] dn]. cbv beta iota. apply tdoW_pointwise. intros s2 (Hd1 & Hn1). cbn [fst snd] in Hd1, Hn1.
  destruct dn; cbv iota.
  { apply tdoW_ret'; [reflexivity|]. intros s _. exact (Hd1 eq_refl). }
  destruct (Hn1 eq_refl) as (off1 & Hs2 & Hph1 & Hrk).
  destruct ((x_have (g_x g1) =? 0) && ((g_eof g1 =? 0) || negb (s_ain (g_strm g1) =? 0))) eqn:Ec; cbv iota.
  - apply andb_true_iff in Ec as [Ec1 Ec2]. apply Z.eqb_eq in Ec1.
    assert (Hcond : g_eof g1 = 0 \/ s_ain (g_strm g1) <> 0).
    { apply orb_true_iff in Ec2 as [E|E]; [left; apply Z.eqb_eq; exact E|].
      right. apply negb_true_iff, Z.eqb_neq in E. exact E. }
    apply (IH g1 sb s2 off1 R Hs2 Hph1 Ec1). specialize (Hrk Ec1 Hcond). rewrite Nat2Z.inj_succ in Hm. lia.
  - apply tdoW_ret'; [reflexivity|]. intros s _. unfold fetch_res. cbn [fst snd]. intros _.
    apply andb_false_iff in Ec as [E|E]; [left; apply Z.eqb_neq; exact E|].
    right. apply orb_false_iff in E as [E1 E2]. apply Z.eqb_neq in E1. apply negb_false_iff, Z.eqb_eq in E2.
    split; [exact E1| exact E2].
Qed.

(* zlib 1.4 (s2, 2026-11-12): the loop is entered from a live phase, or from any phase with output pending
   (MgRRead.gz_read_loop_ok's premise): after an error what is pending is delivered, then the loop stops. *)
Theorem td_gz_read_loop : forall (n : nat) (g : G) (len : Z) (acc : list Z) (sb s1 : GSt) (off : Z) (RA : list Z),
  rst fd p F sb off s1 -> (rph3 fd F x g off RA \/ (rph fd F x g off RA /\ x_have (g_x g) <> 0)) ->
  0 < len <= INT_MAX -> rmeas g len < Z.of_nat n ->
  tdoW (hb g) (fun s => s = s1) (gz_read_loop gops gfuel n g len acc) (fun r => hb (fst (fst r)))
       (fun _ _ => True).
Proof.
  induction n as [|n IH]; intros g len acc sb s1 off RA Hs1 Hin Hlen Hm.
  { exfalso. pose proof (rmeas_le g len ltac:(lia)). cbn [Z.of_nat] in Hm. lia. }
  rewrite Nat2Z.inj_succ in Hm.
  cbn [gz_read_loop]. cbv zeta. cbn [gbind gret gunr gzopsMg].
  assert (Hph : rph fd F x g off RA)
    by (destruct Hin as [H | [H _]]; [exact (rph3_rph fd F x g off _ H)| exact H]).
  destruct (x_have (g_x g) =? 0) eqn:Eh; cbn [negb]; cbv iota.
  2:{ (* copy from [out] *)
    apply Z.eqb_neq in Eh. rewrite (rmeas_have g len Eh) in Hm.
    assert (Hxh : 0 <= x_have (g_x g)).
    { destruct Hph as (_ & _ & [(_ & _ & _ & E & _) | [((_ & _ & _ & _ & _ & _ & _ & _ & H) & _) |
                                 [((_ & _ & _ & _ & _ & _ & _ & _ & H) & _) | (_ & _ & _ & H & _)]]]); lia. }
    set (k1 := Z.min (Z.min len UINT_MAX) (x_have (g_x g))).
    assert (Hk1 : 0 < k1 <= x_have (g_x g) /\ k1 <= len) by (unfold k1, UINT_MAX; lia).
    pose proof (rph_copy fd F x g off RA k1 (x_pos (g_x g) + k1) Hph ltac:(lia)) as Hph1.
    assert (Ehb : hb (set_pos (x_pos (g_x g) + k1) (set_have (x_have (g_x g) - k1) (set_xnext (x_next (g_x g) + k1) g)))
                  = hb g) by (rewrite !hblk_eq; reflexivity).
    (* 1.4: stop after the copy when all is delivered or err is set *)
    match goal with |- context [if (?a || negb ?b) then _ else _] => destruct (a || negb b) eqn:El end; cbv iota.
    - apply tdoW_ret'; [cbn [fst]; exact Ehb| intros; exact I].
    - apply orb_false_iff in El as [El Eerr]. apply Z.eqb_neq in El. apply negb_false_iff, Z.eqb_eq in Eerr.
      assert (Eg : g_err g = Z_OK) by exact Eerr.
      assert (Hph3' : rph3 fd F x (set_pos (x_pos (g_x g) + k1) (set_have (x_have (g_x g) - k1)
                                     (set_xnext (x_next (g_x g) + k1) g))) off
                        (RA ++ lsub (b_data (g_out g)) (x_next (g_x g)) k1)).
      { apply (rph_live fd F x _ off _ Hph1). intros Hm'.
        assert (Hm'' : g_err g = Z_MEM_ERROR) by exact Hm'.
        rewrite Eg in Hm''. vm_compute in Hm''. discriminate Hm''. }
      rewrite <- Ehb.
      apply (IH _ (len - k1) _ sb s1 off _ Hs1 (or_introl Hph3')); [lia|].
      pose proof (rmeas_le (set_pos (x_pos (g_x g) + k1) (set_have (x_have (g_x g) - k1)
                    (set_xnext (x_next (g_x g) + k1) g))) (len - k1) ltac:(lia)). lia. }
  apply Z.eqb_eq in Eh.
  assert (Hph3 : rph3 fd F x g off RA) by (destruct Hin as [H | [_ H]]; [exact H| contradiction]).
  destruct (negb (g_eof g =? 0) && (s_ain (g_strm g) =? 0)) eqn:Eeof; cbv iota.
  { (* at the end of the input: (1.4) "unexpected end of file" inside a member with no error yet *)
    eapply tdoW_bind with (O1 := fun g' => hb g') (Q := fun _ _ => True).
    - destruct ((g_how g =? GZIP) && (g_err g =? Z_OK)); cbv iota.
      + apply td_gz_error_W.
      + apply tdoW_ret'; [reflexivity| intros; exact I].
    - intros g'. apply tdoW_ret'; [reflexivity| intros; exact I]. }
  assert (Hopen : ~ (g_eof g <> 0 /\ s_ain (g_strm g) = 0)).
  { intros (E1 & E2). apply Z.eqb_neq in E1. rewrite E1, E2 in Eeof. cbn in Eeof. discriminate Eeof. }
  pose proof (rmeas_open g len ltac:(lia) Eh Hopen) as Hm1.
  destruct ((g_how g =? LOOK) || (Z.min len UINT_MAX <? g_size g * 2)) eqn:Ef; cbv iota.
  { (* gz_fetch: (1.4) -1 at once after a serious error (again is 0) *)
    unfold gz_fetch. pose proof Hph3 as (Hc & He & _). pose proof Hc as (_ & _ & _ & _ & Hag).
    rewrite Hag. cbn [Z.eqb]. rewrite andb_true_r.
    destruct (negb ((g_err g =? Z_OK) || (g_err g =? Z_BUF_ERROR))) eqn:Enok; cbv iota.
    - (* -1 with nothing pending: gz_read stops *)
      eapply tdoW_bind with (O1 := fun r => hb (fst r)) (Q := fun r _ => r = (g, -1)).
      { apply tdoW_ret'; [reflexivity|]. intros s _. reflexivity. }
      intros [g1 r1]. apply tdoW_pointwise. intros s2 E. injection E as -> ->. cbv beta iota.
      cbn [Z.eqb andb]. rewrite Eh. cbn [Z.eqb]. cbv iota.
      apply tdoW_ret'; [reflexivity| intros; exact I].
    - eapply tdoW_bind.
      { eapply tdoW_sall.
        { apply (td_gz_fetch_loop gfuel g sb s1 off RA Hs1 Hph3 Eh). pose proof (frank_le g). lia. }
        apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
        exact (gz_fetch_loop_ok vsnprintf gfuel fd p F x FM R2 IS gfuel g sb off RA Hph3 Eh). }
      intros [g1 r1]. apply tdoW_pointwise. intros s2 (Hfr & off1 & Hs2 & Hfp).
      unfold fetch_res in Hfr. cbn [fst snd] in Hfr, Hfp. cbv beta iota.
      destruct Hfp as [(-> & Hph1) | (-> & Hph1)].
      + (* 0: bytes in [out], or the end of the input *)
        replace (0 =? -1) with false by reflexivity. cbn [andb]. cbv iota.
        apply (IH g1 len acc sb s2 off1 RA Hs2 (or_introl Hph1) Hlen).
        destruct (Hfr eq_refl) as [Hx1 | (He1 & Ha1)].
        * rewrite (rmeas_have g1 len Hx1). lia.
        * pose proof (rmeas_end g1 len ltac:(lia) He1 Ha1). lia.
      + (* -1: stop unless the failed fetch left output *)
        replace (-1 =? -1) with true by reflexivity. cbn [andb].
        destruct (x_have (g_x g1) =? 0) eqn:Eh1; cbv iota.
        * apply tdoW_ret'; [reflexivity| intros; exact I].
        * apply Z.eqb_neq in Eh1.
          apply (IH g1 len acc sb s2 off1 RA Hs2 (or_intror (conj Hph1 Eh1)) Hlen).
          rewrite (rmeas_have g1 len Eh1). lia. }
  (* large len, GZIP: gz_decomp into the caller's buffer *)
  pose proof Hph3 as (Hc & He & Hphs).
  assert (Hgz : rgzip F x g off RA).
  { destruct Hphs as [(_ & Hh & _) | [(_ & Hh & _) | Hg]]; [| | exact Hg]; rewrite Hh in Ef; discriminate Ef. }
  pose proof Hgz as (_ & Hhz & _).
  replace (g_how g =? COPY) with false by (rewrite Hhz; reflexivity). cbv iota.
  rewrite (rmeas_gzip g len Eh Eeof Hhz) in Hm.
  eapply tdoW_bind.
  { eapply tdoW_sall.
    { exact (td_gz_decomp_user vsnprintf gfuel GFUEL fd p F x FDR HFL R2 IS PG g sb s1 off RA (Z.min len UINT_MAX)
               Hs1 Hc He Hgz Eh ltac:(unfold UINT_MAX, INT_MAX in *; lia)). }
    apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
    exact (gz_decomp_user vsnprintf gfuel fd p F x R2 IS g sb off RA (Z.min len UINT_MAX) Hc He Hgz Eh
             ltac:(unfold UINT_MAX, INT_MAX in *; lia)). }
  intros [[g1 got] r1]. apply tdoW_pointwise. intros s2 (Hdr & off1 & Hs2 & Ehv & Hgot & Hres).
  unfold dec_res in Hdr. cbn [fst snd] in Hdr, Ehv, Hgot, Hres. cbv beta iota zeta. rewrite Ehv.
  assert (Ehb2 : hb (set_pos (x_pos (g_x g1) + zlen got) (set_have 0 g1)) = hb g1) by (rewrite !hblk_eq; reflexivity).
  assert (Hzg : 0 <= zlen got) by (unfold zlen; lia).
  destruct Hres as [(-> & Hph1) | (-> & Hph1)].
  - (* 0: go on unless all is delivered *)
    replace (0 =? -1) with false by reflexivity. rewrite orb_false_r.
    destruct (Hdr eq_refl) as (Hsz1 & Hfe1).
    assert (Hph2 : rph3 fd F x (set_pos (x_pos (g_x g1) + zlen got) (set_have 0 g1)) off1 (RA ++ got))
      by exact Hph1.
    destruct (len - zlen got =? 0) eqn:El; cbv iota.
    + apply tdoW_ret'; [cbn [fst]; exact Ehb2| intros; exact I].
    + apply Z.eqb_neq in El. rewrite <- Ehb2.
      apply (IH _ (len - zlen got) _ sb s2 off1 _ Hs2 (or_introl Hph2)).
      { unfold UINT_MAX in Hgot. clear - Hlen El Hzg Hgot. lia. }
      set (g2 := set_pos (x_pos (g_x g1) + zlen got) (set_have 0 g1)).
      destruct (Z.eq_dec (zlen got) 0) as [Hz0|Hz0].
      * (* nothing produced: the stream ended (an ended handle) or the input did *)
        destruct (Z.eq_dec (g_how g1) LOOK) as [Hl|Hl].
        -- assert (Hle : rmeas g2 (len - zlen got) <= 4 * (len - zlen got) + 1).
           { apply rmeas_ended; [lia| reflexivity| exact Hl| change (g_size g2) with (g_size g1); rewrite Hsz1; unfold GZBUFSIZE; lia]. }
           clear - Hle Hm Hz0. lia.
        -- destruct (Hfe1 ltac:(rewrite Ehv; exact Hz0) Hl) as (He1 & Ha1).
           assert (Hle : rmeas g2 (len - zlen got) <= 4 * (len - zlen got)).
           { apply rmeas_end; [lia| exact He1| exact Ha1]. }
           clear - Hle Hm Hz0. lia.
      * pose proof (rmeas_le g2 (len - zlen got) ltac:(clear - Hgot; unfold UINT_MAX in Hgot; lia)) as Hle.
        clear - Hle Hm Hz0 Hzg. lia.
  - (* -1: stop; what was produced is kept *)
    replace (-1 =? -1) with true by reflexivity. rewrite orb_true_r. cbv iota.
    apply tdoW_ret'; [cbn [fst]; exact Ehb2| intros; exact I].
Qed.

Theorem td_gzread : forall (g : G) (s0 : GSt) (off : Z) (R : list Z),
  rfile s0 fd p F off -> rph fd F x g off R ->
  tdoW (hb g) (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun r => hbo (fst (fst r)))
       (fun _ _ => True).
Proof.
  intros g s0 off R Hrf Hph.
  assert (Hs0 : rst fd p F s0 off s0) by (split; [exact Hrf| apply rq_refl]).
  pose proof Hph as (Hc & He & _). pose proof Hc as (Hmd & Hfd & Hsk & Hw & Hag).
  unfold gzread. cbn [gbind gret gunr gzopsMg].
  destruct (not_reading g) eqn:Enr; cbv iota.
  { apply tdoW_ret'; [reflexivity| intros; exact I]. }
  (* zlib 1.4 (s2, 2026-11-12): the entry test passes a handle with a serious error while output is pending, so
     the loop is entered from a live phase or with output pending (MgRRead.gzread_ok's step) *)
  assert (Hin : rph3 fd F x g off R \/ (rph fd F x g off R /\ x_have (g_x g) <> 0)).
  { destruct (x_have (g_x g) =? 0) eqn:Eh0.
    - left. apply (rph_live fd F x g off R Hph). intros Hmem.
      unfold not_reading, read_blocked in Enr. rewrite Hmd, Hmem, Hag, Eh0 in Enr. discriminate Enr.
    - right. split; [exact Hph| apply Z.eqb_neq; exact Eh0]. }
  replace (MG_BUFLENW >? INT_MAX) with false by reflexivity.
  (* read_unstall: again is 0 *)
  unfold read_unstall. rewrite Hag. cbn [Z.eqb negb gbind gret gunr gzopsMg]. cbv iota.
  eapply tdoW_bind with (O1 := fun g0 => hb g0) (Q := fun g0 s => g0 = g /\ s = s0).
  { apply tdoW_ret'; [reflexivity|]. intros s ->. split; reflexivity. }
  intros g0. apply tdoW_pointwise. intros s1 (-> & ->). cbv beta iota.
  eapply tdoW_bind with (O1 := fun r => hb (fst r)) (Q := fun _ _ => True).
  { unfold gz_read. cbn [gbind gret gunr gzopsMg].
    replace (MG_BUFLENW =? 0) with false by reflexivity. cbv iota.
    unfold gz_skip_pending. rewrite Hsk. cbn [Z.eqb negb gbind gret gzopsMg]. cbv iota.
    eapply tdoW_bind with (O1 := fun r => hb (fst r)) (Q := fun r s => r = (g, 0) /\ s = s0).
    { apply tdoW_ret'; [reflexivity|]. intros s ->. split; reflexivity. }
    intros [g0 r0]. apply tdoW_pointwise. intros s1 (E & ->). injection E as -> ->.
    replace (0 =? -1) with false by reflexivity. cbv iota.
    eapply tdoW_bind.
    { apply (td_gz_read_loop gfuel g MG_BUFLENW [] s0 s0 off R Hs0 Hin); [unfold MG_BUFLENW, INT_MAX; lia|].
      pose proof (rmeas_le g MG_BUFLENW ltac:(unfold MG_BUFLENW; lia)). unfold MG_BUFLENW in *. lia. }
    intros [[g2 got] lft]. cbv beta iota.
    apply tdoW_ret'; [| intros; exact I].
    cbn [fst]. try (match goal with |- context [if ?c then _ else _] => destruct c end); rewrite ?hblk_eq; reflexivity. }
  intros [g1 got]. cbv beta iota zeta.
  destruct ((zlen got =? 0) && negb ((g_err g1 =? Z_OK) || (g_err g1 =? Z_BUF_ERROR))); cbv iota;
    [apply tdoW_ret'; [reflexivity| intros; exact I]|].
  (* 1.4's stall arm (a gz_error): not taken at the instance, walked all the same *)
  destruct ((zlen got =? 0) && negb (g_again g1 =? 0)); cbv iota.
  - eapply tdoW_bind; [apply td_gz_error_W|]. intros g'. apply tdoW_ret'; [reflexivity| intros; exact I].
  - apply tdoW_ret'; [reflexivity| intros; exact I].
Qed.

End ReadE.

(** S3's TD_gzread (s3j Mg3/MgS3J's text), at [GFUEL]; the read fd holds an inode [i] (State.FdFile). *)
Theorem tdW_gzread : forall {CE__ : Ceiling} {RN__ : RunRnd} (vsnprintf : list Z -> list gz_arg -> option (list Z))
    (gfuel : nat), 2 ^ 62 + 4 <= Z.of_nat gfuel ->
  forall (i : Fs.ino) (F x : list Z) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  zlen F <= 4294967290 -> fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> (F <> [] -> istep_prog F) ->
  rfile s0 fd i F off -> fd_rangeb fd = true -> rph fd F x g off R ->
  tdoW (MHandle.hblk gr_dblocks gr_iblocks (Some g)) (fun s => s = s0)
       (gzread (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                  gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end) gfuel (Some g) MG_BUFLENW)
       (fun r => hbo (fst (fst r))) (fun _ _ => True).
Proof.
  intros CE__ RN__ vsnprintf gfuel GFUEL i F x g s0 fd off R HFL FM R2 IS PG Hrf FDR Hph.
  exact (td_gzread vsnprintf gfuel GFUEL fd i F x FDR HFL FM R2 IS PG g s0 off R Hrf Hph).
Qed.
