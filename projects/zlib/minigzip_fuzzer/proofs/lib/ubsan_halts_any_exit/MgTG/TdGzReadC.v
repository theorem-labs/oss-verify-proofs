(** * MgTG.TdGzReadC —         (minigzip (b), 2026-11-03): TD_gzread's gz_look at        's [MgT.TdW.tdoW]

    [td_gz_look]: on a handle with no buffers yet ([look_pre]'s left arm: gzopen's handle) or on one whose buffers are
    there with nothing in [in] and inflate's state set ([look_tp]: an ended handle), gz_look reaches no [unr] and the
    caller then owns the returned handle's blocks:
    - the buffers: two mallocs, two fresh contents, inflateInit2 ([TdGzReadB.td_gi_init2]); on a failure the
      buffers it got are freed and gz_error(Z_MEM_ERROR) runs ([TdGzInit.td_gz_error_mem]);
    - gz_avail ([TdGzReadA.td_gz_avail]), with        's [MgRLoad.gz_avail_0] / [gz_avail_mem] for what it returns
      (inflate's state kept);
    - the magic check: inflateReset keeps the state's blocks ([iblk_reset_b3]).
    Section premises: the read fd is in lps's range ([FDR], fit item                           ) and
    [GF : 2 ^ 31 <= Z.of_nat gfuel]. [look_pre_fresh] / [look_pre_ended]: [look_pre] from        's phases. NEW. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From stdpp Require Import list.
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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgGzLemmas MgRFile MgRLoad
  MgRInv.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzWrite TdGzInit TdGzWriteTop TdGzReadA TdGzReadB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** inflateReset keeps the state's blocks (the window's size may change; [ablk] reads the pointer only). *)
Lemma iblk_reset_b3 : forall (i : GISR), MHandle.iblk gr_iblocks (gr_i_reset i) = MHandle.iblk gr_iblocks i.
Proof.
  intros i. unfold gr_i_reset, gi_reset_of.
  match goal with |- context [inflateReset ?a ?b ?c] => destruct (inflateReset a b c) as [[s z] u] end.
  unfold MHandle.iblk, gr_iblocks, IRealS.iblocks. cbn [ii_s ii_w]. destruct (ii_w i); reflexivity.
Qed.

(** g_free on no block. *)
Lemma g_free_none_b3 : forall {CE__ : Ceiling} (P : @assn GSt), mspec P (g_free None) (fun _ => P).
Proof. intros CE__ P. unfold g_free. apply mspec_ret. intros s mo H. exact H. Qed.

Section ReadC.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GF : 2 ^ 31 <= Z.of_nat gfuel.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).
Variable fd : Z.
Variable p : Fs.ino.
Variable F : list Z.
Hypothesis FDR : fd_rangeb fd = true.

(** The magic arm's handle (zlib 1.4, s2 2026-11-12: the arm also stores [junk]). *)
Lemma hb_reset_b3 : forall (g : G) (i : GISR) (j : Z), s_z (g_strm g) = ZInf i ->
  hb (set_direct 0 (set_junk j (set_how GZIP (set_z (ZInf (gr_i_reset i)) g)))) = hb g.
Proof.
  intros g i j E. rewrite !hblk_eq.
  cbn [set_direct set_junk set_how set_z GzDefs.set_strm g_self g_size g_in g_out g_path g_msg g_strm s_z].
  rewrite E. cbn [MHandle.zblk]. rewrite iblk_reset_b3. reflexivity.
Qed.

(** With no buffers, the blocks are the record's, the path's, the message's and the stream state's. *)
Lemma hb_eq0_b3 : forall (g g' : G), g_size g' = 0 -> g_size g = 0 -> g_self g' = g_self g -> g_path g' = g_path g ->
  g_msg g' = g_msg g -> s_z (g_strm g') = s_z (g_strm g) -> hb g' = hb g.
Proof. intros g g' E1 E2 E3 E4 E5 E6. rewrite !hblk_eq. rewrite E1, E2, E3, E4, E5, E6. reflexivity. Qed.

(** The handle at gz_look's magic check: buffers there, nothing in [in], inflate's state set.
    zlib 1.4 (s2, 2026-11-12): APPENDED no stall pending ([again] = 0) and the pair gz_look's first test reads: a
    member completed ([junk] = 0), or gzopen's pair ([junk] = -1, [direct] = 1). *)
Definition look_tp (g1 : G) : Prop :=
  g_fd g1 = fd /\ s_ain (g_strm g1) = 0 /\ g_size g1 = GZBUFSIZE /\ zlen (b_data (g_in g1)) = GZBUFSIZE
  /\ s_src (g_strm g1) = SrcIn (src_off g1) /\ 0 <= src_off g1 <= GZBUFSIZE
  /\ (exists i, s_z (g_strm g1) = ZInf i) /\ errok (g_err g1) /\ g_how g1 = LOOK
  /\ g_again g1 = 0 /\ (g_junk g1 = 0 \/ (g_junk g1 = -1 /\ g_direct g1 = 1)).

Definition look_pre (g : G) : Prop :=
  (g_size g = 0 /\ g_want g = GZBUFSIZE /\ g_fd g = fd /\ errok (g_err g) /\ g_how g = LOOK
   /\ g_again g = 0 /\ g_junk g = -1 /\ g_direct g = 1) \/ look_tp g.

Lemma look_pre_fresh : forall (g : G) (off : Z) (R : list Z),
  rcommon fd g -> errok (g_err g) -> rfresh g off R -> look_pre g.
Proof.
  intros g off R (_ & Hfd & _ & Hw & Hag) He (Hsz & Hh & _ & _ & _ & _ & _ & _ & Hjn & Hdr). left.
  split; [exact Hsz| split; [exact Hw| split; [exact Hfd| split; [exact He| split; [exact Hh|
    split; [exact Hag| split; [exact Hjn| exact Hdr]]]]]]].
Qed.

Lemma look_pre_ended : forall (x : list Z) (g : G) (off : Z) (R : list Z),
  rcommon fd g -> errok (g_err g) -> rended F x g off R -> look_pre g.
Proof.
  intros x g off R (_ & Hfd & _ & _ & Hag) He (Hb & Hh & Ha & _ & _ & Hz & Hj).
  destruct Hb as (Hsz & Hi & _ & Hsrc & Hso & Hsb & _). right.
  split; [exact Hfd|]. split; [exact Ha|]. split; [exact Hsz|]. split; [exact Hi|]. split; [exact Hsrc|].
  split; [lia|]. split; [exact Hz| split; [exact He| split; [exact Hh| split; [exact Hag| exact Hj]]]].
Qed.

(** What gz_look's answer 0 says: a handle still looking has reached the end of the input (eof flag set, nothing
    in [in]); one that moved on (GZIP, COPY) has read at least one byte. *)
Definition look_res (sb : GSt) (off : Z) (r : G * Z) (s : GSt) : Prop :=
  snd r = 0 ->
  (g_how (fst r) = LOOK -> g_eof (fst r) <> 0 /\ s_ain (g_strm (fst r)) = 0)
  /\ (g_how (fst r) <> LOOK -> exists k, 0 < k /\ rst fd p F sb (off + k) s).

Theorem td_gz_look : forall (g : G) (sb s1 : GSt) (off : Z),
  rst fd p F sb off s1 -> look_pre g ->
  tdoW (hb g) (fun s => s = s1) (gz_look gops gfuel g) (fun r => hb (fst r)) (look_res sb off).
Proof.
  intros g sb s1 off Hs1 Hpre.
  unfold gz_look. cbn [gbind gret gunr gzopsMg].
  eapply tdoW_bind with (O1 := fun r => hb (fst r))
    (Q := fun r s => rst fd p F sb off s /\ (snd r = -1 \/ (snd r = 0 /\ look_tp (fst r)))).
  { destruct Hpre as [(Hs0 & Hw & Hfd & He & Hh & Hag & Hjn & Hdr) | Htp].
    2:{ pose proof Htp as (_ & _ & Hsz & _).
        replace (g_size g =? 0) with false by (rewrite Hsz; reflexivity). cbv iota.
        apply tdoW_ret'; [reflexivity|]. intros s ->. split; [exact Hs1| right; split; [reflexivity| exact Htp]]. }
    replace (g_size g =? 0) with true by (rewrite Hs0; reflexivity). cbv iota.
    intros X.
    set (RR := fun s => rst fd p F sb off s /\ gwf s).
    assert (HRR : ghost_only_b3 RR) by (intros s q [A B]; split; [exact A| exact B]).
    eapply (mspec_conseq _ (fun s mo => own_g (hb g ++ X) s mo /\ RR s) _
              (fun r s mo => (own_g (hb (fst r) ++ X) s mo /\ RR s)
                             /\ (snd r = -1 \/ (snd r = 0 /\ look_tp (fst r))))).
    2:{ intros s mo [-> [Ho Hg]]. exact (conj Ho (conj Hs1 Hg)). }
    2:{ intros a s mo [[Ho [Hr Hg]] Hp]. split; [exact (conj Hr Hp)| exact (conj Ho Hg)]. }
    eapply mspec_bind; [apply (g_malloc_spec_R_b3 (hb g ++ X) (g_want g) RR HRR); rewrite Hw; unfold GZBUFSIZE; lia|].
    intros pi. destruct pi as [i|].
    - eapply mspec_bind.
      { eapply mspec_pre; [apply (g_malloc_spec_R_b3 (fst i :: hb g ++ X) (g_want g * 2) RR HRR); rewrite Hw;
                           unfold GZBUFSIZE; lia|].
        intros s mo [[Ho _] Hr]. exact (conj Ho Hr). }
      intros po. destruct po as [o|]; cbv iota.
      + (* both buffers *)
        eapply mspec_bind.
        { eapply mspec_pre; [apply (g_fresh_spec (fun s mo => own_g (fst o :: fst i :: hb g ++ X) s mo /\ RR s)
                                                 i (g_want g))|].
          intros s mo [[Ho _] Hr]. exact (conj Ho Hr). }
        intros inb. apply mspec_pointwise. intros s2 mo2 ((Ho2 & Hr2) & _ & Hil).
        eapply mspec_bind.
        { eapply mspec_pre; [apply (g_fresh_spec (fun s mo => own_g (fst o :: fst i :: hb g ++ X) s mo /\ RR s)
                                                 o (g_want g * 2))|].
          intros s mo [-> ->]. exact (conj Ho2 Hr2). }
        intros outb. cbv zeta.
        eapply mspec_bind.
        { eapply mspec_pre; [apply (td_gi_init2 (fst o :: fst i :: hb g ++ X) RR HRR)|].
          intros s mo [[Ho Hr] _]. exact (conj Ho Hr). }
        intros [is|rc]; cbv iota.
        * (* the stream: the old state's blocks (if any) leave the account *)
          apply mspec_ret. intros s mo [Ho Hr]. cbv beta iota in Ho. cbn [fst snd]. split; [split; [|exact Hr]|].
          -- apply (own_g_app_l_b3 _ (MHandle.zblk gr_dblocks gr_iblocks (s_z (g_strm g)))).
             eapply own_g_perm; [| exact Ho].
             rewrite !hblk_eq.
             cbn [set_z set_src set_ain set_size set_out set_in GzDefs.set_strm g_self g_size g_in g_out g_path
                  g_msg g_strm s_z b_ptr].
             rewrite Hs0, Hw. change (GZBUFSIZE =? 0) with false. change (0 =? 0) with true.
             cbn [oblk app MHandle.zblk]. solve_Permutation.
          -- right. split; [reflexivity|]. unfold look_tp, src_off.
             cbn [set_z set_src set_ain set_size set_out set_in GzDefs.set_strm g_fd g_size g_in g_err g_strm
                  g_how s_ain s_src s_z b_data].
             split; [exact Hfd|]. split; [reflexivity|]. split; [exact Hw|].
             split; [unfold zlen; rewrite Hil, Hw; reflexivity|]. split; [reflexivity|].
             split; [unfold GZBUFSIZE; lia|].
             split; [exists is; reflexivity| split; [exact He| split; [exact Hh| split; [exact Hag|
               right; split; [exact Hjn| exact Hdr]]]]].
        * (* no stream: free both, gz_error *)
          eapply mspec_bind.
          { eapply mspec_pre; [apply (g_free_spec_R_b3 (fst i :: hb g ++ X) o RR HRR)|].
            intros s mo H. exact H. }
          intros u.
          eapply mspec_bind; [apply (g_free_spec_R_b3 (hb g ++ X) i RR HRR)|]. intros u'.
          eapply mspec_bind.
          { eapply mspec_pre; [apply (td_gz_error_mem vsnprintf X _ (Some msg_out_of_memory) RR HRR)|].
            intros s mo [Ho Hr]. split; [| exact Hr].
            rewrite (hb_eq0_b3 g); [exact Ho| reflexivity| exact Hs0| reflexivity| reflexivity| reflexivity|
                                    reflexivity]. }
          intros g'. apply mspec_ret. intros s mo [[Ho Hr] _]. cbn [fst snd].
          split; [split; [exact Ho| exact Hr]| left; reflexivity].
      + (* no [out]: free [in], gz_error *)
        eapply mspec_bind; [apply g_free_none_b3|]. intros u.
        eapply mspec_bind.
        { eapply mspec_pre; [apply (g_free_spec_R_b3 (hb g ++ X) i RR HRR)|]. intros s mo H. exact H. }
        intros u'.
        eapply mspec_bind; [apply (td_gz_error_mem vsnprintf X g (Some msg_out_of_memory) RR HRR)|]. intros g'.
        apply mspec_ret. intros s mo [[Ho Hr] _]. cbn [fst snd].
        split; [split; [exact Ho| exact Hr]| left; reflexivity].
    - (* no [in] *)
      eapply mspec_bind.
      { eapply mspec_pre; [apply (g_malloc_spec_R_b3 (hb g ++ X) (g_want g * 2) RR HRR); rewrite Hw;
                           unfold GZBUFSIZE; lia|].
        intros s mo H. exact H. }
      intros po. destruct po as [o|]; cbv iota.
      + eapply mspec_bind.
        { eapply mspec_pre; [apply (g_free_spec_R_b3 (hb g ++ X) o RR HRR)|]. intros s mo [[Ho _] Hr]. exact (conj Ho Hr). }
        intros u.
        eapply mspec_bind; [apply g_free_none_b3|]. intros u'.
        eapply mspec_bind; [apply (td_gz_error_mem vsnprintf X g (Some msg_out_of_memory) RR HRR)|]. intros g'.
        apply mspec_ret. intros s mo [[Ho Hr] _]. cbn [fst snd].
        split; [split; [exact Ho| exact Hr]| left; reflexivity].
      + eapply mspec_bind; [apply g_free_none_b3|]. intros u.
        eapply mspec_bind; [apply g_free_none_b3|]. intros u'.
        eapply mspec_bind; [apply (td_gz_error_mem vsnprintf X g (Some msg_out_of_memory) RR HRR)|]. intros g'.
        apply mspec_ret. intros s mo [[Ho Hr] _]. cbn [fst snd].
        split; [split; [exact Ho| exact Hr]| left; reflexivity]. }
  intros [g1 r1]. cbv beta iota. cbn [fst snd].
  apply tdoW_pointwise. intros s2 (Hs2 & H1).
  destruct H1 as [-> | (-> & Htp)].
  { replace (-1 =? -1) with true by reflexivity. cbv iota. apply tdoW_ret'; [reflexivity|].
    intros s _ E. cbn [snd] in E. discriminate E. }
  replace (0 =? -1) with false by reflexivity. cbv iota.
  pose proof Htp as (Hfd1 & Ha1 & Hsz1 & Hi1 & Hsrc1 & Hso1 & (i1 & Hz1) & He1 & Hh1 & Hag1 & Hj1).
  pose proof Hs2 as (Hrf2 & _).
  assert (HA : 0 <= s_ain (g_strm g1) < g_size g1) by (rewrite Ha1, Hsz1; unfold GZBUFSIZE; lia).
  assert (HSZ : g_size g1 <= 2 ^ 30) by (rewrite Hsz1; unfold GZBUFSIZE; lia).
  pose proof (td_gz_avail_e vsnprintf gfuel g1 (hb g1) s2 fd p F off Hrf2 Hfd1 FDR HA HSZ GF) as TA.
  (* zlib 1.4 (s2, 2026-11-12): gz_avail on this handle, for both of gz_look's arms: -1, or 0 with the handle
     still looking, no stall, inflate's state kept and the file's offset moved by what is now in [in] *)
  assert (AV : tdoW (hb g1) (fun s => s = s2) (gz_avail gops gfuel g1) (fun r => hb (fst r))
                 (fun r s => snd r = -1
                    \/ (snd r = 0 /\ (s_ain (g_strm (fst r)) = 0 -> g_eof (fst r) <> 0)
                        /\ g_how (fst r) = LOOK /\ g_again (fst r) = 0
                        /\ (exists i, s_z (g_strm (fst r)) = ZInf i) /\ 0 <= s_ain (g_strm (fst r))
                        /\ rst fd p F sb (off + s_ain (g_strm (fst r))) s))).
  { destruct (Z.eq_dec (g_err g1) Z_MEM_ERROR) as [Hmem|Hnm].
    - assert (S1 : SALL (fun s => s = s2) (gz_avail gops gfuel g1) (fun r s => r = (g1, -1) /\ s = s2))
        by (apply gz_avail_mem; exact Hmem).
      apply tdoW_O_eq. eapply tdoW_conseq; [intros s Hq; exact Hq| exact (tdoW_sall _ _ _ _ _ _ TA S1)|].
      intros a s ((Hk & _) & E & _). split; [exact Hk|]. left. rewrite E. reflexivity.
    - assert (Hlive : g_err g1 = Z_OK \/ g_err g1 = Z_BUF_ERROR)
        by (destruct He1 as [E|[E|E]]; [left; exact E| right; exact E| contradiction]).
      assert (S1 : SALL (fun s => s = s2) (gz_avail gops gfuel g1)
                     (fun r s => snd r = 0 /\ exists k, avail_post F g1 off k (fst r) /\ rst fd p F sb (off + k) s)).
      { apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs2].
        apply gz_avail_0; [exact Hfd1| exact Hlive| exact Ha1| rewrite Hsz1; unfold GZBUFSIZE; lia|
          rewrite Hi1, Hsz1; reflexivity| rewrite Hi1; lia| exact Hsrc1| exact Hag1]. }
      apply tdoW_O_eq. eapply tdoW_conseq; [intros s Hq; exact Hq| exact (tdoW_sall _ _ _ _ _ _ TA S1)|].
      intros [ga ra] s ((Hk & Heo) & Er & k & AP & Hr3). cbn [fst snd] in Hk, Heo, Er |- *.
      split; [exact Hk|]. right. split; [exact Er|].
      pose proof AP as ((Hk0 & _) & _ & Hsa & _ & _ & _ & _ & Hka & _).
      destruct (gkA_inv g1 ga Hka) as (_ & _ & _ & _ & _ & _ & Eh & _ & _ & _ & _ & Ez & _ & _ & _ & Eag).
      split; [exact (Heo Er)|]. split; [rewrite Eh; exact Hh1|]. split; [rewrite Eag; exact Hag1|].
      split; [exists i1; rewrite Ez; exact Hz1|]. split; [rewrite Hsa; exact Hk0|].
      rewrite Hsa. exact Hr3. }
  destruct Hj1 as [Hj0 | (Hjm & Hd1)].
  - (* a member completed (junk 0): wait for input, then go to GZIP at once *)
    rewrite Hj0. cbn [Z.eqb]. rewrite orb_true_r. cbv iota. rewrite Ha1. cbn [Z.eqb andb]. cbv iota.
    eapply tdoW_bind with (O1 := fun r => hb (fst (fst r)))
      (Q := fun r s => (snd r = true -> snd (fst r) = 0 ->
                          g_eof (fst (fst r)) <> 0 /\ s_ain (g_strm (fst (fst r))) = 0 /\ g_how (fst (fst r)) = LOOK)
                       /\ (snd r = false -> (exists i, s_z (g_strm (fst (fst r))) = ZInf i)
                             /\ 0 < s_ain (g_strm (fst (fst r))) /\ g_how (fst (fst r)) = LOOK
                             /\ rst fd p F sb (off + s_ain (g_strm (fst (fst r)))) s)).
    { eapply tdoW_bind; [exact AV|].
      intros [ga ra]. apply tdoW_pointwise.
      intros s3 [Er | (Er & Heo & Hh & Hag & Hz & Hpos & Hr3)]; cbn [fst snd] in *; subst ra.
      - replace (-1 =? -1) with true by reflexivity. cbv iota.
        apply tdoW_ret'; [reflexivity|]. intros s _. cbn [fst snd].
        split; [intros _ E; discriminate E| intros Hf; discriminate Hf].
      - replace (0 =? -1) with false by reflexivity. cbv iota.
        destruct (s_ain (g_strm ga) =? 0) eqn:Ea0; cbv iota.
        + apply Z.eqb_eq in Ea0. apply tdoW_ret'; [reflexivity|]. intros s _. cbn [fst snd].
          split; [| intros Hf; discriminate Hf]. intros _ _.
          split; [exact (Heo Ea0)|]. split; [exact Ea0| exact Hh].
        + apply Z.eqb_neq in Ea0. apply tdoW_ret'; [reflexivity|]. intros s Es. subst s. cbn [fst snd].
          split; [intros Hf; discriminate Hf|]. intros _.
          split; [exact Hz|]. split; [lia|]. split; [exact Hh| exact Hr3]. }
    intros [[g2 r2] stop]. cbv beta iota.
    apply tdoW_pointwise. intros s4 (Hq1 & Hq2). cbn [fst snd] in Hq1, Hq2.
    destruct stop.
    { apply tdoW_ret'; [reflexivity|]. intros s Es. subst s. unfold look_res. cbn [fst snd]. intros Er2.
      destruct (Hq1 eq_refl Er2) as (He2 & Ha2 & Hh2).
      split; [intros _; exact (conj He2 Ha2)| intros Hn; contradiction]. }
    destruct (Hq2 eq_refl) as ([i2 Hz2] & Hpos & Hh2 & Hr4).
    rewrite Hz2. cbv iota.
    apply tdoW_ret'; [cbn [fst]; exact (hb_reset_b3 g2 i2 _ Hz2)|]. intros s Es. subst s. unfold look_res.
    cbn [fst snd]. intros _.
    split; [intros E; change (GZIP = LOOK) in E; unfold GZIP, LOOK in E; discriminate E|].
    intros _. exists (s_ain (g_strm g2)). split; [exact Hpos| exact Hr4].
  - (* gzopen's pair (junk -1, direct 1): load the header bytes and test four of them *)
    rewrite Hjm, Hd1. cbn [Z.eqb orb]. cbv iota.
    eapply tdoW_bind; [exact AV|].
    intros [g2 r2]. cbv beta iota. apply tdoW_pointwise.
    intros s4 [Er | (Er & Heo & Hh2 & Hag2 & [i2 Hz2] & Hpos & Hr4)]; cbn [fst snd] in *; subst r2.
    { replace (-1 =? -1) with true by reflexivity. cbv iota. apply tdoW_ret'; [reflexivity|].
      intros s _ E. cbn [snd] in E. discriminate E. }
    replace (0 =? -1) with false by reflexivity. cbv iota.
    rewrite Hag2. cbn [Z.eqb negb andb]. rewrite orb_false_r.
    destruct (s_ain (g_strm g2) =? 0) eqn:Ea0; cbv iota.
    + apply Z.eqb_eq in Ea0. apply tdoW_ret'; [reflexivity|]. intros s _. unfold look_res. cbn [fst snd]. intros _.
      split; [intros _; exact (conj (Heo Ea0) Ea0)| intros Hn; contradiction].
    + apply Z.eqb_neq in Ea0. cbv zeta.
      match goal with |- context [(?a >? 3) && ?b && ?c && ?d && ?e] =>
        destruct ((a >? 3) && b && c && d && e) end; cbv iota.
      * rewrite Hz2. cbv iota.
        apply tdoW_ret'; [cbn [fst]; exact (hb_reset_b3 g2 i2 0 Hz2)|]. intros s Es. subst s. unfold look_res.
        cbn [fst snd]. intros _.
        split; [intros E; change (GZIP = LOOK) in E; unfold GZIP, LOOK in E; discriminate E|].
        intros _. exists (s_ain (g_strm g2)). split; [lia| exact Hr4].
      * apply tdoW_ret'; [cbn [fst]; rewrite !hblk_eq; reflexivity|]. intros s Es. subst s. unfold look_res.
        cbn [fst snd]. intros _.
        split; [intros E; change (COPY = LOOK) in E; unfold COPY, LOOK in E; discriminate E|].
        intros _. exists (s_ain (g_strm g2)). split; [lia| exact Hr4].
Qed.

End ReadC.
