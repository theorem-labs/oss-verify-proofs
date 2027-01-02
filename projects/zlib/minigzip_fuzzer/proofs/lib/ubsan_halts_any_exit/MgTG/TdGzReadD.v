(** * MgTG.TdGzReadD —         (minigzip (b), 2026-11-03): TD_gzread's gz_decomp at        's [MgT.TdW.tdoW]

    [td_gz_decomp_loop]: in        's session phase ([MgRDecomp.dinv]), gz_decomp's inflate loop reaches no [unr]
    when its fuel is above [dmeas] = the file's bytes left + [avail_in] + [avail_out], and the caller then owns the
    returned handle's blocks. Each round mirrors        's [gz_decomp_loop_ok]:
    - the fill ([TdGzReadA.td_gz_avail], with [MgRLoad.gz_avail_0] and [MgRDecomp.decomp_fill] for what it returns;
      the two offsets agree, [rfile_off_uniq]): [dmeas] kept;
    - "unexpected end of file": gz_error ([TdGzReadB.td_gz_error]);
    - the inflate call ([TdGzReadB.td_gi_inflate]: the stream's blocks, plus a window it allocates); R1's
      [r2_fit] / [istep_fit] as         uses them, and inflate's progress [istep_prog]: a round that goes on
      answered Z_OK (Z_BUF_ERROR needs no input, but [in] is not empty), so it consumed or wrote a byte and [dmeas]
      drops.
    [td_gz_decomp]: gz_decomp, the loop at [gfuel] ([GFUEL] and the file bound [HFL]); [td_gz_decomp_out] /
    [td_gz_decomp_user]: at        's [MgRRead.gz_decomp_out] / [gz_decomp_user] premises.
    Section premises: [FDR] (the read fd in lps's range), [GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel], [HFL : zlen F <=
    4294967290] (fit items                            / -flen), R1's [R2] / [IS] and [PG] (istep_prog). NEW. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgGzLemmas MgIStep MgISess
  MgRFile MgRLoad MgRInv MgRLook MgRDecomp.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgTG Require Import TdGzWrite TdGzInit TdGzWriteTop TdGzReadA TdGzReadB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

(** The blocks given are the blocks taken, up to order. *)
Lemma tdoW_perm_O : forall {CE__ : Ceiling} {A} (O1 O2 : list bptr) (Inv : GSt -> Prop) (m : M GSt A)
    (O' : A -> list bptr) (P : A -> GSt -> Prop),
  Permutation O1 O2 -> tdoW O1 Inv m O' P -> tdoW O2 Inv m O' P.
Proof.
  intros CE__ A O1 O2 Inv m O' P HP H. eapply tdoW_perm; [exact HP| intros a; apply Permutation_refl| exact H].
Qed.

Section ReadD.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Local Notation gops := (gzopsMg GzStrerrorW.gm_strerrorW vsnprintf gr_d_init2 gr_d_deflate gr_d_reset gr_d_params
                          gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end).
Local Notation G := (gzst gptr GDS GISR).
Local Notation hb g := (MHandle.hblk gr_dblocks gr_iblocks (Some g)).
Variable fd : Z.
Variable p : Fs.ino.
Variable F x : list Z.
Hypothesis FDR : fd_rangeb fd = true.
Hypothesis HFL : zlen F <= 4294967290.
Hypothesis R2 : F <> [] -> r2_fit F x.
Hypothesis IS : F <> [] -> istep_fit F.
Hypothesis PG : F <> [] -> istep_prog F.

Lemma GF31 : 2 ^ 31 <= Z.of_nat gfuel.
Proof. lia. Qed.

(** The handle's blocks but the stream state's. *)
Definition hbr (g : G) : list bptr :=
  fst (g_self g) :: (if g_size g =? 0 then [] else oblk (b_ptr (g_in g)) ++ oblk (b_ptr (g_out g)))
    ++ [fst (fst (g_path g))] ++ oblk (option_map fst (g_msg g)).

Lemma hb_split : forall (g : G), hb g = hbr g ++ MHandle.zblk gr_dblocks gr_iblocks (s_z (g_strm g)).
Proof. intros g. rewrite hblk_eq. unfold hbr. cbn [app]. rewrite <- app_assoc. reflexivity. Qed.

Lemma hbr_gkF : forall (g g' : G), gkF g' = gkF g -> hbr g' = hbr g.
Proof.
  intros g g' H. unfold gkF in H.
  (* zlib 1.4 (s2): gkF's tuple ends with [again] *)
  injection H as E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 E13 E14 E15 E16 E17 E18 E19 E20 E21 E22.
  unfold hbr. rewrite E1, E5, E6, E8, E9, E21. reflexivity.
Qed.

(** gz_error at [tdoW]. *)
Lemma td_gz_error_W : forall (Inv : GSt -> Prop) (g : G) (err : Z) (msg : option (list Z)),
  tdoW (hb g) Inv (gz_error gops g err msg) (fun g' => hb g') (fun _ _ => True).
Proof.
  intros Inv g err msg X. eapply mspec_conseq; [exact (td_gz_error vsnprintf X g err msg gwf gwf_go)| |].
  - intros s mo [_ [Ho Hw]]. exact (conj Ho Hw).
  - intros a s mo [[Ho Hw] _]. split; [exact I| exact (conj Ho Hw)].
Qed.

(** inflate at [tdoW], with a ghost-only fact kept. *)
Lemma td_gi_inflate_W : forall (Inv : GSt -> Prop) (i : GISR) (inb : list Z) (ao : Z) (Y : list bptr),
  ghost_only_b3 Inv ->
  tdoW (MHandle.iblk gr_iblocks i ++ Y) Inv (gr_i_inflate i inb ao)
       (fun r => MHandle.iblk gr_iblocks (fst (fst (fst (fst r)))) ++ Y) (fun _ s => Inv s).
Proof.
  intros Inv i inb ao Y HI X.
  assert (HI' : ghost_only_b3 (fun s => Inv s /\ gwf s)) by (intros s q [A B]; exact (conj (HI s q A) B)).
  eapply mspec_conseq; [exact (td_gi_inflate (Y ++ X) (fun s => Inv s /\ gwf s) i inb ao HI')| |].
  - intros s mo [Hi [Ho Hw]]. rewrite <- app_assoc in Ho. exact (conj Ho (conj Hi Hw)).
  - intros a s mo [Ho [Hi Hw]]. split; [exact Hi|]. split; [| exact Hw]. cbv beta. rewrite <- app_assoc. exact Ho.
Qed.

(** The read fd's offset is a function of the state. *)
Lemma rfile_off_uniq : forall (s : GSt) (a b : Z), rfile s fd p F a -> rfile s fd p F b -> a = b.
Proof.
  intros s a b (G1 & _ & Ha & HF & _) (G2 & _ & Hb & _). rewrite G1 in G2.
  assert (E : Z_to_bv 64 a = Z_to_bv 64 b) by congruence.
  rewrite <- (unsigned_lit a ltac:(lia)), <- (unsigned_lit b ltac:(lia)), E. reflexivity.
Qed.

(** The loop's measure: the file's bytes left, [avail_in], [avail_out]. *)
Definition dmeas (g : G) (off : Z) : Z := (zlen F - off) + s_ain (g_strm g) + s_aout (g_strm g).

(** What the loop's answer Z_OK says when room is left: it stopped at "unexpected end of file", the eof flag set and
    nothing in [in].  zlib 1.4 (s2, 2026-11-12): the loop returns C's [ret] (1.3.1's model: 0 / -1 and a flag); the
    other ways to Z_OK are a full buffer (no room left) and the trailing-garbage arm, which [R2] rules out. *)
Definition dloop_res (r : G * list Z * Z) : Prop :=
  snd r = Z_OK -> s_aout (g_strm (fst (fst r))) <> 0 ->
  g_eof (fst (fst r)) <> 0 /\ s_ain (g_strm (fst (fst r))) = 0.

Theorem td_gz_decomp_loop : forall (n : nat) (g : G) (user : bool) (acc : list Z) (sb s1 : GSt) (off : Z)
    (R0 : list Z) (had hd rprev : Z),
  rst fd p F sb off s1 -> dinv fd F x user R0 had g off acc -> dmeas g off < Z.of_nat n ->
  tdoW (hb g) (fun s => s = s1) (gz_decomp_loop gops gfuel n g user acc hd rprev)
       (fun r => hb (fst (fst r))) (fun r _ => dloop_res r).
Proof.
  induction n as [|n IH]; intros g user acc sb s1 off R0 had hd rprev Hs1 Hd Hm.
  { exfalso. pose proof (rst_off fd p F sb off s1 Hs1) as Ho.
    destruct Hd as ((_ & _ & Hb & _) & _ & _ & Hao & _). destruct Hb as (_ & _ & _ & _ & _ & _ & Hai & _).
    unfold dmeas in Hm. cbn [Z.of_nat] in Hm. lia. }
  cbn [gz_decomp_loop]. cbn [gbind gret gunr gzopsMg].
  pose proof Hd as (Hco & Hs & (t & Ex) & Hao & Hac).
  pose proof Hco as (Hc & He & Hb & Hh). pose proof Hc as (Hmd & Hfd & Hsk & Hw & Hag).
  pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsb & Hai & Hxn & Hxh).
  pose proof (rst_off fd p F sb off s1 Hs1) as Hoff.
  eapply tdoW_bind with (O1 := fun r => hb (fst r))
    (Q := fun r s => (snd r = -1 /\ g_err (fst r) = Z_MEM_ERROR)
                     \/ (snd r = 0 /\ (s_ain (g_strm (fst r)) = 0 -> g_eof (fst r) <> 0)
                                    /\ exists off1, dinv fd F x user R0 had (fst r) off1 acc
                                       /\ rst fd p F sb off1 s /\ dmeas (fst r) off1 <= dmeas g off)).
  { destruct (s_ain (g_strm g) =? 0) eqn:Ea; cbv iota.
    2:{ apply tdoW_ret'; [reflexivity|]. intros s ->. right. split; [reflexivity|].
        split; [intros E; apply Z.eqb_neq in Ea; exfalso; exact (Ea E)|]. exists off.
        split; [exact Hd|]. split; [exact Hs1| apply Z.le_refl]. }
    apply Z.eqb_eq in Ea.
    pose proof Hs1 as (Hrf1 & _).
    assert (HA : 0 <= s_ain (g_strm g) < g_size g) by (rewrite Ea, Hsz; unfold GZBUFSIZE; lia).
    assert (HSZ : g_size g <= 2 ^ 30) by (rewrite Hsz; unfold GZBUFSIZE; lia).
    pose proof (td_gz_avail_e vsnprintf gfuel g (hb g) s1 fd p F off Hrf1 Hfd FDR HA HSZ GF31) as TA.
    destruct (Z.eq_dec (g_err g) Z_MEM_ERROR) as [Hmem|Hnm].
    { assert (S1 : SALL (fun s => s = s1) (gz_avail gops gfuel g) (fun r s => r = (g, -1) /\ s = s1))
        by (apply gz_avail_mem; exact Hmem).
      apply tdoW_O_eq. eapply tdoW_conseq; [intros s Hq; exact Hq| exact (tdoW_sall _ _ _ _ _ _ TA S1)|].
      intros a s ((Hk & _) & E & _). split; [exact Hk|]. left. rewrite E. cbn [fst snd].
      split; [reflexivity| exact Hmem]. }
    assert (Hlive : g_err g = Z_OK \/ g_err g = Z_BUF_ERROR)
      by (destruct He as [E|[E|E]]; [left; exact E| right; exact E| contradiction]).
    assert (S1 : SALL (fun s => s = s1) (gz_avail gops gfuel g)
                   (fun r s => snd r = 0 /\ exists k, avail_post F g off k (fst r) /\ rst fd p F sb (off + k) s)).
    { apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
      apply gz_avail_0; [exact Hfd| exact Hlive| exact Ea| rewrite Hsz; unfold GZBUFSIZE; lia|
        rewrite Hli, Hsz; reflexivity| rewrite Hli; lia| exact Hsrc| exact Hag]. }
    (* zlib 1.4 (s2): [MgRDecomp.decomp_fill]'s failure half is "the handle as it was, err = Z_MEM_ERROR" *)
    assert (S2 : SALL (fun s => s = s1) (gz_avail gops gfuel g)
                   (fun r s => (r = (g, -1) /\ g_err g = Z_MEM_ERROR /\ rst fd p F sb off s)
                               \/ (snd r = 0 /\ exists off1, dinv fd F x user R0 had (fst r) off1 acc
                                                  /\ rst fd p F sb off1 s))).
    { apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
      pose proof (decomp_fill vsnprintf gfuel fd p F x g user acc sb off R0 had Hd) as Hdf.
      rewrite Ea in Hdf. exact Hdf. }
    apply tdoW_O_eq. eapply tdoW_conseq; [intros s Hq; exact Hq| exact (tdoW_sall _ _ _ _ _ _ (tdoW_sall _ _ _ _ _ _ TA S1) S2)|].
    intros a s (((Hk & Heo) & Er & k & AP & Hrk) & H2). split; [exact Hk|].
    destruct H2 as [(_ & Hm' & _) | (E & off1 & Hd1 & Hr1)]; [exfalso; exact (Hnm Hm')|].
    right. split; [exact E|]. split; [exact (Heo E)|]. exists off1. split; [exact Hd1|]. split; [exact Hr1|].
    assert (Eo : off1 = off + k) by exact (rfile_off_uniq s off1 (off + k) (proj1 Hr1) (proj1 Hrk)).
    pose proof AP as (_ & _ & Hsa & _ & _ & _ & _ & Hka & _).
    destruct (gkA_inv g (fst a) Hka) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Eao & _).
    unfold dmeas. rewrite Hsa, Eao, Ea, Eo. lia. }
  intros [g1 r1]. cbv beta iota. cbn [fst snd].
  apply tdoW_pointwise. intros s2 [(-> & Hmem1) | (-> & Hfe & off1 & Hd1 & Hs2 & HM1)].
  { (* gz_avail failed: the loop's answer is [state->err], Z_MEM_ERROR *)
    replace (-1 =? -1) with true by reflexivity. cbv iota. apply tdoW_ret'; [reflexivity|].
    intros s _. unfold dloop_res. cbn [fst snd]. intros E. rewrite Hmem1 in E. vm_compute in E. discriminate E. }
  replace (0 =? -1) with false by reflexivity. cbv iota.
  pose proof (rst_off fd p F sb off1 s2 Hs2) as Hoff1.
  pose proof Hd1 as (Hco1 & Hs1' & (t1 & Ex1) & Hao1 & Hac1).
  pose proof Hco1 as (Hc1 & He1 & Hb1 & Hh1).
  pose proof Hc1 as (_ & _ & _ & _ & Hag1).
  pose proof Hb1 as (Hsz1 & Hli1 & Hlo1 & Hsrc1 & Hso1 & Hsb1 & Hai1 & Hxn1 & Hxh1).
  destruct (s_ain (g_strm g1) =? 0) eqn:Ea1; cbv iota.
  { (* unexpected end of file (no stall: again is 0): gz_error keeps all but err and msg (       's
       [gz_error_buf]); the answer is the previous one *)
    rewrite Hag1. cbn [Z.eqb]. cbv iota.
    eapply tdoW_bind.
    { eapply tdoW_sall; [apply td_gz_error_W|]. apply (SALL_at_eq (gq s2)); [apply gz_error_buf| apply gq_refl]. }
    intros g'. apply tdoW_pointwise. intros s4 (_ & _ & Ek & _).
    apply tdoW_ret'; [reflexivity|]. intros s _. unfold dloop_res. cbn [fst snd]. intros _ _.
    destruct (gkE_inv _ _ Ek) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Est & Eeof & _).
    apply Z.eqb_eq in Ea1. rewrite Est, Eeof. split; [exact (Hfe Ea1)| exact Ea1]. }
  (* the inflate call *)
  apply Z.eqb_neq in Ea1.
  destruct Hs1' as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed & Hout).
  rewrite Hz. cbv iota.
  assert (Ehb1 : Permutation (MHandle.iblk gr_iblocks i ++ hbr g1) (hb g1)).
  { rewrite hb_split, Hz. cbn [MHandle.zblk]. apply Permutation_app_comm. }
  set (OI := fun r : GISR * Z * list Z * Z * option (list Z) =>
               MHandle.iblk gr_iblocks (fst (fst (fst (fst r)))) ++ hbr g1).
  eapply tdoW_bind with (O1 := OI).
  { apply (tdoW_perm_O (MHandle.iblk gr_iblocks i ++ hbr g1)); [exact Ehb1|].
    eapply tdoW_sall.
    { eapply (tdoW_conseq _ (rst fd p F sb off1) _ _ _ (fun _ s => rst fd p F sb off1 s));
        [intros s ->; exact Hs2| | intros a0 s H; exact H].
      apply (td_gi_inflate_W (rst fd p F sb off1) i (in_avail g1) (s_aout (g_strm g1)) (hbr g1)).
      intros s q' H. exact H. }
    apply (SALL_at_eq (gq s2)); [apply gi_inflate_step| apply gq_refl]. }
  intros [[[[is' used] outb] rc] zmsg]. apply tdoW_pointwise. intros s3 (Hs3 & _ & a & Est). symmetry in Est.
  assert (Hzo : 0 <= zlen outb) by (unfold zlen; lia).
  assert (Hlen1 : zlen (in_avail g1) = s_ain (g_strm g1)).
  { apply in_avail_len; [exact Hsrc1| lia| lia| rewrite Hli1; lia]. }
  set (o := mkIOp added (s_aout (g_strm g1)) a).
  assert (Hrun' : i_run (i0_of q j) [] (ops ++ [o])
                  = (is', skipn (Z.to_nat used) (in_avail g1), codes ++ [rc], outs ++ outb)).
  { rewrite i_run_snoc, Hrun. unfold o. cbn [iop_extra iop_ao iop_alloc]. rewrite <- Hia, Est. reflexivity. }
  assert (Hfed' : exists rest, F = i_fed (ops ++ [o]) ++ rest).
  { exists (skipn (Z.to_nat off1) F). rewrite i_fed_snoc. unfold o. cbn [iop_extra]. rewrite <- Hfed.
    symmetry. apply firstn_skipn. }
  (*         2026-11-03 (TL 23:41Z item 2): the stored room bound is now <= 2^31; r2_fit takes it as well *)
  assert (Hops' : Forall (fun o => 0 < iop_ao o <= 2 ^ 31) (ops ++ [o])).
  { apply Forall_app. split; [exact Hops|]. constructor; [unfold o; cbn [iop_ao]; lia| constructor]. }
  assert (Hops32 : Forall (fun o => 0 < iop_ao o < 2 ^ 32) (ops ++ [o]))
    by (eapply Forall_impl; [| exact Hops']; intros o0 Ho0; cbv beta in *; lia).
  assert (Hops31 : Forall (fun o => iop_ao o <= 2 ^ 31) (ops ++ [o]))
    by (eapply Forall_impl; [| exact Hops']; intros o0 Ho0; cbv beta in *; lia).
  assert (Hok' : Forall okc (removelast (codes ++ [rc]))) by (rewrite removelast_last; exact Hok).
  assert (Est' : i_step i (u ++ iop_extra o) (iop_ao o) (iop_alloc o) = (is', used, outb, rc, zmsg)).
  { unfold o. cbn [iop_extra iop_ao iop_alloc]. rewrite <- Hia. exact Est. }
  destruct (IS HFn q j ops i u codes outs o is' used outb rc zmsg Hrun Hfed' Hops32 Hok Est') as (Hus & Hob).
  destruct (PG HFn q j ops i u codes outs o is' used outb rc zmsg Hrun Hfed' Hops32 Hok Est') as (Hpok & Hpbuf).
  change (iop_extra o) with added in Hus, Hpbuf. rewrite <- Hia in Hus, Hpbuf.
  change (iop_ao o) with (s_aout (g_strm g1)) in Hob.
  destruct (R2 HFn q j (ops ++ [o]) is' _ _ _ Hrun' Hfed' Hops32 Hops31 Hok') as (Hrc & (t' & Ex') & Hend).
  rewrite last_last in Hrc, Hend.
  cbv zeta.
  match goal with |- context [if user then ?A else ?B] => remember (if user then A else B) as pr eqn:Epr end.
  destruct pr as [g3' acc']. cbv iota.
  destruct (call_facts fd user g1 acc is' used outb had g3' acc' ltac:(lia) ltac:(split; [unfold zlen; lia| exact Hob])
              Hco1 Hac1 Epr) as (Ef' & Elo' & Ez3' & Eia3' & Eso3' & Ea3' & Esrc3' & Edp' & Hac3' & Eao3').
  (* zlib 1.4 (s2): any output clears [junk]; nothing below reads [junk], so the handle after that store has the
     facts of the handle before it (MgRDecomp.gz_decomp_loop_ok's step) *)
  remember (if s_aout (g_strm g3') <? hd then set_junk 0 g3' else g3') as g3 eqn:E3.
  assert (H3 : g3 = g3' \/ g3 = set_junk 0 g3')
    by (subst g3; destruct (s_aout (g_strm g3') <? hd); [right| left]; reflexivity).
  clear E3.
  assert (T3 : gkF g3 = gkF g1 /\ zlen (b_data (g_out g3)) = zlen (b_data (g_out g1)) /\ s_z (g_strm g3) = ZInf is'
               /\ in_avail g3 = skipn (Z.to_nat used) (in_avail g1) /\ src_off g3 = src_off g1 + used
               /\ s_ain (g_strm g3) = s_ain (g_strm g1) - used /\ s_src (g_strm g3) = SrcIn (src_off g3)
               /\ dprod user g3 acc' = dprod user g1 acc ++ outb /\ dacct user had g3 acc'
               /\ s_aout (g_strm g3) = s_aout (g_strm g1) - zlen outb).
  { destruct H3 as [-> | ->];
      exact (conj Ef' (conj Elo' (conj Ez3' (conj Eia3' (conj Eso3' (conj Ea3' (conj Esrc3' (conj Edp'
               (conj Hac3' Eao3'))))))))). }
  destruct T3 as (Ef & Elo & Ez3 & Eia3 & Eso3 & Ea3 & Esrc3 & Edp & Hac3 & Eao3).
  clear Ef' Elo' Ez3' Eia3' Eso3' Ea3' Esrc3' Edp' Hac3' Eao3' H3.
  destruct (gkF_inv _ _ Ef) as (Ex3 & Em3 & Efd3 & Esz3 & Ew3 & Ein3 & Eh3 & Esk3 & Ee3 & Eag3).
  assert (Ehb3 : Permutation (hb g3) (OI (is', used, outb, rc, zmsg))).
  { unfold OI. cbn [fst]. rewrite hb_split, Ez3, (hbr_gkF g1 g3 Ef). cbn [MHandle.zblk].
    apply Permutation_app_comm. }
  assert (Hc3 : rcommon fd g3) by (unfold rcommon; rewrite Em3, Efd3, Esk3, Ew3, Eag3; exact Hc1).
  replace ((rc =? Z_STREAM_ERROR) || (rc =? Z_NEED_DICT)) with false
    by (destruct Hrc as [-> | [-> | [-> | ->]]]; reflexivity).
  cbv iota.
  destruct (rc =? Z_MEM_ERROR) eqn:Emem; cbv iota.
  { (* Z_MEM_ERROR: the window's malloc failed *)
    apply (tdoW_perm_O (hb g3)); [exact Ehb3|].
    eapply tdoW_bind; [apply td_gz_error_W|]. intros g'. apply tdoW_ret'; [reflexivity|].
    intros s _. unfold dloop_res. cbn [fst snd]. intros E.
    apply Z.eqb_eq in Emem. rewrite Emem in E. vm_compute in E. discriminate E. }
  replace (rc =? Z_DATA_ERROR) with false by (destruct Hrc as [-> | [-> | [-> | ->]]]; reflexivity).
  cbv iota.
  assert (Hrc2 : rc = Z_OK \/ rc = Z_BUF_ERROR \/ rc = Z_STREAM_END).
  { destruct Hrc as [E|[E|[E|E]]]; [left; exact E| right; left; exact E| right; right; exact E|].
    subst rc. discriminate Emem. }
  apply (tdoW_perm_O (hb g3)); [exact Ehb3|].
  destruct (negb (s_aout (g_strm g3) =? 0) && negb (rc =? Z_STREAM_END)) eqn:Ec; cbv iota.
  2:{ (* the loop returns inflate's answer: Z_OK only with no room left *)
      apply tdoW_ret'; [reflexivity|]. intros s _. unfold dloop_res. cbn [fst snd]. intros Eok Ha. exfalso.
      rewrite Eok in Ec. apply Z.eqb_neq in Ha. rewrite Ha in Ec. vm_compute in Ec. discriminate Ec. }
  (* another round *)
  apply andb_true_iff in Ec as [Ec1 Ec2]. apply negb_true_iff in Ec1, Ec2. apply Z.eqb_neq in Ec1, Ec2.
  assert (Hrcok : okc rc) by (destruct Hrc2 as [E|[E|E]]; [left; exact E| right; exact E| contradiction]).
  assert (Hprog : 0 < used \/ 0 < zlen outb).
  { destruct Hrc2 as [E|[E|E]].
    - exact (Hpok E).
    - exfalso. apply Ea1. rewrite <- Hlen1, (Hpbuf E). reflexivity.
    - contradiction. }
  assert (Hcore3 : dcore fd g3).
  { split; [exact Hc3|]. split; [rewrite Ee3; exact He1|]. split; [| rewrite Eh3; exact Hh1].
    unfold rbufs. rewrite Esz3, Ein3, Elo, Ex3.
    split; [exact Hsz1|]. split; [exact Hli1|]. split; [exact Hlo1|]. split; [exact Esrc3|].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact Hxn1| exact Hxh1]. }
  assert (Hpx3 : exists t, x = R0 ++ dprod user g3 acc' ++ t).
  { exists t'. rewrite Ex', Edp, <- Hout, <- !app_assoc. reflexivity. }
  assert (Hs3' : dsess F g3 off1 R0 (dprod user g3 acc')).
  { split; [exact HFn|].
    exists q, j, (ops ++ [o]), is', (skipn (Z.to_nat used) (in_avail g1)), (codes ++ [rc]), (outs ++ outb), [].
    split; [exact Ez3|]. split; [exact Hrun'|].
    split; [apply Forall_app; split; [exact Hok| constructor; [exact Hrcok| constructor]]|].
    split; [exact Hops'|]. split; [rewrite app_nil_r; exact Eia3|]. split.
    - rewrite app_nil_r, i_fed_snoc. unfold o. cbn [iop_extra]. exact Hfed.
    - rewrite Edp, <- Hout, app_assoc. reflexivity. }
  apply (IH g3 user acc' sb s3 off1 R0 had hd rc Hs3).
  - split; [exact Hcore3|]. split; [exact Hs3'|]. split; [exact Hpx3|]. split; [lia| exact Hac3].
  - unfold dmeas in Hm, HM1 |- *. rewrite Nat2Z.inj_succ in Hm. rewrite Ea3, Eao3.
    clear - Hm HM1 Hprog Hzo Hus. lia.
Qed.

(** What gz_decomp's answer 0 says: the buffers are there, and a handle that produced nothing and is still in the
    stream stopped at "unexpected end of file" (eof flag set, nothing in [in]). *)
Definition dec_res (r : G * list Z * Z) : Prop :=
  snd r = 0 -> g_size (fst (fst r)) = GZBUFSIZE
  /\ (x_have (g_x (fst (fst r))) = 0 -> g_how (fst (fst r)) <> LOOK ->
      g_eof (fst (fst r)) <> 0 /\ s_ain (g_strm (fst (fst r))) = 0).

(** gz_decomp at [gfuel], in the session phase with nothing produced yet.  zlib 1.4 (s2, 2026-11-12): the answer is 0
    at the loop's Z_STREAM_END (the handle back at LOOK) and at Z_OK, -1 otherwise. *)
Theorem td_gz_decomp : forall (g : G) (user : bool) (sb s1 : GSt) (off : Z) (R0 : list Z),
  rst fd p F sb off s1 -> dinv fd F x user R0 (s_aout (g_strm g)) g off [] ->
  tdoW (hb g) (fun s => s = s1) (gz_decomp gops gfuel g user) (fun r => hb (fst (fst r))) (fun r _ => dec_res r).
Proof.
  intros g user sb s1 off R0 Hs1 Hd.
  pose proof (rst_off fd p F sb off s1 Hs1) as Hoff.
  pose proof Hd as ((_ & _ & Hb & _) & _ & _ & Hao & _).
  pose proof Hb as (_ & _ & _ & _ & Hso & Hsb & Hai & _).
  unfold gz_decomp. cbv zeta. cbn [gbind gret gzopsMg].
  eapply tdoW_bind.
  { eapply tdoW_sall.
    { apply (td_gz_decomp_loop gfuel g user [] sb s1 off R0 (s_aout (g_strm g)) (s_aout (g_strm g)) Z_OK Hs1 Hd).
      unfold dmeas. unfold GZBUFSIZE in Hsb. lia. }
    apply (SALL_at_eq (rst fd p F sb off)); [| exact Hs1].
    exact (gz_decomp_loop_ok vsnprintf gfuel fd p F x R2 IS gfuel g user [] sb off R0 (s_aout (g_strm g))
             (s_aout (g_strm g)) Z_OK Hd (or_introl eq_refl)). }
  intros [[g1 acc] rc]. cbv beta iota.
  apply tdoW_pointwise. intros s2 (HB & Hdp). unfold dloop_res in HB. unfold dpost in Hdp.
  cbn [fst snd] in HB, Hdp.
  destruct Hdp as (off' & _ & [(Ho & _) | (Er & _)]).
  2:{ (* inflate's allocation failed: -1 *)
      subst rc. replace (Z_MEM_ERROR =? Z_STREAM_END) with false by reflexivity. cbv iota.
      apply tdoW_ret'; [cbn [fst]; destruct user; rewrite !hblk_eq; reflexivity|].
      intros s _. unfold dec_res. cbn [fst snd]. intros E. vm_compute in E. discriminate E. }
  destruct Ho as ((_ & _ & Hb1 & _) & _ & _ & Hac1 & _).
  destruct (rc =? Z_STREAM_END) eqn:Ese; cbv iota.
  - apply tdoW_ret'; [cbn [fst]; destruct user; rewrite !hblk_eq; reflexivity|].
    intros s _. unfold dec_res. cbn [fst snd]. intros _. split.
    + destruct user; exact (proj1 Hb1).
    + intros _ Hh. exfalso. apply Hh. destruct user; reflexivity.
  - apply tdoW_ret'; [cbn [fst]; destruct user; rewrite !hblk_eq; reflexivity|].
    intros s _. unfold dec_res. cbn [fst snd].
    destruct (rc =? Z_OK) eqn:Eok; cbv iota; [| intros E; discriminate E].
    apply Z.eqb_eq in Eok. intros _. split.
    + destruct user; exact (proj1 Hb1).
    + intros Hx0 _. destruct user; cbn [g_x set_have set_xnext set_x x_have] in Hx0.
      * assert (Hne : s_aout (g_strm g1) <> 0) by lia. exact (HB Eok Hne).
      * assert (Hne : s_aout (g_strm g1) <> 0) by lia. exact (HB Eok Hne).
Qed.

(** gz_decomp to [out] (gz_fetch's GZIP arm), at        's [MgRRead.gz_decomp_out] premises. *)
Theorem td_gz_decomp_out : forall (g : G) (sb s1 : GSt) (off : Z) (R : list Z),
  rst fd p F sb off s1 -> rcommon fd g -> errok (g_err g) -> rgzip F x g off R -> x_have (g_x g) = 0 ->
  tdoW (hb g) (fun s => s = s1) (gz_decomp gops gfuel (set_nout 0 (set_aout (g_size g * 2) g)) false)
       (fun r => hb (fst (fst r))) (fun r _ => dec_res r).
Proof.
  intros g sb s1 off R Hs1 Hc He (Hb & Hh & Hs & t & Ex) Hx0.
  pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsb & Hai & Hxn & Hxh).
  set (ga := set_nout 0 (set_aout (g_size g * 2) g)).
  assert (Hrp0 : rpend g = []) by (unfold rpend; rewrite Hx0; reflexivity).
  assert (Hd : dinv fd F x false R (s_aout (g_strm ga)) ga off []).
  { split; [split; [exact Hc| split; [exact He| split; [exact Hb| exact Hh]]]|].
    split.
    - destruct Hs as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed & Hout).
      split; [exact HFn|]. exists q, j, ops, i, u, codes, outs, added.
      split; [exact Hz|]. split; [exact Hrun|]. split; [exact Hok|]. split; [exact Hops|]. split; [exact Hia|].
      split; [exact Hfed|]. rewrite <- Hout, Hrp0. reflexivity.
    - split; [exists t; rewrite Ex, Hrp0; reflexivity|].
      cbn [ga g_strm set_nout set_aout GzDefs.set_strm s_aout s_nout dacct]. rewrite Hsz. unfold GZBUFSIZE.
      split; [lia| split; [reflexivity| lia]]. }
  assert (Ehb : hb ga = hb g) by (unfold ga; rewrite !hblk_eq; reflexivity).
  rewrite <- Ehb. exact (td_gz_decomp ga false sb s1 off R Hs1 Hd).
Qed.

(** gz_decomp to the caller's buffer (gz_read's large-len GZIP arm), at        's [MgRRead.gz_decomp_user]
    premises. *)
Theorem td_gz_decomp_user : forall (g : G) (sb s1 : GSt) (off : Z) (R : list Z) (k : Z),
  rst fd p F sb off s1 -> rcommon fd g -> errok (g_err g) -> rgzip F x g off R -> x_have (g_x g) = 0 ->
  0 < k <= 2 ^ 31 ->
  tdoW (hb g) (fun s => s = s1) (gz_decomp gops gfuel (set_aout k g) true)
       (fun r => hb (fst (fst r))) (fun r _ => dec_res r).
Proof.
  intros g sb s1 off R k Hs1 Hc He (Hb & Hh & Hs & t & Ex) Hx0 Hk.
  assert (Hrp0 : rpend g = []) by (unfold rpend; rewrite Hx0; reflexivity).
  assert (Hd : dinv fd F x true R (s_aout (g_strm (set_aout k g))) (set_aout k g) off []).
  { split; [split; [exact Hc| split; [exact He| split; [exact Hb| exact Hh]]]|].
    split.
    - destruct Hs as (HFn & q & j & ops & i & u & codes & outs & added & Hz & Hrun & Hok & Hops & Hia & Hfed & Hout).
      split; [exact HFn|]. exists q, j, ops, i, u, codes, outs, added.
      split; [exact Hz|]. split; [exact Hrun|]. split; [exact Hok|]. split; [exact Hops|]. split; [exact Hia|].
      split; [exact Hfed|]. rewrite <- Hout, Hrp0. reflexivity.
    - split; [exists t; rewrite Ex, Hrp0; reflexivity|].
      cbn [g_strm set_aout GzDefs.set_strm s_aout dacct]. split; [exact Hk| change (zlen (@nil Z)) with 0; lia]. }
  assert (Ehb : hb (set_aout k g) = hb g) by (rewrite !hblk_eq; reflexivity).
  rewrite <- Ehb. exact (td_gz_decomp (set_aout k g) true sb s1 off R Hs1 Hd).
Qed.

End ReadD.
