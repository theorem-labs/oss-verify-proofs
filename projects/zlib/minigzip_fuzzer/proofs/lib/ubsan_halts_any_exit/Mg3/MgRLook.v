(** * Mg3.MgRLook — gz_look on minigzip's read handle (       , minigzip S3, 2026-11-03)

    [gz_look_fresh]: on gzopen's handle (Mg3.MgRInv's fresh phase), gz_look either fails with -1 and err =
    Z_MEM_ERROR (a malloc failed: a buffer or inflateInit2's state; or err already Z_MEM_ERROR), or returns 0 with the
    buffers allocated and [F]'s first [min 8192 |F|] bytes in [in]: at an empty file the handle has ended; otherwise
    [F] starts with the gzip magic ([fmagic]), so the handle is in the session phase with no call made yet, from
    [i0_of q j] (inflateInit2(31) on the block [q] whose bytes were [j], then inflateReset).
    [gz_look_ended]: on an ended handle it reads nothing (the whole file was read) and stays ended, or returns -1 at
    err = Z_MEM_ERROR. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzRead.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWFirst MgWClose MgGzLemmas
  MgIStep MgISess MgRFile MgRLoad MgRInv.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma nth_firstn' : forall (l : list Z) n m d, (n < m)%nat -> nth n (firstn m l) d = nth n l d.
Proof.
  induction l as [|a l IH]; intros n m d H.
  - destruct m; reflexivity.
  - destruct m as [|m]; [lia|]. destruct n as [|n]; [reflexivity|]. cbn [firstn nth]. apply IH. lia.
Qed.

Lemma lget_lsub0 : forall (l : list Z) k i, 0 <= i < k -> lget (lsub l 0 k) i = lget l i.
Proof.
  intros l k i H. unfold lget, lsub. replace (skipn (Z.to_nat 0) l) with l by reflexivity.
  apply nth_firstn'. lia.
Qed.

(** inflateInit2 at the instance: the block [q] and its bytes [j], or a failure. *)
Lemma gi_init2_gq : forall {CE__ : Ceiling} (s0 : GSt), SALL (gq s0) gr_i_init2
  (fun r s => gq s0 s /\ forall is, r = inl is -> exists q j, is = (let '(s, z) := init31 j in mkIState s z q None)).
Proof.
  intros CE__ s0. unfold gr_i_init2, gi_init2_of.
  eapply SALL_bind with (Q := fun _ s => gq s0 s).
  - eapply SALL_bind; [apply g_malloc_gq|]. intros [q|]; apply ret_gq.
  - intros [q|rc].
    + eapply SALL_bind; [apply g_fresh_gq'|]. intros j. destruct (init31 j) as [st z] eqn:E.
      apply SALL_ret. intros s Hs. split; [exact Hs|]. intros is Eis. injection Eis as <-.
      exists q, j. rewrite E. reflexivity.
    + apply SALL_ret. intros s Hs. split; [exact Hs|]. intros is Eis. discriminate Eis.
Qed.

Section RLook.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).
Variable fd : Z.
(* #2049 (       m13): the read file is named by its inode (MgRFile m11) *)
Variable p : Fs.ino.
Variable F x : list Z.
Hypothesis FM : fmagic F.

(** What gz_look leaves: -1 at err = Z_MEM_ERROR, or 0 in a phase of the invariant. *)
(* zlib 1.4 (s2, 2026-11-12): the 0 half says a LIVE phase ([MgRInv.rph3]: gz_fetch's loop goes on from it); the -1
   half also says that nothing is pending in [out] (gz_look is called with x.have = 0 and its failures keep
   [x]), which is what lets gz_read stop there (1.4 delivers what is pending after an error). *)
Definition look_post (R : list Z) (s0 : GSt) (r : G * Z) (s : GSt) : Prop :=
  exists off', rst fd p F s0 off' s
  /\ ((snd r = -1 /\ rcommon fd (fst r) /\ g_err (fst r) = Z_MEM_ERROR /\ rzok (fst r)
       /\ x_have (g_x (fst r)) = 0 /\ 0 <= x_next (g_x (fst r)))
      \/ (snd r = 0 /\ rph3 fd F x (fst r) off' R)).

(** gz_error(Z_MEM_ERROR, msg) also keeps [x] (zlib 1.4: a fatal error no longer clears x.have). *)
Lemma gz_error_mem_x : forall (s0 : GSt) (g : G) (m : list Z),
  SALL (gq s0) (gz_error gops g Z_MEM_ERROR (Some m))
    (fun g' s => gq s0 s /\ gkeepf g g' /\ g_err g' = Z_MEM_ERROR /\ g_again g' = g_again g /\ g_x g' = g_x g).
Proof.
  intros s0 g m. unfold gz_error. cbn [gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun g1 s => gq s0 s /\ gkeepf g g1 /\ g_again g1 = g_again g /\ g_x g1 = g_x g).
  - destruct (g_msg g) as [[q bs]|].
    + eapply SALL_bind with (Q := fun _ s => gq s0 s).
      * destruct (negb (g_err g =? Z_MEM_ERROR)); [apply g_free_gq| apply ret_gq].
      * intros []. apply SALL_ret. intros s Hs. split; [exact Hs| repeat split].
    + apply SALL_ret. intros s Hs. split; [exact Hs| repeat split].
  - intros g1. cbv zeta. replace (Z_MEM_ERROR =? Z_MEM_ERROR) with true by reflexivity. cbv iota.
    apply SALL_ret. intros s (Hs & K & Ea & Ex). split; [exact Hs|].
    split; [| split; [reflexivity| split; [exact Ea| exact Ex]]].
    destruct K as (K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10). repeat split; assumption.
Qed.

Lemma rpend_have0 : forall (g : G), x_have (g_x g) = 0 -> rpend g = [].
Proof. intros g E. unfold rpend. rewrite E. reflexivity. Qed.

Lemma rpend_eq : forall (g g' : G), g_out g' = g_out g -> g_x g' = g_x g -> rpend g' = rpend g.
Proof. intros g g' E1 E2. unfold rpend. rewrite E1, E2. reflexivity. Qed.

Lemma errok_live : forall e, errok e -> e <> Z_MEM_ERROR -> e = Z_OK \/ e = Z_BUF_ERROR.
Proof. intros e [H|[H|H]] Hn; [left; exact H| right; exact H| contradiction]. Qed.

(** On an ended handle.  zlib 1.4 (s2, 2026-11-12): gz_look first tests [direct == -1 || junk == 0].  With junk 0 (a
    member completed) it waits for input (gz_avail) and stops when there is none; with the fresh pair (junk -1,
    direct 1: an empty file's handle) it loads the header bytes and stops at an empty input.  Either way the handle
    stays ended. *)
Theorem gz_look_ended : forall (g : G) (s0 : GSt) (off : Z) (R : list Z),
  rcommon fd g -> errok (g_err g) -> rended F x g off R -> x_have (g_x g) = 0 ->
  SALL (rst fd p F s0 off) (gz_look gops gfuel g) (look_post R s0).
Proof.
  (* the premise [x.have = 0] (gz_fetch calls gz_look so) is new at 1.4: [look_post]'s -1 half says it *)
  intros g s0 off R Hc He Hend Hx0. pose proof Hend as (Hb & Hh & Ha & Ho & (t & Ex) & Hz & Hj).
  pose proof Hb as (Hsz & Hli & Hlo & Hsrc & Hso & Hsa & Hai & Hxn & Hxh).
  pose proof Hc as (Hm & Hfd & Hsk & Hw & Hag).
  (* gz_avail on this handle: -1 at err = Z_MEM_ERROR, else 0 with nothing read and the handle still ended *)
  assert (AV : SALL (rst fd p F s0 off) (gz_avail gops gfuel g)
                 (fun r s => rst fd p F s0 off s
                    /\ ((r = (g, -1) /\ g_err g = Z_MEM_ERROR)
                        \/ (snd r = 0 /\ s_ain (g_strm (fst r)) = 0 /\ rph3 fd F x (fst r) off R)))).
  { destruct (Z.eq_dec (g_err g) Z_MEM_ERROR) as [Hmem|Hnm].
    - eapply SALL_mono; [apply gz_avail_mem; exact Hmem|]. intros r s (-> & Hs). split; [exact Hs|]. left.
      split; [reflexivity| exact Hmem].
    - pose proof (errok_live _ He Hnm) as Hlive.
      eapply SALL_mono.
      { apply gz_avail_0; [exact Hfd| exact Hlive| exact Ha| rewrite Hsz; reflexivity|
          rewrite Hli, Hsz; reflexivity| rewrite Hli; lia| exact Hsrc| exact Hag]. }
      intros [ga ra] s (Er & k & AP & Hr). cbn [fst snd] in *.
      pose proof (rst_off fd p F s0 (off + k) s Hr) as Hk2.
      assert (Ek : k = 0) by (destruct AP as ((Hk & _) & _); lia). subst k.
      rewrite Z.add_0_r in Hr. split; [exact Hr|]. right. split; [exact Er|].
      destruct AP as (Hk & Hia & Hsa' & Hsrc' & Hso' & Hsb' & Hli' & Hka & _).
      destruct (gkA_inv g ga Hka) as (Ex' & Em' & Efd' & Esz' & Ew' & Eo' & Eh' & Esk' & Ee' & _ & _ & Ez' & Edr' & _
                                      & Ej' & Eag').
      split; [exact Hsa'|].
      split; [unfold rcommon; rewrite Em', Efd', Esk', Ew', Eag'; exact Hc|].
      split; [rewrite Ee'; exact He|].
      right. left. unfold rended. split.
      { unfold rbufs. rewrite Esz', Eo', Ex'.
        split; [exact Hsz|]. split; [lia|]. split; [exact Hlo|]. split; [exact Hsrc'|]. split; [exact Hso'|].
        split; [lia|]. split; [lia|]. split; [exact Hxn| exact Hxh]. }
      split; [rewrite Eh'; exact Hh|]. split; [exact Hsa'|]. split; [exact Ho|].
      split; [exists t; rewrite (rpend_eq g ga Eo' Ex'); exact Ex|].
      split; [rewrite Ez'; exact Hz|].
      rewrite Ej', Edr'. exact Hj. }
  unfold gz_look. replace (g_size g =? 0) with false by (rewrite Hsz; reflexivity).
  cbn [gbind gret gunr gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun r s => r = (g, 0) /\ rst fd p F s0 off s).
  { apply SALL_ret. intros s Hs. split; [reflexivity| exact Hs]. }
  intros [g1 r1]. cbv beta iota. apply SALL_pure_l. intros E. injection E as -> ->. cbn [Z.eqb]. cbv iota.
  destruct Hj as [Hj0 | (Hjm & Hd1)].
  - (* a member completed: junk 0; wait for input, there is none *)
    rewrite Hj0. cbn [Z.eqb]. rewrite orb_true_r. cbv iota. rewrite Ha. cbn [Z.eqb andb]. cbv iota.
    eapply SALL_bind with (Q := fun r s => rst fd p F s0 off s
                                 /\ ((r = (g, -1, true) /\ g_err g = Z_MEM_ERROR)
                                     \/ (snd (fst r) = 0 /\ snd r = true /\ rph3 fd F x (fst (fst r)) off R))).
    + eapply SALL_bind; [exact AV|].
      intros [ga ra]. cbv beta iota. apply SALL_hypC. intros [(E & Hmem) | (Er & Ha' & Hph')].
      * injection E as -> ->. cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. split; [exact Hs|]. left.
        split; [reflexivity| exact Hmem].
      * cbn [fst snd] in Er, Ha', Hph'. subst ra. cbn [Z.eqb]. cbv iota. rewrite Ha'. cbn [Z.eqb]. cbv iota.
        apply SALL_ret. intros s Hs. split; [exact Hs|]. right. cbn [fst snd].
        split; [reflexivity|]. split; [reflexivity| exact Hph'].
    + intros [[g2 r2] st]. cbv beta iota. apply SALL_hypC. intros [(E & Hmem) | (Er & Est & Hph')].
      * injection E as -> -> ->. cbv iota. apply SALL_ret. intros s Hs. exists off. split; [exact Hs|]. left.
        cbn [fst snd].
        split; [reflexivity| split; [exact Hc| split; [exact Hmem| split; [right; exact Hz| split; [exact Hx0|
          exact Hxn]]]]].
      * cbn [fst snd] in Er, Est, Hph'. subst r2 st. cbv iota. apply SALL_ret. intros s Hs. exists off.
        split; [exact Hs|]. right. cbn [fst snd]. split; [reflexivity| exact Hph'].
  - (* an empty file's handle: junk -1, direct 1; the header load finds nothing *)
    rewrite Hjm, Hd1. cbn [Z.eqb orb]. cbv iota.
    eapply SALL_bind; [exact AV|].
    intros [g2 r2]. cbv beta iota. apply SALL_hypC. intros [(E & Hmem) | (Er & Ha' & Hph')].
    + injection E as -> ->. cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. exists off. split; [exact Hs|]. left.
      cbn [fst snd].
      split; [reflexivity| split; [exact Hc| split; [exact Hmem| split; [right; exact Hz| split; [exact Hx0|
        exact Hxn]]]]].
    + cbn [fst snd] in Er, Ha', Hph'. subst r2. cbn [Z.eqb]. cbv iota. rewrite Ha'. cbn [Z.eqb orb]. cbv iota.
      apply SALL_ret. intros s Hs. exists off. split; [exact Hs|]. right. cbn [fst snd].
      split; [reflexivity| exact Hph'].
Qed.

(** On gzopen's handle.  zlib 1.4 (s2, 2026-11-12): after the allocation, direct 1 and junk -1 send gz_look to the
    header load; an empty input stays at LOOK (ended), and a nonempty [F] has the four header bytes ([fmagic]), so
    the handle goes to GZIP with direct 0 and junk 0: the session phase with no call made yet. *)
Theorem gz_look_fresh : forall (g : G) (s0 : GSt) (off : Z) (R : list Z),
  rcommon fd g -> errok (g_err g) -> rfresh g off R ->
  SALL (rst fd p F s0 off) (gz_look gops gfuel g) (look_post R s0).
Proof.
  intros g s0 off R Hc He (Hsz & Hh & Ha & Hxh & Hxn & Hef & -> & -> & Hjn & Hdr).
  pose proof Hc as (Hm & Hfd & Hsk & Hw & Hag).
  unfold gz_look. replace (g_size g =? 0) with true by (rewrite Hsz; reflexivity).
  cbn [gbind gret gunr gr_opsMg gzopsMg]. cbv iota. rewrite Hw.
  set (P1 := fun (r : G * Z) =>
    (snd r = -1 /\ rcommon fd (fst r) /\ g_err (fst r) = Z_MEM_ERROR /\ g_size (fst r) = 0 /\ g_x (fst r) = g_x g)
    \/ (snd r = 0 /\ rcommon fd (fst r) /\ g_err (fst r) = g_err g /\ g_size (fst r) = GZBUFSIZE
        /\ zlen (b_data (g_in (fst r))) = GZBUFSIZE /\ zlen (b_data (g_out (fst r))) = 2 * GZBUFSIZE
        /\ s_src (g_strm (fst r)) = SrcIn 0 /\ s_ain (g_strm (fst r)) = 0 /\ g_x (fst r) = g_x g
        /\ g_how (fst r) = LOOK /\ g_eof (fst r) = 0 /\ g_junk (fst r) = -1 /\ g_direct (fst r) = 1
        /\ exists is, s_z (g_strm (fst r)) = ZInf is
                      /\ exists q j, is = (let '(st, z) := init31 j in mkIState st z q None))).
  eapply SALL_bind with (Q := fun r s => rst fd p F s0 0 s /\ P1 r).
  { apply (SALL_gq_stable _ _ (fun r _ => P1 r)); [intros s s' Hq Hs; exact (rst_gq fd p F s0 0 s s' Hq Hs)|].
    intros s1.
    eapply SALL_bind; [apply g_malloc_gq|]. intros pi.
    eapply SALL_bind; [apply g_malloc_gq|]. intros po.
    destruct pi as [i|]; [destruct po as [o|]|]; cbv iota.
    - (* both buffers *)
      eapply SALL_bind; [apply g_fresh_gq; unfold GZBUFSIZE; lia|]. intros inb.
      apply SALL_hypC. intros (Ei & _).
      eapply SALL_bind; [apply g_fresh_gq; unfold GZBUFSIZE; lia|]. intros outb.
      apply SALL_hypC. intros (Eo & _). cbv zeta.
      eapply SALL_bind; [apply gi_init2_gq|]. intros [is|rc]; cbv iota.
      + apply SALL_ret. intros s (Hs & Hi). cbv beta. split; [exact Hs|]. unfold P1. right. cbn [fst snd].
        split; [reflexivity|]. split; [exact Hc|]. split; [reflexivity|]. split; [reflexivity|].
        split; [exact Ei|]. split; [exact (eq_trans Eo (Z.mul_comm _ _))|].
        split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [exact Hh|].
        split; [exact Hef|]. split; [exact Hjn|]. split; [exact Hdr|].
        exists is. split; [reflexivity| exact (Hi is eq_refl)].
      + eapply SALL_pre; [intros s (Hs & _); exact Hs|].
        eapply SALL_bind; [apply g_free_gq|]. intros [].
        eapply SALL_bind; [apply g_free_gq|]. intros [].
        eapply SALL_bind; [apply gz_error_mem_x|]. intros g'.
        apply SALL_ret. intros s (Hs & Hk & He' & Eag' & Exg'). cbv beta. split; [exact Hs|]. unfold P1. left.
        cbn [fst snd].
        split; [reflexivity|]. destruct Hk as (Ksz & Km & Kf & Kw & _ & Ks & _).
        split; [unfold rcommon; rewrite Km, Kf, Kw, Ks, Eag'; exact Hc|]. split; [exact He'|].
        split; [rewrite Ksz; reflexivity| exact Exg'].
    - eapply SALL_bind; [apply g_free_gq|]. intros [].
      eapply SALL_bind; [apply g_free_gq|]. intros [].
      eapply SALL_bind; [apply gz_error_mem_x|]. intros g'.
      apply SALL_ret. intros s (Hs & Hk & He' & Eag' & Exg'). cbv beta. split; [exact Hs|]. unfold P1. left.
      cbn [fst snd].
      split; [reflexivity|]. destruct Hk as (Ksz & Km & Kf & Kw & _ & Ks & _).
      split; [unfold rcommon; rewrite Km, Kf, Kw, Ks, Eag'; exact Hc|]. split; [exact He'|].
      split; [rewrite Ksz; exact Hsz| exact Exg'].
    - eapply SALL_bind; [apply g_free_gq|]. intros [].
      eapply SALL_bind; [apply g_free_gq|]. intros [].
      eapply SALL_bind; [apply gz_error_mem_x|]. intros g'.
      apply SALL_ret. intros s (Hs & Hk & He' & Eag' & Exg'). cbv beta. split; [exact Hs|]. unfold P1. left.
      cbn [fst snd].
      split; [reflexivity|]. destruct Hk as (Ksz & Km & Kf & Kw & _ & Ks & _).
      split; [unfold rcommon; rewrite Km, Kf, Kw, Ks, Eag'; exact Hc|]. split; [exact He'|].
      split; [rewrite Ksz; exact Hsz| exact Exg']. }
  intros [g1 r1]. cbv beta. apply SALL_hypC. intros H1. unfold P1 in H1. cbn [fst snd] in H1.
  destruct H1 as [(-> & Hc1 & He1 & Hsz1 & Hx1') | (-> & Hc1 & He1 & Hs1 & Hi1 & Ho1 & Hsrc1 & Ha1 & Hx1 & Hh1 & Hef1
                                                    & Hj1 & Hd1 & is1 & Hz1 & q & j & His1)].
  { cbn [Z.eqb]. cbv iota. apply SALL_ret. intros s Hs. exists 0. split; [exact Hs|]. left. cbn [fst snd].
    split; [reflexivity| split; [exact Hc1| split; [exact He1| split; [left; exact Hsz1|
      split; [rewrite Hx1'; exact Hxh| rewrite Hx1'; exact Hxn]]]]]. }
  cbn [Z.eqb]. cbv iota.
  pose proof Hc1 as (Hm1 & Hfd1 & Hsk1 & Hw1 & Hag1).
  (* 1.4: direct 1 and junk -1: the auto-detect arm *)
  rewrite Hd1, Hj1. cbn [Z.eqb orb]. cbv iota.
  destruct (Z.eq_dec (g_err g1) Z_MEM_ERROR) as [Hmem|Hnm].
  { eapply SALL_bind; [apply gz_avail_mem; exact Hmem|].
    intros [ga ra]. cbv beta iota. apply SALL_pure_l. intros E. injection E as -> ->. cbn [Z.eqb]. cbv iota.
    apply SALL_ret. intros s Hs. exists 0. split; [exact Hs|]. left. cbn [fst snd].
    split; [reflexivity| split; [exact Hc1| split; [exact Hmem| split; [right; exists is1; exact Hz1|
      split; [rewrite Hx1; exact Hxh| rewrite Hx1; exact Hxn]]]]]. }
  assert (Hlive : g_err g1 = Z_OK \/ g_err g1 = Z_BUF_ERROR) by (rewrite He1 in Hnm |- *; exact (errok_live _ He Hnm)).
  assert (Hso1 : src_off g1 = 0) by (unfold src_off; rewrite Hsrc1; reflexivity).
  eapply SALL_bind.
  { apply gz_avail_0; [exact Hfd1| exact Hlive| exact Ha1| rewrite Hs1; reflexivity|
      rewrite Hi1, Hs1; reflexivity| rewrite Hso1, Hi1; unfold GZBUFSIZE; lia| rewrite Hso1; exact Hsrc1| exact Hag1]. }
  intros [ga ra]. cbv beta. cbn [fst snd]. apply SALL_pure_l. intros ->. cbn [Z.eqb]. cbv iota.
  apply SALL_ex_pre. intros k. apply SALL_pure_l. intros AP.
  apply (SALL_fact _ _ _ _ (rst_off fd p F s0 (0 + k))). intros Hk2.
  destruct AP as (Hk & Hia & Hsa' & Hsrc' & Hso' & Hsb' & Hli' & Hka & Heof).
  destruct (gkA_inv g1 ga Hka) as (Ex' & Em' & Efd' & Esz' & Ew' & Eo' & Eh' & Esk' & Ee' & _ & _ & Ez' & Edr' & _
                                   & Ej' & Eag').
  specialize (Heof Hef1). rewrite Hs1 in Heof, Hk.
  assert (Hc2 : rcommon fd ga) by (unfold rcommon; rewrite Em', Efd', Esk', Ew', Eag'; exact Hc1).
  assert (He2 : errok (g_err ga)) by (rewrite Ee', He1; exact He).
  assert (Hx2 : x_have (g_x ga) = 0 /\ 0 <= x_next (g_x ga)) by (rewrite Ex', Hx1; split; assumption).
  assert (Hb2 : rbufs ga).
  { unfold rbufs. rewrite Esz', Eo', Hli'.
    split; [exact Hs1|]. split; [exact Hi1|]. split; [exact Ho1|]. split; [exact Hsrc'|]. split; [exact Hso'|].
    split; [rewrite Hsa'; lia|]. split; [rewrite Hsa'; lia|]. split; [apply Hx2| destruct Hx2 as [-> _]; lia]. }
  (* 1.4's test for "nothing to look at": avail_in = 0, or a stall with fewer than four bytes (again is 0 here) *)
  rewrite Hsa'. rewrite Eag', Hag1. cbn [Z.eqb negb andb]. rewrite orb_false_r.
  destruct (k =? 0) eqn:Ek0; cbv iota.
  - (* empty file: ended, still with the fresh pair junk -1 / direct 1 *)
    apply Z.eqb_eq in Ek0. rewrite Ek0 in *.
    apply SALL_ret. intros s Hs. exists (0 + 0). split; [exact Hs|]. right. cbn [fst snd].
    split; [reflexivity|]. split; [exact Hc2|]. split; [exact He2|]. right. left.
    split; [exact Hb2|]. split; [rewrite Eh'; exact Hh1|]. split; [exact Hsa'|].
    split; [unfold GZBUFSIZE in Heof; lia|].
    split; [exists x; rewrite (rpend_have0 ga (proj1 Hx2)); reflexivity|].
    split; [exists is1; rewrite Ez'; exact Hz1|].
    right. rewrite Ej', Edr'. split; [exact Hj1| exact Hd1].
  - (* the four header bytes: a session *)
    apply Z.eqb_neq in Ek0.
    assert (HFn : F <> []) by (intros EF; assert (zlen F = 0) by (rewrite EF; reflexivity); lia).
    destruct (FM HFn) as (HF4 & M0 & M1 & M2 & M3).
    assert (Hk4 : 4 <= k) by (rewrite Heof; unfold GZBUFSIZE; lia).
    cbv iota zeta. rewrite Hia.
    replace ((k >? 3) && (lget (lsub F 0 k) 0 =? 31) && (lget (lsub F 0 k) 1 =? 139) && (lget (lsub F 0 k) 2 =? 8)
             && (lget (lsub F 0 k) 3 <? 32)) with true.
    2:{ rewrite !lget_lsub0 by lia. rewrite M0, M1, M2. symmetry.
        apply andb_true_iff; split; [apply andb_true_iff; split; [apply andb_true_iff; split;
          [apply andb_true_iff; split|]|]|].
        - apply Z.gtb_lt. lia.
        - apply Z.eqb_refl.
        - apply Z.eqb_refl.
        - apply Z.eqb_refl.
        - apply Z.ltb_lt. exact M3. }
    cbv iota. rewrite Ez', Hz1. cbv iota.
    assert (Ei0 : gr_i_reset is1 = i0_of q j) by (subst is1; unfold i0_of, gr_i_reset; reflexivity).
    assert (Ep : forall g'' : G, g_x g'' = g_x ga -> rpend g'' = []).
    { intros g'' E. apply rpend_have0. rewrite E. exact (proj1 Hx2). }
    apply SALL_ret. intros s Hs. exists (0 + k). split; [exact Hs|]. right. cbn [fst snd].
    split; [reflexivity|]. split; [exact Hc2|]. split; [exact He2|]. right. right.
    split; [exact Hb2|]. split; [reflexivity|]. split.
    + split; [exact HFn|]. exists q, j, [], (i0_of q j), [], [], [], (lsub F 0 k).
      split; [rewrite <- Ei0; reflexivity|]. split; [reflexivity|]. split; [constructor|]. split; [constructor|].
      split; [exact Hia|]. split.
      * rewrite Z.add_0_l. reflexivity.
      * rewrite Ep by reflexivity. reflexivity.
    + exists x. rewrite Ep by reflexivity. reflexivity.
Qed.

End RLook.
