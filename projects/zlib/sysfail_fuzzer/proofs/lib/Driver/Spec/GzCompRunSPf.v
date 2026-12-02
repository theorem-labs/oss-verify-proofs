(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzErrorRun StrError GzRunS GzRunFacts GzWriteRun
  GzWriteRunPf GzWokC GzCompRunPf GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzCompFrame.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

 
Lemma runL_add_mret : forall {A} n j garb (m : GH -> SMG A) own R (P : A -> Prop),
  GzRunFacts.gz_runL n j garb m own R ->
  (forall gh a gh', m (ZHooksS.hooksS garb) gh = MRet (a, gh') -> P a) ->
  GzRunFacts.gz_runL n j garb m own (fun a k => R a k /\ P a).
Proof.
  intros A n j garb m own R P H HP gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & K & Q & PK & SW' & HR).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact K|]. split; [exact Q|]. split; [exact PK|]. split; [exact SW'|].
  split; [exact HR | exact (HP gh a gh' E)].
Qed.

 
Lemma err_h_avail : forall {G : Type} (hk : ZHooksS.gzhooks G) g err msg s g' s',
  GzErrorS.gz_error_h hk g err msg s = MRet (g', s') -> gz_avail_in g' = gz_avail_in g.
Proof.
  intros G hk g err msg s g' s' H. unfold GzErrorS.gz_error_h in H. sinv H u s1 E1.
  assert (EM : forall msg' alloc, gz_avail_in (gz_error_m g err msg' alloc) = gz_avail_in g).
  { intros msg' alloc. destruct (GzErrorRun.gz_error_m_errmsg g err msg' alloc) as (e & m & EQ & _). rewrite EQ. reflexivity. }
  destruct msg as [t|].
  - destruct (err =? Z_MEM_ERROR).
    + rinv H. apply EM.
    + sinv H ra s2 E2. rinv H. apply EM.
  - rinv H. apply EM.
Qed.

Lemma init_avail : forall {G : Type} (hk : ZHooksS.gzhooks G) g s r s',
  gz_init_m hk (GzErrorS.gz_error_h hk) g s = MRet (r, s') -> gz_avail_in (snd r) = gz_avail_in g.
Proof.
  intros G hk g s r s' H. unfold gz_init_m in H. cbv zeta in H. sinv H ri s1 E1.
  destruct ri as [[bi fi]|].
  - cbv beta iota zeta in H. destruct (negb (gz_direct g =? 0)).
    + rinv H. reflexivity.
    + sinv H ro s2 E2. destruct ro as [[bo fo]|].
      * cbv beta iota zeta in H. sinv H rd s3 E3. destruct rd as [od zr]. cbv beta iota in H.
        destruct od as [ds|].
        -- destruct (zr_rc zr =? Z_OK).
           ++ rinv H. reflexivity.
           ++ sinv H u1 s4 E4. sinv H u2 s5 E5. sinv H g1 s6 E6. rinv H. exact (err_h_avail hk _ _ _ _ _ _ E6).
        -- sinv H u1 s4 E4. sinv H u2 s5 E5. sinv H g1 s6 E6. rinv H. exact (err_h_avail hk _ _ _ _ _ _ E6).
      * cbv beta iota in H. sinv H u1 s3 E3. sinv H g1 s4 E4. rinv H. exact (err_h_avail hk _ _ _ _ _ _ E4).
  - cbv beta iota in H. sinv H g1 s2 E2. rinv H. exact (err_h_avail hk _ _ _ _ _ _ E2).
Qed.

 
Lemma wok_of_wokc0 : forall g, GzWokC.gz_wokc g -> gz_size g = 0 -> gz_wok g.
Proof.
  intros g W SZ. unfold GzWokC.gz_wokc in W. unfold gz_wok.
  destruct W as (M & W1 & W2 & D & S & A & R & F & Z0 & ZN).
  refine (conj M (conj W1 (conj W2 (conj D (conj S (conj A (conj R (conj F (conj Z0 _))))))))).
  intros NZ. exfalso. exact (NZ SZ).
Qed.

 
Definition gz_comp_run_stmt_c : Prop :=
  forall g ext flush, GzWriteRun.gz_wokwc g -> 0 <= flush <= 5 ->
    (forall a, gz_next_in g = GpAt a -> 0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= zlen ext /\ byte_list ext) ->
    ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (gz_blks g)
      (fun r kept => GzWriteRun.wrelc g (fst r) kept /\ (GzWriteRun.gz_wokw g -> GzWriteRun.wrel g (fst r) kept)
                     /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                     /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 ->
                           exists q1, gz_next_in (snd (fst r)) = GpBuf q1)).

Theorem gz_comp_run_c : gz_comp_run_stmt_c.
Proof.
  intros g ext flush (WC & WX) FL HA HE. apply GzRunFacts.gz_runS_of_runL.
  destruct (Z.eq_dec (gz_size g) 0) as [SZ|NZ].
  2: { pose proof (GzCompRunCPf.gz_comp_run_bufs_c g ext flush (conj WC WX) FL NZ HA HE) as HB.
       eapply GzRunFacts.gz_runL_weaken; [ | | | exact HB]; [lia | lia |].
       intros r kept (W & S & A & B & _). split; [exact W|]. split; [exact S|]. split; [exact A | exact B]. }
  assert (W0 : gz_wok g) by exact (wok_of_wokc0 g WC SZ).
  assert (A0 : gz_avail_in g = 0).
  { pose proof W0 as (_ & _ & _ & _ & _ & _ & _ & _ & Z0 & _). destruct (Z0 SZ) as (_ & _ & _ & A0). exact A0. }
  assert (E0 : ext = []) by (apply HE; right; exact A0). subst ext.
  assert (WW : GzWriteRun.gz_wokw g) by (split; [exact W0 | exact WX]).
  assert (E : (gz_size g =? 0) = true) by (apply Z.eqb_eq; exact SZ).
  unfold gz_comp_x. rewrite E. cbv beta iota.
  eapply (GzWriteRunPf.gz_runL_bindN 7 7 1 1); [lia | lia | lia |
    apply runL_add_mret; [apply GzCompRunPf.init_runL6; [exact WW | exact SZ] |
                          intros gh a gh' EM; exact (init_avail _ _ _ _ _ EM)] |].
  intros [r0 g1] kept ((WR & RS & SK & PS & HV) & AV). unfold GzWriteRun.wrel in WR. cbn [fst snd] in WR, RS, SK, PS, HV, AV.
  destruct WR as (W1 & P1 & S1 & E1).
  destruct RS as [(R0 & SZ1)|(R0 & NZ1)]; subst r0.
  - cbv beta iota. replace (-1 =? -1) with true by reflexivity. cbv iota.
    apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold GzWriteRun.wrelc, GzWriteRun.wrel. cbn [fst snd].
    split; [split; [exact (GzWriteRun.gz_wokw_wokwc _ W1)|]; split; [exact P1|]; split; [exact S1 | exact E1]|].
    split; [intros _; split; [exact W1|]; split; [exact P1|]; split; [exact S1 | exact E1]|].
    split; [rewrite AV; lia | intros q _ NZg; exfalso; exact (NZg SZ)].
  - apply (GzRunFacts.gz_runL_of_runLd GzCompRunPf.ntk 1 1); [exact GzCompRunPf.ntk_le1|].
    eapply GzCompRunPf.runLd_weaken_rel; [apply Z.le_refl | | exact (GzCompRunPf.comp_k_runLd g1 flush kept W1 FL P1)].
    intros r k' (W & P & C & _ & _). split; [lia|].
    pose proof C as (Cs & Cz & _ & _ & _ & _ & (Ca0 & Ca) & _ & _ & _ & _).
    unfold GzWriteRun.wrelc, GzWriteRun.wrel.
    split; [split; [exact (GzWriteRun.gz_wokw_wokwc _ W)|]; split; [exact P|];
            split; [rewrite Cs; exact S1 | intros H; exact (GzCompRunPf.cr_s32 _ _ C (E1 H))]|].
    split; [intros _; split; [exact W|]; split; [exact P|];
            split; [rewrite Cs; exact S1 | intros H; exact (GzCompRunPf.cr_s32 _ _ C (E1 H))]|].
    split; [rewrite AV in Ca; exact Ca | intros q _ NZg; exfalso; exact (NZg SZ)].
Qed.
