(*                    (MokTopA driver walk, read_all;          's        split, item 1; DEV r0): Driver.read_all at
   side 2 (io_S, amallocD RESV / afreeD) in MokLogicA's judgment, from INV [] with 11 units of the large-mapping budget.
   - the loop (mloop READ_FUEL read_loop_body, by MokLogicA.mspecT_loop; READ_FUEL is never unfolded): the buffer is
     [(rd_buf, rd_cap)] with rd_cap = 65536 * 2 ^ j, j <= 10, and k + (10 - j) <= kb. A growth is AMALLOC_RULE at the
     local budget k + kinc (2 cap) (its None arm is dead: the rule's post is Some), then AFREE_RULE of the old buffer
     after INV_perm; j grows only below MAX_INPUT = 65536 * 2 ^ 10;
   - the open / read / close nodes by IO_RULE, the diagnostics by MokPrimA.IKP_stdio_write (stderr_pieces /
     stderr_fprintf / stderr_fwrite below), the bytes by u8s_of_bytes' range.
   - rd_post's RdExit case is `exists X, INV X` (              ): the cap / read-error exits keep the buffer.
   Section hypotheses: IO_RULE, AMALLOC_RULE, AFREE_RULE, OWNA_so, OWNA_perm, REQ_DRV (the buffer's requests). NEW. *)
(*                        (              item 2,     section 2,      ): the read loop's malloc / free take the
   GHOST-FDS rules (MokLogicFdsA.AMALLOC_FDS / AFREE_FDS, Section hypotheses AMRF / AFRF in AMR / AFR's place; AMR / AFR
   are now lemmas from them) with the ghost OpenSafeR.MX: the opened descriptor's entry is no device from the open
   (MokLogicFdsA.MX_after_openrA) to every read (MX_nreadA / MX_after_readA). STATEMENTS CHANGED: grow_post (Some:
   rd_invM), body_T (rd_invM), read_all_T (pre gains MokLogicFdsA.OPENG path mo: the open's guard and MX). NEW:
   io_at2, amal_atG, afree_atG, rd_invM, rd_invM_acct. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import ITree Nodes RunConst Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Prelim RSimProg Driver.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF ITreeAU2 NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokInvA MokLogicA MokPrimA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require OpenSafeR.   (*              the read loop's ghost MX *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.MokA Require MokLogicFdsA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section ReadAll.
  Variable NMAX : nat.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z).
  Variable OWNA : list (aptr * Z) -> PStateA -> Model -> Prop.
  Variable REQOK : list (aptr * Z) -> Z -> Prop.

  #[local] Notation tassn := MokLogicA.tassn.
  #[local] Notation mspecT := (MokLogicA.mspecT NMAX).
  #[local] Notation INV := (MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation IKP := (MokPrimA.IKP NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation IK := (MokPrimA.IK NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).
  #[local] Notation IOS := (Driver.io_S psa_so set_so_psa).

  Hypothesis IOR : MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  (*                 item 2: the ghost-fds forms of the two allocator rules; the old forms follow *)
  Hypothesis AMRF : MokLogicFdsA.AMALLOC_FDS NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Hypothesis AFRF : MokLogicFdsA.AFREE_FDS NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Lemma AMR : MokLogicA.AMALLOC_RULE NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK.
  Proof. exact (MokLogicFdsA.amalloc_rule_of_fds NMAX RESV B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA REQOK AMRF). Qed.
  Lemma AFR : MokLogicA.AFREE_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Proof. exact (MokLogicFdsA.afree_rule_of_fds NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA AFRF). Qed.
  Hypothesis OWNA_so : forall X s v mo, OWNA X s mo -> OWNA X (set_so_psa v s) mo.
  Hypothesis OWNA_perm : forall X Y s mo, Permutation X Y -> OWNA X s mo -> OWNA Y s mo.
  (** the buffer's requests: the first 64 KiB, and each doubling below MAX_INPUT *)
  Hypothesis REQ_DRV : REQOK [] 65536 /\ forall b j, (j < 10)%nat ->
    REQOK [(b, 65536 * 2 ^ Z.of_nat j)] (65536 * 2 ^ Z.of_nat (S j)).

  Lemma inv_acct : forall X s mo RNG A k, INV X s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros X s mo RNG A k (_ & _ & _ & Ha & _). exact Ha. Qed.

  (* ================================================================================================================= *)
  (** ** The diagnostics keep INV *)
  (* ================================================================================================================= *)
  Lemma IKP_stderr_pieces : forall ps buf, IKP (stderr_pieces (St:=PStateA) buf ps).
  Proof.
    intros ps; induction ps as [|p ps IH]; intros buf; cbn [stderr_pieces]; [apply MokPrimA.IKP_ret|].
    destruct (_ <? _); [| apply IH].
    apply MokPrimA.IKP_bind; [eapply MokPrimA.IKP_stdio_write; eassumption| intros _; apply IH].
  Qed.

  Lemma IKP_diag : forall d, IKP (Driver.io_diag IOS d).
  Proof.
    intros d. cbn [Driver.io_diag Driver.io_S].
    destruct d; cbn [Driver.s_diag]; unfold stderr_fprintf, stderr_fwrite;
      first [ apply MokPrimA.IKP_bind; [apply IKP_stderr_pieces| intros buf; eapply MokPrimA.IKP_stdio_write; eassumption]
            | destruct (0 <? _); [eapply MokPrimA.IKP_stdio_write; eassumption| apply MokPrimA.IKP_ret] ].
  Qed.

  (* ================================================================================================================= *)
  (** ** The rules at one state *)
  (* ================================================================================================================= *)
  (** a diagnostic, then a value *)
  Lemma diag_ret : forall {R} d (r : R) (P : tassn) (Q : R -> tassn),
    (forall s mo RNG A k, P s mo RNG A k -> exists X (G : Z -> Prop), INV X s mo RNG A k /\ G k /\
       forall s' mo' RNG' A' k', INV X s' mo' RNG' A' k' -> G k' -> Q r s' mo' RNG' A' k') ->
    mspecT P (mbind (Driver.io_diag IOS d) (fun _ => mret r)) Q.
  Proof.
    intros R d r P Q HP s mo RNG A k Hp. destruct (HP _ _ _ _ _ Hp) as (X & G & HI & HG & HQ).
    assert (T : mspecT (IK X G) (mbind (Driver.io_diag IOS d) (fun _ => mret r)) Q).
    { eapply MokLogicA.mspecT_bind; [apply IKP_diag|]. intros u. apply MokLogicA.mspecT_ret.
      intros s1 mo1 RNG1 A1 k1 [HI1 HG1]. split; [exact (inv_acct _ _ _ _ _ _ HI1)| exact (HQ _ _ _ _ _ HI1 HG1)]. }
    exact (T s mo RNG A k (conj HI HG)).
  Qed.

  (** an I/O node *)
  Lemma io_at : forall (Y : Type) n (dec : resp -> option Y) (P : tassn) (Q : Y -> tassn), RSimProg.io_node n ->
    (*                 item 3 (    form): the node's guard nsafe at the node, beside INV *)
    (forall s mo RNG A k, P s mo RNG A k -> exists X, INV X s mo RNG A k /\ nsafe n mo /\
       forall mo' a, INV X s mo' RNG A k -> Q a s mo' RNG A k) ->
    mspecT P (msys n dec) Q.
  Proof.
    intros Y n dec P Q Hn HP s mo RNG A k Hp. destruct (HP _ _ _ _ _ Hp) as (X & HI & HS & HQ).
    apply (IOR X Y n dec Q Hn s mo RNG A k). split; [exact HI|]. split; [exact HS|].
    intros rsp mo' evs a _ _ HI'. exact (HQ mo' a HI').
  Qed.

  (** malloc at the local budget k + kinc n *)
  Lemma amal_at : forall X n (P : tassn) (Q : option aptr -> tassn),
    (forall s mo RNG A k, P s mo RNG A k -> REQOK X n /\ INV X s mo RNG A k /\ k + MokLogicA.kinc n <= K_SEC /\
       forall p s' mo' RNG' A' k', INV ((p, n) :: X) s' mo' RNG' A' k' -> k <= k' <= k + MokLogicA.kinc n ->
         Q (Some p) s' mo' RNG' A' k') ->
    mspecT P (amallocD RESV n) Q.
  Proof.
    intros X n P Q HP s mo RNG A k Hp. destruct (HP _ _ _ _ _ Hp) as (HR & HI & Hb & HQ).
    pose proof (AMR X n (k + MokLogicA.kinc n) (psa_so s) HR s mo RNG A k
                  (conj HI (conj eq_refl (conj (Z.le_refl _) Hb)))) as T.
    eapply tsafeQ_epost_mono; [exact T|].
    intros [r s'] RNG' A' mo' _ (k' & Hk & (p & Er & HI' & Hk' & _)). cbn [fst snd] in *. subst r.
    exists k'. split; [exact Hk|]. apply HQ; [exact HI'| lia].
  Qed.

  (** free of the head block *)
  Lemma afree_at : forall X p n (P : tassn) (Q : unit -> tassn),
    (forall s mo RNG A k, P s mo RNG A k -> INV ((p, n) :: X) s mo RNG A k /\
       forall s' mo' RNG' A', INV X s' mo' RNG' A' k -> Q tt s' mo' RNG' A' k) ->
    mspecT P (afreeD p) Q.
  Proof.
    intros X p n P Q HP s mo RNG A k Hp. destruct (HP _ _ _ _ _ Hp) as (HI & HQ).
    pose proof (AFR X p n (psa_so s) k s mo RNG A k (conj HI (conj eq_refl eq_refl))) as T.
    eapply tsafeQ_epost_mono; [exact T|].
    intros [u s'] RNG' A' mo' _ (k' & Hk & HI' & _ & Ek). cbn [fst snd] in *. subst k'. destruct u.
    exists k. split; [lia| exact (HQ _ _ _ _ HI')].
  Qed.

  (**              an I/O node whose continuation keeps the node's step (IO_RULE's own form) *)
  Lemma io_at2 : forall (Y : Type) n (dec : resp -> option Y) (P : tassn) (Q : Y -> tassn), RSimProg.io_node n ->
    (forall s mo RNG A k, P s mo RNG A k -> exists X, INV X s mo RNG A k /\ nsafe n mo /\
       forall rsp mo' evs a, nstepA n mo rsp mo' evs -> dec rsp = Some a -> INV X s mo' RNG A k -> Q a s mo' RNG A k) ->
    mspecT P (msys n dec) Q.
  Proof.
    intros Y n dec P Q Hn HP s mo RNG A k Hp. destruct (HP _ _ _ _ _ Hp) as (X & HI & HS & HQ).
    apply (IOR X Y n dec Q Hn s mo RNG A k). split; [exact HI|]. split; [exact HS|].
    intros rsp mo' evs a Hst Hd HI'. exact (HQ rsp mo' evs a Hst Hd HI').
  Qed.

  (**              malloc / free with the read loop's ghost OpenSafeR.MX (MokLogicFdsA.vm_stable_MX) *)
  Lemma amal_atG : forall X n (P : tassn) (Q : option aptr -> tassn),
    (forall s mo RNG A k, P s mo RNG A k -> REQOK X n /\ INV X s mo RNG A k /\ k + MokLogicA.kinc n <= K_SEC /\
       OpenSafeR.MX mo /\
       forall p s' mo' RNG' A' k', INV ((p, n) :: X) s' mo' RNG' A' k' -> k <= k' <= k + MokLogicA.kinc n ->
         OpenSafeR.MX mo' -> Q (Some p) s' mo' RNG' A' k') ->
    mspecT P (amallocD RESV n) Q.
  Proof.
    intros X n P Q HP s mo RNG A k Hp. destruct (HP _ _ _ _ _ Hp) as (HR & HI & Hb & HM & HQ).
    pose proof (AMRF OpenSafeR.MX MokLogicFdsA.vm_stable_MX X n (k + MokLogicA.kinc n) (psa_so s) HR s mo RNG A k
                  (conj (conj HI (conj eq_refl (conj (Z.le_refl _) Hb))) HM)) as T.
    eapply tsafeQ_epost_mono; [exact T|].
    intros [r s'] RNG' A' mo' _ (k' & Hk & (p & Er & HI' & Hk' & _) & HM'). cbn [fst snd] in *. subst r.
    exists k'. split; [exact Hk|]. apply HQ; [exact HI'| lia| exact HM'].
  Qed.

  Lemma afree_atG : forall X p n (P : tassn) (Q : unit -> tassn),
    (forall s mo RNG A k, P s mo RNG A k -> INV ((p, n) :: X) s mo RNG A k /\ OpenSafeR.MX mo /\
       forall s' mo' RNG' A', INV X s' mo' RNG' A' k -> OpenSafeR.MX mo' -> Q tt s' mo' RNG' A' k) ->
    mspecT P (afreeD p) Q.
  Proof.
    intros X p n P Q HP s mo RNG A k Hp. destruct (HP _ _ _ _ _ Hp) as (HI & HM & HQ).
    pose proof (AFRF OpenSafeR.MX MokLogicFdsA.vm_stable_MX X p n (psa_so s) k s mo RNG A k
                  (conj (conj HI (conj eq_refl eq_refl)) HM)) as T.
    eapply tsafeQ_epost_mono; [exact T|].
    intros [u s'] RNG' A' mo' _ (k' & Hk & (HI' & _ & Ek) & HM'). cbn [fst snd] in *. subst k'. destruct u.
    exists k. split; [lia| exact (HQ _ _ _ _ HI' HM')].
  Qed.

  (* ================================================================================================================= *)
  (** ** Arithmetic and bytes *)
  (* ================================================================================================================= *)
  Lemma j_lt10 : forall j, 65536 * 2 ^ Z.of_nat j < Driver.MAX_INPUT -> (j < 10)%nat.
  Proof.
    intros j Hj. unfold Driver.MAX_INPUT in Hj. destruct (Nat.lt_ge_cases j 10) as [Hl|Hg]; [exact Hl|]. exfalso.
    assert (1024 <= 2 ^ Z.of_nat j) by (change 1024 with (2 ^ 10); apply Z.pow_le_mono_r; lia). lia.
  Qed.

  Lemma cap_dbl : forall j, 65536 * 2 ^ Z.of_nat j * 2 = 65536 * 2 ^ Z.of_nat (S j).
  Proof. intros j. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia. Qed.

  Lemma u8s_range : forall bs, Forall (fun b => 0 <= b < 256) (Driver.u8s_of_bytes bs).
  Proof.
    intros bs. unfold Driver.u8s_of_bytes. apply Forall_map, Forall_forall. intros b _.
    pose proof (bv_unsigned_in_range 8 b) as R. change (bv_modulus 8) with 256 in R. exact R.
  Qed.

  (* ================================================================================================================= *)
  (** ** The post, the loop invariant, the loop body *)
  (* ================================================================================================================= *)
  Definition rd_post (kb : Z) : @Driver.rd_result aptr -> tassn := fun r s mo RNG A k =>
    k <= kb /\ kb <= K_SEC /\
    match r with
    | Driver.RdExit => exists X, INV X s mo RNG A k
    | Driver.RdDone buf content => exists j, (j <= 10)%nat /\ INV [(buf, 65536 * 2 ^ Z.of_nat j)] s mo RNG A k
                                   /\ Forall (fun b => 0 <= b < 256) content
    end.

  Definition rd_inv (kb : Z) (st : @Driver.rd_st aptr) : tassn := fun s mo RNG A k =>
    exists j, (j <= 10)%nat /\ Driver.rd_cap st = 65536 * 2 ^ Z.of_nat j
      /\ INV [(Driver.rd_buf st, Driver.rd_cap st)] s mo RNG A k
      /\ Forall (fun b => 0 <= b < 256) (Driver.rd_content st)
      /\ k + (10 - Z.of_nat j) <= kb /\ kb <= K_SEC.

  Lemma rd_post_acct : forall kb r s mo RNG A k, rd_post kb r s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof.
    intros kb [|buf content] s mo RNG A k (_ & _ & Hr).
    - destruct Hr as (X & HI). exact (inv_acct _ _ _ _ _ _ HI).
    - destruct Hr as (j & _ & HI & _). exact (inv_acct _ _ _ _ _ _ HI).
  Qed.

  Lemma rd_inv_acct : forall kb st s mo RNG A k, rd_inv kb st s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros kb st s mo RNG A k (j & _ & _ & HI & _). exact (inv_acct _ _ _ _ _ _ HI). Qed.

  (**              the loop invariant with the ghost MX (the opened descriptor is no device) *)
  Definition rd_invM (kb : Z) (st : @Driver.rd_st aptr) : tassn := fun s mo RNG A k =>
    rd_inv kb st s mo RNG A k /\ OpenSafeR.MX mo.

  Lemma rd_invM_acct : forall kb st s mo RNG A k, rd_invM kb st s mo RNG A k -> acct_ok NMAX RNG A mo.
  Proof. intros kb st s mo RNG A k [HR _]. exact (rd_inv_acct _ _ _ _ _ _ _ HR). Qed.

  (** the growth: the buffer as it was, or doubled *)
  Definition grow_post (kb : Z) (g : option (@Driver.rd_st aptr)) : tassn :=
    match g with
    | None => fun s mo RNG A k => (exists X, INV X s mo RNG A k) /\ k <= kb /\ kb <= K_SEC
    | Some st1 => rd_invM kb st1
    end.

  Lemma body_T : forall rs fd path kb st,
    mspecT (rd_invM kb st) (Driver.read_loop_body IOS (amallocD RESV) afreeD rs fd path st)
           (fun r => match r with inl st' => rd_invM kb st' | inr r' => rd_post kb r' end).
  Proof.
    intros rs fd path kb [buf cap content]. unfold Driver.read_loop_body.
    cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content]. cbv zeta.
    eapply MokLogicA.mspecT_bind with (Q1 := grow_post kb).
    - destruct (Prelim.zlength content =? cap) eqn:Elen.
      + destruct (Driver.MAX_INPUT <=? cap) eqn:Emax.
        * (* the cap: refuse *)
          apply diag_ret. intros s mo RNG A k ((j & Hj & Hc & HI & HF & Hk & Hkb) & HM). cbn [Driver.rd_cap Driver.rd_buf] in *.
          exists [(buf, cap)], (fun k' => k' <= kb /\ kb <= K_SEC). split; [exact HI|]. split; [lia|].
          intros s' mo' RNG' A' k' HI' HG. cbn [grow_post]. split; [exists [(buf, cap)]; exact HI'| exact HG].
        * (* double: malloc 2 cap, free the old buffer *)
          eapply MokLogicA.mspecT_bind with (Q1 := fun nb => match nb with
              | Some nb' => fun s mo RNG A k => exists j, (j < 10)%nat /\ cap = 65536 * 2 ^ Z.of_nat j
                              /\ INV [(nb', cap * 2); (buf, cap)] s mo RNG A k
                              /\ Forall (fun b => 0 <= b < 256) content
                              /\ k + (10 - Z.of_nat (S j)) <= kb /\ kb <= K_SEC /\ OpenSafeR.MX mo
              | None => fun _ _ _ _ _ => False end).
          -- apply (amal_atG [(buf, cap)] (cap * 2)).
             intros s mo RNG A k ((j & Hj & Hc & HI & HF & Hk & Hkb) & HM). cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content] in *.
             apply Z.leb_gt in Emax. rewrite Hc in Emax. pose proof (j_lt10 j Emax) as Hj10.
             pose proof (MokPrimA.kinc_range (cap * 2)) as Hki.
             split; [rewrite Hc, cap_dbl; exact (proj2 REQ_DRV buf j Hj10)|].
             split; [exact HI|]. split; [lia|]. split; [exact HM|].
             intros p s' mo' RNG' A' k' HI' Hk' HM'. exists j. split; [exact Hj10|]. split; [exact Hc|].
             split; [exact HI'|]. split; [exact HF|]. split; [lia|]. split; [exact Hkb| exact HM'].
          -- intros [nb'|]; [| intros s mo RNG A k []].
             eapply MokLogicA.mspecT_bind with (Q1 := fun _ => rd_invM kb (Driver.mkRd nb' (cap * 2) content)).
             ++ apply (afree_atG [(nb', cap * 2)] buf cap).
                intros s mo RNG A k (j & Hj & Hc & HI & HF & Hk & Hkb & HM).
                split; [eapply MokLogicA.INV_perm; [exact OWNA_perm| apply perm_swap| exact HI]|]. split; [exact HM|].
                intros s' mo' RNG' A' HI' HM'. split; [| exact HM']. exists (S j). cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
                split; [lia|]. split; [rewrite Hc; apply cap_dbl|]. split; [exact HI'|]. split; [exact HF|].
                split; [exact Hk| exact Hkb].
             ++ intros _. apply MokLogicA.mspecT_ret. intros s mo RNG A k HR.
                split; [exact (rd_invM_acct _ _ _ _ _ _ _ HR)| exact HR].
      + (* room left *)
        apply MokLogicA.mspecT_ret. intros s mo RNG A k HR. split; [exact (rd_invM_acct _ _ _ _ _ _ _ HR)| exact HR].
    - intros [[buf1 cap1 content1]|].
      + cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content]. cbv zeta.
        eapply MokLogicA.mspecT_bind with (Q1 := fun _ => rd_invM kb (Driver.mkRd buf1 cap1 content1)).
        * apply io_at2; [exact I|]. intros s mo RNG A k ((j & Hj & Hc & HI & HF & Hk & Hkb) & HM).
          exists [(buf1, cap1)]. split; [exact HI|]. split; [exact (MokLogicFdsA.MX_nreadA _ _ _ mo HM)|]. intros rsp mo' evs a Hst _ HI'. split; [| exact (MokLogicFdsA.MX_after_readA _ _ _ mo rsp mo' evs HM Hst)]. exists j. auto 6.
        * intros [e|bs].
          -- apply diag_ret. intros s mo RNG A k ((j & Hj & Hc & HI & HF & Hk & Hkb) & HM). cbn [Driver.rd_cap Driver.rd_buf] in *.
             exists [(buf1, cap1)], (fun k' => k' <= kb /\ kb <= K_SEC). split; [exact HI|]. split; [lia|].
             intros s' mo' RNG' A' k' HI' (Hk' & Hkb'). split; [exact Hk'|]. split; [exact Hkb'|]. exists [(buf1, cap1)]. exact HI'.
          -- destruct (length bs =? 0)%nat.
             ++ apply MokLogicA.mspecT_ret. intros s mo RNG A k ((j & Hj & Hc & HI & HF & Hk & Hkb) & HM).
                cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content] in *.
                split; [exact (inv_acct _ _ _ _ _ _ HI)|]. split; [lia|]. split; [exact Hkb|].
                exists j. split; [exact Hj|]. split; [rewrite <- Hc; exact HI| exact HF].
             ++ apply MokLogicA.mspecT_ret. intros s mo RNG A k ((j & Hj & Hc & HI & HF & Hk & Hkb) & HM).
                cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content] in *.
                split; [exact (inv_acct _ _ _ _ _ _ HI)|]. split; [| exact HM]. exists j. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
                split; [exact Hj|]. split; [exact Hc|]. split; [exact HI|].
                split; [apply Forall_app; split; [exact HF| apply u8s_range]|]. split; [exact Hk| exact Hkb].
      + apply MokLogicA.mspecT_ret. intros s mo RNG A k (HX & Hk & Hkb).
        destruct HX as (X & HI). split; [exact (inv_acct _ _ _ _ _ _ HI)|].
        split; [exact Hk|]. split; [exact Hkb|]. exists X. exact HI.
  Qed.

  (* ================================================================================================================= *)
  (** ** read_all *)
  (* ================================================================================================================= *)
  Theorem read_all_T : forall rs path kb,
    mspecT (fun s mo RNG A k => (INV [] s mo RNG A k /\ k + 11 <= kb /\ kb <= K_SEC) /\ MokLogicFdsA.OPENG path mo)
           (Driver.read_all IOS (amallocD RESV) afreeD rs path)
           (rd_post kb).
  Proof.
    intros rs path kb. unfold Driver.read_all.
    eapply MokLogicA.mspecT_bind with (Q1 := fun r s mo RNG A k => (INV [] s mo RNG A k /\ k + 11 <= kb /\ kb <= K_SEC) /\ (forall fd, r = SVal fd -> OpenSafeR.MX mo)).
    - apply io_at2; [exact I|]. intros s mo RNG A k ((HI & Hk & Hkb) & HG). exists []. split; [exact HI|]. split; [exact (MokLogicFdsA.OPENG_nsafe _ _ HG)|].
      intros rsp mo' evs a Hst Hd HI'. split; [auto|]. intros fd Ea. subst a. destruct HG as (HM & HmA & Hok & _). exact (MokLogicFdsA.MX_after_openrA _ mo rsp mo' evs HmA HM Hok Hst).
    - intros [e|fd].
      + apply diag_ret. intros s mo RNG A k ((HI & Hk & Hkb) & _).
        exists [], (fun k' => k' <= kb /\ kb <= K_SEC). split; [exact HI|]. split; [lia|].
        intros s' mo' RNG' A' k' HI' (Hk' & Hkb'). split; [exact Hk'|]. split; [exact Hkb'|]. exists []. exact HI'.
      + eapply MokLogicA.mspecT_bind with (Q1 := fun b => match b with
            | Some buf => rd_invM kb (Driver.mkRd buf 65536 [])
            | None => fun _ _ _ _ _ => False end).
        * apply (amal_atG [] 65536). intros s mo RNG A k ((HI & Hk & Hkb) & HMf). pose proof (HMf fd eq_refl) as HM.
          pose proof (MokPrimA.kinc_range 65536) as Hki.
          split; [exact (proj1 REQ_DRV)|]. split; [exact HI|]. split; [lia|]. split; [exact HM|].
          intros p s' mo' RNG' A' k' HI' Hk' HM'. split; [| exact HM']. exists O. cbn [Driver.rd_cap Driver.rd_buf Driver.rd_content].
          split; [lia|]. split; [reflexivity|]. split; [exact HI'|]. split; [constructor|]. split; [lia| exact Hkb].
        * intros [buf|]; [| intros s mo RNG A k []].
          eapply MokLogicA.mspecT_bind with (Q1 := rd_post kb).
          -- apply (MokLogicA.mspecT_loop NMAX _ (rd_invM kb) (rd_post kb)).
             ++ exact (rd_invM_acct kb).
             ++ exact (rd_post_acct kb).
             ++ intros st. apply body_T.
          -- intros [|buf' content].
             ++ apply MokLogicA.mspecT_ret. intros s mo RNG A k HR. split; [exact (rd_post_acct _ _ _ _ _ _ _ HR)| exact HR].
             ++ eapply MokLogicA.mspecT_bind with (Q1 := fun _ => rd_post kb (Driver.RdDone buf' content)).
                ** apply io_at; [exact I|]. intros s mo RNG A k (Hk & Hkb & j & Hj & HI & HF).
                   exists [(buf', 65536 * 2 ^ Z.of_nat j)]. split; [exact HI|]. split; [exact I|]. intros mo' a HI'.   (*                 item 3: the close's guard is True *)
                   split; [exact Hk|]. split; [exact Hkb|]. exists j. auto.
                ** intros _. apply MokLogicA.mspecT_ret. intros s mo RNG A k HR.
                   split; [exact (rd_post_acct _ _ _ _ _ _ _ HR)| exact HR].
  Qed.
End ReadAll.
