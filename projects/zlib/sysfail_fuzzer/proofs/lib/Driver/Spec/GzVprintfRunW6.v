(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzErrorRun SysState GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWrite_m GzWriteRun GzWokC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
Import ListNotations.
Open Scope Z_scope.

Module VWF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.
Module VWE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzErrorRun.
Module VWW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.

 
 

 
Lemma vw_wokwc_avail0 : forall g, VWW.gz_wokwc g -> gz_avail_in g = 0 ->
  VWW.gz_wokwc (gz_set_next_in (GpBuf 0) g).
Proof.
  intros g [[HM [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX] A1. split; [| exact WX].
  refine (conj HM (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7 (conj S0 _))))))))).
  intros Hs. destruct (S1 Hs) as (E1 & E2 & E3 & E4 & E5).
  split; [exact E1 |]. split; [exact E2 |].
  split; [right; left; split; [exact A1 | exists 0; split; [reflexivity | cbn; lia]] |].
  split; [exact E4 | exact E5].
Qed.

 
Lemma vw_wokwc_move : forall g b s q (s' : list Z),
  VWW.gz_wokwc g -> gz_size g <> 0 -> gz_in g = Some (b, s) -> gz_next_in g = GpBuf q -> 0 < gz_avail_in g ->
  0 <= q -> q + gz_avail_in g <= 2 * gz_want g ->
  length s' = length s -> GzWrite_m.byte_list s' ->
  VWW.gz_wokwc (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g)).
Proof.
  intros g b s q s' [[HM [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX] Hs Hin HNX A Q0 QA Ls BL. split; [| exact WX].
  refine (conj HM (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7 (conj _ _))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. destruct (S1 Hs) as (E1 & (b0 & bs0 & Hin0 & Hl0 & Hb0) & E3 & E4 & E5).
    rewrite Hin in Hin0. injection Hin0 as <- <-.
    split; [exact E1 |].
    split; [exists b, s'; split; [reflexivity | split; [unfold GzWrite_m.zlen in *; rewrite Ls; exact Hl0 | exact BL]] |].
    split; [right; right; exists 0; split; [reflexivity | cbn; lia] |].
    split; [exact E4 | exact E5].
Qed.

 
Lemma vw_wokwc_strict : forall g, VWW.gz_wokwc g ->
  (gz_size g <> 0 ->
     (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0)
     /\ (forall q, gz_next_in g = GpBuf q -> 0 < gz_avail_in g -> q + gz_avail_in g <= gz_size g)) ->
  VWW.gz_wokw g.
Proof. intros g [C X] HB. exact (conj (GzWokC.gz_wokc_wok g C HB) X). Qed.

 
Lemma vw_wokwc_setavail : forall g q a' pos', VWW.gz_wokwc g -> gz_size g <> 0 -> gz_next_in g = GpBuf q ->
  0 <= q -> 0 < a' -> q + a' <= 2 * gz_want g ->
  VWW.gz_wokwc (gz_set_pos pos' (gz_set_avail_in a' g)).
Proof.
  intros g q a' pos' [[HM [W1 [W2 [W3 [W4 [W5 [W6 [W7 [S0 S1]]]]]]]]] WX] Hs HNX Q0 A QA. split; [| exact WX].
  refine (conj HM (conj W1 (conj W2 (conj W3 (conj W4 (conj W5 (conj W6 (conj W7 (conj _ _))))))))).
  - intros E. exfalso. exact (Hs E).
  - intros _. destruct (S1 Hs) as (E1 & E2 & E3 & E4 & E5).
    split; [exact E1 |]. split; [exact E2 |].
    split; [right; right; exists q; split; [exact HNX | cbn; lia] |].
    split; [exact E4 | exact E5].
Qed.

 
Lemma vw_wokwc_size : forall g, VWW.gz_wokwc g -> gz_size g <> 0 -> gz_size g = gz_want g.
Proof.
  intros g [[_ [_ [_ [_ [_ [_ [_ [_ [_ S1]]]]]]]]] _] Hs. exact (proj1 (S1 Hs)).
Qed.

Lemma vw_forall_firstn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (firstn n l).
Proof. intros A P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj1 H). Qed.
Lemma vw_forall_skipn : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. intros A P n l H. rewrite <- (firstn_skipn n l) in H. apply Forall_app in H. exact (proj2 H). Qed.

 
 

 
Lemma vw_error_m_err : forall g err msg alloc,
  gz_err (gz_error_m g err msg alloc) = err \/ gz_err (gz_error_m g err msg alloc) = Z_MEM_ERROR.
Proof.
  intros g err [s|] alloc; cbn [gz_error_m]; [| left; reflexivity].
  destruct (err =? Z_MEM_ERROR); [left; reflexivity|]. destruct alloc; [left | right]; reflexivity.
Qed.

 
Lemma vw_error_m_wokw : forall g err msg alloc, VWW.gz_wokw g -> VWW.gz_wokw (gz_error_m g err msg alloc).
Proof.
  intros g err msg alloc (W & _ & B & C).
  destruct (VWE.gz_error_m_errmsg g err msg alloc) as (e & m & -> & HM & _).
  split; [exact W|]. split; [exact HM|]. split; [exact B | exact C].
Qed.
Lemma vw_error_m_self : forall g err msg alloc, gz_self (gz_error_m g err msg alloc) = gz_self g.
Proof. intros g err msg alloc. destruct (VWE.gz_error_m_errmsg g err msg alloc) as (e & m & -> & _). reflexivity. Qed.
Lemma vw_error_m_psh : forall g err msg alloc,
  gz_pos (gz_error_m g err msg alloc) = gz_pos g /\ gz_skip (gz_error_m g err msg alloc) = gz_skip g
  /\ gz_have (gz_error_m g err msg alloc) = gz_have g.
Proof.
  intros g err msg alloc. destruct (VWE.gz_error_m_errmsg g err msg alloc) as (e & m & -> & _).
  split; [reflexivity | split; reflexivity].
Qed.



Lemma vw_s64_mod : forall a b, a mod 2 ^ 64 = b mod 2 ^ 64 -> SysState.s64 a = SysState.s64 b.
Proof. intros a b E. unfold SysState.s64, SysState.m64. cbv zeta. rewrite E. reflexivity. Qed.
Lemma vw_s64_shift : forall y, exists k, SysState.s64 y = y + k * 2 ^ 64.
Proof.
  intros y. unfold SysState.s64, SysState.m64. cbv zeta. rewrite (Z.mod_eq y (2 ^ 64)) by lia.
  match goal with |- exists _, (if ?c then _ else _) = _ => destruct c end.
  - exists (- (y / 2 ^ 64)). ring.
  - exists (- (y / 2 ^ 64) - 1). ring.
Qed.
Lemma vw_s64_undo : forall x r, SysState.s64 (SysState.s64 (x + r) - r) = SysState.s64 x.
Proof.
  intros x r. destruct (vw_s64_shift (x + r)) as [k ->]. apply vw_s64_mod.
  replace (x + r + k * 2 ^ 64 - r) with (x + k * 2 ^ 64) by ring. apply Z.mod_add. lia.
Qed.

Ltac vw_s32_const := unfold gz_s32; split; [apply Z.leb_le | apply Z.ltb_lt]; reflexivity.

 
 

Lemma vw_error_runL : forall garb g err msg own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  (forall s, msg = Some s -> forall b,
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s))) ->
  VWF.gz_runL 1 1 garb (fun hk => GzErrorS.gz_error_h hk g err msg) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc).
Proof.
  intros garb g err msg own HA P RQ. unfold GzErrorS.gz_error_h.
  eapply (VWF.gz_runL_weaken (0 + 1) (0 + 1) 1 1); [lia | lia | intros a k H; exact H |].
  apply (VWF.gz_runL_bind 0 0 1 1) with (R1 := fun _ kept => Permutation (VWE.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (VWE.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [VWE.msgblk app] in PM. apply VWF.gz_runL_ret; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [VWE.msgblk app] in PM.
        assert (P2 : Permutation own (b :: VWE.gz_blks_nomsg g)) by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply VWF.gz_runL_free.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (VWF.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3. rewrite N.eqb_refl in P3.
           apply Permutation_sym. exact P3.
  - intros [] kept PK. destruct msg as [s|].
    + destruct (err =? Z_MEM_ERROR) eqn:EE.
      * eapply (VWF.gz_runL_weaken 0 0 1 1); [lia | lia | intros a k H; exact H |].
        apply VWF.gz_runL_ret; [lia | lia |]. split.
        -- cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply VWE.blks_errmsg | exact PK].
        -- exists None. cbn [gz_error_m]. rewrite EE. reflexivity.
      * eapply (VWF.gz_runL_weaken (1 + 0) (1 + 0) 1 1); [lia | lia | intros a k H; exact H |].
        apply (VWF.gz_runL_bind 1 1 0 0) with
          (R1 := fun r kept' => match r with None => kept' = kept
                               | Some (b, _) => kept' = kept ++ [b] end); [lia | |].
        -- apply VWF.gz_runL_malloc; [exact (RQ s eq_refl) | reflexivity | intros t; reflexivity].
        -- intros r kept' E. apply VWF.gz_runL_ret; [lia | lia |]. cbn [option_map].
           destruct r as [[b f]|]; subst kept'.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply VWE.blks_errmsg|]. cbn [VWE.msgblk app].
                 eapply perm_trans; [apply Permutation_cons_append | apply Permutation_app_tail; exact PK].
              ** exists (Some b). reflexivity.
           ++ split.
              ** cbn [gz_error_m]. rewrite EE. eapply perm_trans; [apply VWE.blks_errmsg | exact PK].
              ** exists None. reflexivity.
    + eapply (VWF.gz_runL_weaken 0 0 1 1); [lia | lia | intros a k H; exact H |].
      apply VWF.gz_runL_ret; [lia | lia |]. split.
      * cbn [gz_error_m]. eapply perm_trans; [apply VWE.blks_errmsg | exact PK].
      * exists None. reflexivity.
Qed.

 
Lemma vw_stall_runL : forall g, (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) -> GzPathS.gz_path_ok g ->
  VWF.gz_runL 1 1 ZHooksD.G0 (fun hk => gzv_stall hk g) (gz_blks g)
    (fun p kept => Permutation (gz_blks (snd p)) kept /\ (VWW.gz_wokw g -> VWW.gz_wokw (snd p))
                   /\ gz_self (snd p) = gz_self g /\ gz_s32 (gz_err (snd p))
                   /\ (gz_pos (snd p) = gz_pos g /\ gz_skip (snd p) = gz_skip g /\ gz_have (snd p) = gz_have g)).
Proof.
  intros g HA HP. unfold gzv_stall.
  eapply (VWF.gz_runL_weaken (1 + 0) (1 + 0) 1 1); [lia | lia | intros p k H; exact H |].
  apply (VWF.gz_runL_bind 1 1 0 0) with
    (R1 := fun g1 kept => Permutation (gz_blks g1) kept
                          /\ exists alloc, g1 = gz_error_m g Z_BUF_ERROR (Some STALL_MSG) alloc); [lia | |].
  - apply vw_error_runL; [exact HA | apply Permutation_refl |].
    intros s E b. injection E as <-.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT, gz_msg_size,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX.
    unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HP.
    change (Z.of_nat (length STALL_MSG)) with 25. lia.
  - intros g1 kept (P1 & alloc & ->). apply VWF.gz_runL_ret; [lia | lia |]. cbn [snd].
    split; [exact P1 |]. split; [apply vw_error_m_wokw |]. split; [apply vw_error_m_self |].
    split; [| exact (vw_error_m_psh g Z_BUF_ERROR (Some STALL_MSG) alloc)].
    destruct (vw_error_m_err g Z_BUF_ERROR (Some STALL_MSG) alloc) as [-> | ->]; unfold Z_BUF_ERROR, Z_MEM_ERROR; vw_s32_const.
Qed.

 
 

Section VacRun.
  

  Hypothesis CB : forall g ext flush, VWW.gz_wokwc g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a ->
       0 <= gz_avail_in g < 2 ^ 31 /\ gz_avail_in g <= GzWrite_m.zlen ext /\ GzWrite_m.byte_list ext) ->
    ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
    VWF.gz_runL 1 1 ZHooksD.G0
      (fun hk => GzWrite_m.gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (gz_blks g)
      (fun r kept => VWW.wrelc g (fst r) kept /\ (VWW.gz_wokw g -> VWW.wrel g (fst r) kept)
                     /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                     /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 -> exists q1, gz_next_in (snd (fst r)) = GpBuf q1)
                     /\ gz_size (snd (fst r)) = gz_size g
                     /\ (gz_pos (snd (fst r)) = gz_pos g /\ gz_skip (snd (fst r)) = gz_skip g
                         /\ gz_have (snd (fst r)) = gz_have g)).

  

  Definition vw_post (g : gzst) (p : Z * gzst) (kept : list N) : Prop :=
    Permutation (gz_blks (snd p)) kept /\ VWW.gz_wokwc (snd p) /\ gz_self (snd p) = gz_self g
    /\ gz_avail_in (snd p) <= gz_avail_in g /\ (fst p = 0 \/ fst p = 1)
    /\ (fst p = 0 -> (forall a, gz_next_in (snd p) = GpAt a -> a = 0 /\ gz_avail_in (snd p) = 0)
                     /\ (forall q, gz_next_in (snd p) = GpBuf q -> 0 < gz_avail_in (snd p) ->
                           q + gz_avail_in (snd p) <= gz_size (snd p)))
    /\ (fst p = 1 -> gz_next_in (snd p) = GpBuf 0 /\ gz_size (snd p) < gz_avail_in (snd p))
    /\ gz_size (snd p) = gz_size g
    /\ (gz_s32 (gz_err g) -> gz_s32 (gz_err (snd p)))
    /\ (gz_pos (snd p) = gz_pos g /\ gz_skip (snd p) = gz_skip g /\ gz_have (snd p) = gz_have g).

  Lemma vw_vacate_runL : forall g, VWW.gz_wokwc g -> gz_size g <> 0 ->
    (forall a, gz_next_in g = GpAt a -> a = 0 /\ gz_avail_in g = 0) ->
    VWF.gz_runL 1 1 ZHooksD.G0 (fun hk => vacate_x hk g) (gz_blks g) (vw_post g).
  Proof using CB.
    intros g W S0 NUL. unfold vacate_x.
    destruct (gz_next_in g) as [q | a] eqn:HNX; cbv beta iota.
    - destruct (Z.leb_spec (q + gz_avail_in g) (gz_size g)) as [ROOM | NOROOM]; cbv beta iota.
      + apply VWF.gz_runL_ret; [lia | lia |]. unfold vw_post. cbn [fst snd].
        split; [apply Permutation_refl |]. split; [exact W |]. split; [reflexivity |]. split; [lia |].
        split; [left; reflexivity |].
        split; [| split; [intros H; discriminate H | split; [reflexivity | split; [intros H; exact H | split; [reflexivity | split; reflexivity]]]]].
        intros _. split.
        * intros a' E. exfalso. congruence.
        * intros q' E _. assert (q' = q) by congruence. subst q'. exact ROOM.
      + eapply (VWF.gz_runL_weaken (1 + 0) (1 + 0) 1 1); [lia | lia | intros p k H; exact H |].
        apply (VWF.gz_runL_bind 1 1 0 0) with
          (R1 := fun r kept => VWW.wrelc g (fst r) kept /\ (VWW.gz_wokw g -> VWW.wrel g (fst r) kept)
                               /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                               /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 ->
                                     exists q1, gz_next_in (snd (fst r)) = GpBuf q1)
                               /\ gz_size (snd (fst r)) = gz_size g
                               /\ (gz_pos (snd (fst r)) = gz_pos g /\ gz_skip (snd (fst r)) = gz_skip g
                                   /\ gz_have (snd (fst r)) = gz_have g)); [lia | |].
        { apply CB; [exact W | lia | exact S0 | |].
          - intros a' E. exfalso. congruence.
          - intros _. reflexivity. }
        intros [[r g1] e] kept (WRC & _ & HAV & HGP & HSZ & HPSH). cbn [fst snd] in WRC, HAV, HGP, HSZ, HPSH.
        destruct WRC as (W1 & P1 & S1 & E1c). cbn [fst snd] in W1, P1, S1, E1c.
        destruct (HGP q ltac:(first [exact HNX | congruence]) S0) as (q1 & HNX1).
        pose proof W1 as W1c.
        destruct W1c as [[HM1 [Wa [Wb [Wc [Wd [We [Wf [Wg [S01 S11]]]]]]]]] WX1].
        cbv beta iota zeta.
        destruct (Z.eqb_spec (gz_avail_in g1) 0) as [A1 | A1]; cbv beta iota.
        * apply VWF.gz_runL_ret; [lia | lia |]. unfold vw_post. cbn [fst snd].
          split; [exact P1 |]. split; [exact (vw_wokwc_avail0 g1 W1 A1) |]. split; [exact S1 |].
          split; [exact HAV |]. split; [left; reflexivity |].
          split; [| split; [intros H; discriminate H | split; [exact HSZ | split; [exact E1c | exact HPSH]]]].
          intros _. split.
          -- intros a' E. change (gz_next_in (gz_set_next_in (GpBuf 0) g1)) with (GpBuf 0) in E. discriminate E.
          -- intros q' _ Hp. change (gz_avail_in (gz_set_next_in (GpBuf 0) g1)) with (gz_avail_in g1) in Hp. lia.
        * assert (SZ1 : gz_size g1 <> 0) by (intros E; destruct (S01 E) as (_ & _ & _ & AV0); exact (A1 AV0)).
          destruct (S11 SZ1) as (E1 & (b & bs & Hin & Hl & Hb) & E3 & E4 & E5).
          assert (QB : 0 <= q1 /\ q1 + gz_avail_in g1 <= 2 * gz_want g1 /\ 0 < gz_avail_in g1).
          { destruct E3 as [(a' & E) | [(A0 & _) | (q' & E & Q0 & AV & QA)]].
            - exfalso. congruence.
            - exfalso. exact (A1 A0).
            - assert (q' = q1) by congruence. subst q'. lia. }
          destruct QB as (Q10 & QA1 & AP1).
          unfold gzv_inb, gzv_set_inb. rewrite Hin, HNX1. cbv beta iota.
          set (moved := firstn (Z.to_nat (gz_avail_in g1)) (skipn (Z.to_nat q1) bs)).
          set (s' := moved ++ skipn (length moved) bs).
          assert (LM : length moved = Z.to_nat (gz_avail_in g1)).
          { unfold moved. rewrite length_firstn, length_skipn. unfold GzWrite_m.zlen in Hl. lia. }
          assert (LS' : length s' = length bs).
          { unfold s'. rewrite length_app, length_skipn, LM. unfold GzWrite_m.zlen in Hl. lia. }
          assert (BLS' : GzWrite_m.byte_list s').
          { unfold GzWrite_m.byte_list, s', moved. apply Forall_app. split.
            - apply vw_forall_firstn. apply vw_forall_skipn. exact Hb.
            - apply vw_forall_skipn. exact Hb. }
          assert (EB : gz_blks (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1)) = gz_blks g1).
          { unfold gz_blks. cbn [gz_set_next_in gz_set_in]. rewrite Hin. reflexivity. }
          apply VWF.gz_runL_ret; [lia | lia |]. unfold vw_post. cbn [fst snd].
          split; [rewrite EB; exact P1 |].
          split; [exact (vw_wokwc_move g1 b bs q1 s' W1 SZ1 Hin HNX1 ltac:(lia) Q10 QA1 LS' BLS') |].
          split; [exact S1 |]. split; [exact HAV |].
          split; [destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)); [right | left]; reflexivity |].
          split.
          -- destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [L | L]; intros Hv;
               [exfalso; cbv iota in Hv; discriminate Hv |].
             split.
             ++ intros a' E. change (gz_next_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (GpBuf 0) in E.
                discriminate E.
             ++ intros q' E _. change (gz_next_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (GpBuf 0) in E.
                injection E as <-.
                change (gz_avail_in (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (gz_avail_in g1).
                change (gz_size (gz_set_next_in (GpBuf 0) (gz_set_in (Some (b, s')) g1))) with (gz_size g1). lia.
          -- split.
             ++ destruct (Z.ltb_spec (gz_size g1) (gz_avail_in g1)) as [L | L]; intros Hv;
                  [| exfalso; cbv iota in Hv; discriminate Hv].
                split; [reflexivity | exact L].
             ++ split; [exact HSZ | split; [exact E1c | exact HPSH]].
    - apply VWF.gz_runL_ret; [lia | lia |]. unfold vw_post. cbn [fst snd].
      destruct (NUL a ltac:(first [exact HNX | reflexivity])) as [Ea A0].
      split; [apply Permutation_refl |]. split; [exact W |]. split; [reflexivity |]. split; [lia |].
      split; [left; reflexivity |].
      split; [| split; [intros H; discriminate H | split; [reflexivity | split; [intros H; exact H | split; [reflexivity | split; reflexivity]]]]].
      intros _. split.
      + intros a' E. split; [congruence | exact A0].
      + intros q' E _. exfalso. congruence.
  Qed.

  

  Lemma vw_tail_runL : forall g r q,
    VWW.gz_wokwc g -> gz_size g <> 0 -> gz_next_in g = GpBuf q -> 0 <= q -> 0 <= gz_avail_in g -> 0 < r ->
    r < gz_size g -> q + gz_avail_in g <= gz_size g -> q + gz_avail_in g + r <= 2 * gz_want g ->
    VWF.gz_runL 2 2 ZHooksD.G0 (fun hk => gzv_tail hk g r) (gz_blks g)
      (fun p kept => VWW.wrel g p kept /\ gz_skip (snd p) = gz_skip g /\ gz_have (snd p) = gz_have g
                     /\ (gz_pos (snd p) = SysState.s64 (gz_pos g + r) \/ gz_pos (snd p) = SysState.s64 (gz_pos g))).
  Proof using CB.
    intros g r q W S0 HNX Q0 A0 R0 RS QS QA. unfold gzv_tail. cbv zeta.
    assert (W2 : 2 * gz_want g <= 8388640) by (destruct W as [(_ & _ & W2 & _) _]; exact W2).
    assert (M32 : SysState.m32 (gz_avail_in g + r) = gz_avail_in g + r).
    { unfold SysState.m32. apply Z.mod_small. lia. }
    eapply (VWF.gz_runL_weaken (1 + 1) (1 + 1) 2 2); [lia | lia | intros p k H; exact H |].
    apply (VWF.gz_runL_bind 1 1 1 1)
      with (R1 := vw_post (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)));
      [lia | |].
    - change (gz_blks g) with
        (gz_blks (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g))).
      apply vw_vacate_runL.
      + rewrite M32. exact (vw_wokwc_setavail g q (gz_avail_in g + r) _ W S0 HNX Q0 ltac:(lia) ltac:(lia)).
      + exact S0.
      + intros a E. exfalso. change (gz_next_in (gz_set_pos (SysState.s64 (gz_pos g + r))
                                     (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g))) with (gz_next_in g) in E.
        congruence.
    - intros [v g2] kept (P2 & W2' & SF2 & AV2 & V01 & V0 & V1 & SZ2 & E2 & PO2 & SK2 & HV2). cbn [fst snd] in *.
      change (gz_pos (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (SysState.s64 (gz_pos g + r)) in PO2.
      change (gz_skip (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_skip g) in SK2.
      change (gz_have (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_have g) in HV2.
      change (gz_self (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_self g) in SF2.
      change (gz_avail_in (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (SysState.m32 (gz_avail_in g + r)) in AV2. rewrite M32 in AV2.
      change (gz_size (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_size g) in SZ2.
      change (gz_err (gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g)))
        with (gz_err g) in E2.
      cbv beta iota zeta.
      destruct (Z.eqb_spec v 1) as [Ev | Ev].
      + destruct (V1 Ev) as (NX2 & SL2).
        assert (SZ2' : gz_size g2 <> 0) by lia.
        assert (WS2 : gz_size g2 = gz_want g2) by exact (vw_wokwc_size g2 W2' SZ2').
        assert (AV3 : SysState.m32 (gz_avail_in g2 - r) = gz_avail_in g2 - r).
        { unfold SysState.m32. apply Z.mod_small. lia. }
        assert (WW3 : VWW.gz_wokw (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2))).
        { apply vw_wokwc_strict.
          - rewrite AV3. exact (vw_wokwc_setavail g2 0 (gz_avail_in g2 - r) _ W2' SZ2' NX2 ltac:(lia) ltac:(lia) ltac:(lia)).
          - intros _. split.
            + intros a E. exfalso.
              change (gz_next_in (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (gz_next_in g2) in E. congruence.
            + intros q' E _.
              change (gz_next_in (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (gz_next_in g2) in E. rewrite NX2 in E. injection E as <-.
              change (gz_avail_in (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (SysState.m32 (gz_avail_in g2 - r)).
              change (gz_size (gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)))
                with (gz_size g2).
              rewrite AV3. lia. }
        set (g3 := gz_set_pos (SysState.s64 (gz_pos g2 - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g2 - r)) g2)) in *.
        assert (BL3 : gz_blks g3 = gz_blks g2) by reflexivity.
        assert (SF3 : gz_self g3 = gz_self g2) by reflexivity.
        assert (ER3 : gz_err g3 = gz_err g2) by reflexivity.
        assert (PO3 : gz_pos g3 = SysState.s64 (gz_pos g)).
        { change (gz_pos g3) with (SysState.s64 (gz_pos g2 - r)). rewrite PO2. apply vw_s64_undo. }
        assert (SK3 : gz_skip g3 = gz_skip g) by exact SK2.
        assert (HV3 : gz_have g3 = gz_have g) by exact HV2.
        destruct (negb (gz_again g3 =? 0)).
        * rewrite <- BL3 in P2.
          apply (VWF.gz_runL_perm 1 1 ZHooksD.G0 _ (gz_blks g3) kept); [exact P2 | |].
          { intros a k k' Pk ((Hw & Hp & Hs & He) & X). split; [| exact X].
            split; [exact Hw|]. split; [eapply perm_trans; [exact Hp | exact Pk]|].
            split; [exact Hs | exact He]. }
          eapply (VWF.gz_runL_weaken 1 1 1 1); [lia | lia | | apply vw_stall_runL].
          -- intros p k (Hp & Hw & Hs & He & PO & SK & HV).
             split; [| split; [rewrite SK; exact SK3 | split; [rewrite HV; exact HV3 | right; rewrite PO; exact PO3]]].
             unfold VWW.wrel. split; [exact (Hw WW3)|]. split; [exact Hp|].
             split; [rewrite Hs, SF3, SF2; reflexivity | intros _; exact He].
          -- destruct WW3 as (_ & HX & _). exact HX.
          -- destruct WW3 as (_ & _ & _ & HPO). exact HPO.
        * apply VWF.gz_runL_ret; [lia | lia |]. unfold VWW.wrel. cbn [snd].
          split; [| split; [exact SK3 | split; [exact HV3 | right; exact PO3]]].
          split; [exact WW3|]. split; [rewrite BL3; exact P2|]. split; [rewrite SF3, SF2; reflexivity|].
          intros Hs. rewrite ER3. exact (E2 Hs).
      + assert (V0' : v = 0) by (destruct V01 as [H | H]; [exact H | exfalso; exact (Ev H)]).
        destruct (V0 V0') as (NUL2 & BND2).
        assert (WW2 : VWW.gz_wokw g2) by (apply vw_wokwc_strict; [exact W2' | intros _; split; [exact NUL2 | exact BND2]]).
        destruct (negb (gz_err g2 =? Z_OK) && (gz_again g2 =? 0));
          (apply VWF.gz_runL_ret; [lia | lia |]); unfold VWW.wrel; cbn [snd];
          (split; [split; [exact WW2 | split; [exact P2 | split; [rewrite SF2; reflexivity | intros Hs; exact (E2 Hs)]]]
                  | split; [exact SK2 | split; [exact HV2 | left; exact PO2]]]).
  Qed.
End VacRun.
