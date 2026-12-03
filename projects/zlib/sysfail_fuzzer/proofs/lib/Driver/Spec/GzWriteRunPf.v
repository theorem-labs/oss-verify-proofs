(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate DeflateState DeflateLz Api14 DeflateHdrpDef GzHeader DeflInitLib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS GzRunS GzRunFacts GzPathS GzWriteRun GzErrorRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzSizeInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflInvInit DeflateInv.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
#[local] Abbreviation SMG A := (ZIface.SM ZHooksS.zgS A).

Lemma gz_runL_bind00 : forall {A B} garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  GzRunFacts.gz_runL 0 0 garb m own R1 -> (forall a kept, R1 a kept -> GzRunFacts.gz_runL 0 0 garb (k a) kept R) ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof. intros A B garb m k own R1 R H1 H2. exact (GzRunFacts.gz_runL_bind 0 0 0 0 garb m k own R1 R (Z.le_refl 0) H1 H2). Qed.

Lemma gz_runL_try_free : forall garb (o : option N) rest,
  GzRunFacts.gz_runL 0 0 garb (fun hk => Deflate.try_free (ZHooksS.gh_z hk) o) (gz_oblk o ++ rest)
    (fun _ kept => kept = rest).
Proof.
  intros garb [b|] rest; cbn [Deflate.try_free gz_oblk app].
  - apply GzRunFacts.gz_runL_zfree; [left; reflexivity|]. cbn [GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
  - apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity].
Qed.

Lemma perm4 : forall (a b c d : list N), Permutation (a ++ b ++ c ++ d) (d ++ c ++ b ++ a).
Proof.
  intros a b c d.
  eapply perm_trans; [apply Permutation_app_comm|]. rewrite <- !app_assoc.
  rewrite !app_assoc. apply Permutation_app_tail. rewrite <- !app_assoc.
  eapply perm_trans; [apply Permutation_app_comm|]. rewrite <- !app_assoc.
  rewrite !app_assoc. apply Permutation_app_tail. apply Permutation_app_comm.
Qed.

Theorem def_end_run_ok : GzWriteRun.def_end_run_stmt.
Proof.
  unfold GzWriteRun.def_end_run_stmt. intros garb z ds DSC.
  unfold Deflate.deflateEnd_m. rewrite DSC. cbv beta iota.
  apply (GzRunFacts.gz_runL_perm 0 0 garb _
           (gz_oblk (DeflateState.ds_pending_buf_blk ds) ++ gz_oblk (DeflateState.ds_head_blk ds)
            ++ gz_oblk (DeflateState.ds_prev_blk ds) ++ gz_oblk (DeflateState.ds_window_blk ds)
            ++ [DeflateState.ds_self_blk ds])).
  - unfold gz_def_blks. apply Permutation_sym.
    eapply perm_trans; [apply Permutation_cons_append|]. rewrite <- !app_assoc.
    rewrite !app_assoc. apply Permutation_app_tail. rewrite <- !app_assoc. apply perm4.
  - intros _ k k' P E. subst k. apply Permutation_nil. exact P.
  - eapply gz_runL_bind00 with (R1 := fun _ kept => kept = []);
      [|intros a kept E; subst kept; apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity]].
    unfold Deflate.deflateEnd_core. cbv zeta.
    eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
    eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
    eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
    eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
    eapply gz_runL_bind00.
    + apply (GzRunFacts.gz_runL_zfree garb (DeflateState.ds_self_blk ds) [DeflateState.ds_self_blk ds]
               (fun _ kept => kept = [])); [left; reflexivity|].
      cbn [GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
    + intros ? kept E; cbv beta in E; subst kept. apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity].
Qed.

Lemma gz_runL_bindN : forall {A B} n1 j1 n2 j2 n j garb (m : GH -> SMG A) (k : A -> GH -> SMG B) own R1 R,
  n1 + n2 <= n -> j1 + j2 <= j -> 0 <= j2 ->
  GzRunFacts.gz_runL n1 j1 garb m own R1 -> (forall a kept, R1 a kept -> GzRunFacts.gz_runL n2 j2 garb (k a) kept R) ->
  GzRunFacts.gz_runL n j garb (fun hk => ZIface.sbind (m hk) (fun a => k a hk)) own R.
Proof.
  intros A B n1 j1 n2 j2 n j garb m k own R1 R Hn Hj J2 H1 H2.
  eapply GzRunFacts.gz_runL_weaken; [exact Hn | exact Hj | intros a kp HR; exact HR |].
  exact (GzRunFacts.gz_runL_bind n1 j1 n2 j2 garb m k own R1 R J2 H1 H2).
Qed.

Lemma req_okT_of_bool : forall b r, ((1 <=? r) && (r <=? 8388640)) = true -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b r).
Proof. intros b r H. apply andb_prop in H as [H1 H2]. apply Z.leb_le in H1, H2. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT]. split; assumption. Qed.

Lemma end_core_runL : forall garb (s : DeflateState.deflate_state) ob oh op ow b0 rest,
  DeflateState.ds_pending_buf_blk s = ob -> DeflateState.ds_head_blk s = oh -> DeflateState.ds_prev_blk s = op ->
  DeflateState.ds_window_blk s = ow -> DeflateState.ds_self_blk s = b0 ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => Deflate.deflateEnd_core (ZHooksS.gh_z hk) s)
    (gz_oblk ob ++ gz_oblk oh ++ gz_oblk op ++ gz_oblk ow ++ [b0] ++ rest) (fun _ kept => kept = rest).
Proof.
  intros garb s ob oh op ow b0 rest E1 E2 E3 E4 E5. unfold Deflate.deflateEnd_core. cbv zeta.
  rewrite E1, E2, E3, E4, E5.
  eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00; [apply gz_runL_try_free|]. intros ? kept E; cbv beta in E; subst kept.
  eapply gz_runL_bind00.
  - apply (GzRunFacts.gz_runL_zfree garb b0 ([b0] ++ rest) (fun _ kept => kept = rest)); [left; reflexivity|].
    cbn [app GzRunS.gz_rem1]. rewrite N.eqb_refl. reflexivity.
  - intros ? kept E; cbv beta in E; subst kept. apply GzRunFacts.gz_runL_ret; [lia | lia | reflexivity].
Qed.

Lemma perm5 : forall (a b c d e : list N), Permutation (a ++ b ++ c ++ d ++ e) (e ++ d ++ c ++ b ++ a).
Proof.
  intros a b c d e.
  eapply perm_trans; [apply Permutation_app_comm|]. rewrite <- !app_assoc.
  rewrite !app_assoc. apply Permutation_app_tail. rewrite <- !app_assoc.
  apply (perm4 b c d e).
Qed.

Lemma perm_rev_own : forall (own : list N) b0 (ow op oh ob : list N),
  Permutation (((((own ++ [b0]) ++ ow) ++ op) ++ oh) ++ ob) (ob ++ oh ++ op ++ ow ++ [b0] ++ own).
Proof.
  intros own b0 ow op oh ob. rewrite <- !app_assoc.
  eapply perm_trans; [apply Permutation_app_comm|].
  replace (ob ++ oh ++ op ++ ow ++ [b0] ++ own) with ((ob ++ oh ++ op ++ ow ++ [b0]) ++ own)
    by (rewrite <- !app_assoc; reflexivity).
  apply Permutation_app_tail. apply (perm5 [b0] ow op oh ob).
Qed.

Lemma lm_init14_fields : forall s,
  DeflateState.ds_status (Api14.lm_init14 s) = DeflateState.ds_status s
  /\ DeflateState.ds_wrap (Api14.lm_init14 s) = DeflateState.ds_wrap s
  /\ DeflateState.ds_gzhead (Api14.lm_init14 s) = DeflateState.ds_gzhead s
  /\ gz_def_blks (Api14.lm_init14 s) = gz_def_blks s.
Proof.
  intros s. unfold Api14.lm_init14, Api14.lm_init14_c.
  destruct (DeflateLz.configuration_table (DeflateState.ds_level s)) as [[[g l] n] c].
  repeat split; reflexivity.
Qed.

Lemma resetkeep14_fields : forall s, Deflate.deflateStateCheck s = false -> DeflateState.ds_wrap s = 2 ->
  snd (Api14.deflateResetKeep14 s) = Z_OK
  /\ DeflateState.ds_status (fst (Api14.deflateResetKeep14 s)) = DeflateState.GZIP_STATE
  /\ DeflateState.ds_wrap (fst (Api14.deflateResetKeep14 s)) = 2
  /\ DeflateState.ds_gzhead (fst (Api14.deflateResetKeep14 s)) = 0
  /\ gz_def_blks (fst (Api14.deflateResetKeep14 s)) = gz_def_blks s.
Proof.
  intros s CK WR. unfold Api14.deflateResetKeep14. rewrite CK. unfold Api14.rk_prefix. cbv zeta.
  repeat split; do 3 (cbn; rewrite ?WR); reflexivity.
Qed.

Lemma reset14_fields : forall s, Deflate.deflateStateCheck s = false -> DeflateState.ds_wrap s = 2 ->
  snd (Api14.deflateReset14 s) = Z_OK
  /\ DeflateState.ds_status (fst (Api14.deflateReset14 s)) = DeflateState.GZIP_STATE
  /\ DeflateState.ds_wrap (fst (Api14.deflateReset14 s)) = 2
  /\ DeflateState.ds_gzhead (fst (Api14.deflateReset14 s)) = 0
  /\ gz_def_blks (fst (Api14.deflateReset14 s)) = gz_def_blks s.
Proof.
  intros s CK WR. pose proof (resetkeep14_fields s CK WR) as (R1 & S1 & W1 & G1 & B1).
  unfold Api14.deflateReset14. destruct (Api14.deflateResetKeep14 s) as [s1 r1]. cbn [fst snd] in *. subst r1.
  cbn [Z.eqb]. cbn [fst snd]. pose proof (lm_init14_fields s1) as (S2 & W2 & G2 & B2).
  rewrite S2, W2, G2, B2. repeat split; assumption.
Qed.

Definition dinit_rel (own : list N) (r : option DeflateState.deflate_state * ZRet) (kept : list N) : Prop :=
  match fst r with
  | Some ds => kept = own ++ gz_def_blks ds /\ zr_rc (snd r) = Z_OK /\ Deflate.deflateStateCheck ds = false
               /\ DeflateState.ds_gzhead ds = 0 /\ DeflateHdrpDef.HDRP GzHeader.gz_header_zero ds

               /\ GzDinvFacts.gz_dinv (zr_strm (snd r)) ds
  | None => Permutation kept own
  end.

Lemma k5_fail_runL : forall garb (s : DeflateState.deflate_state) (rest : list N) b0 (lw lp lh lb : list N) zr,
  gz_oblk (DeflateState.ds_pending_buf_blk s) = lb -> gz_oblk (DeflateState.ds_head_blk s) = lh ->
  gz_oblk (DeflateState.ds_prev_blk s) = lp -> gz_oblk (DeflateState.ds_window_blk s) = lw ->
  DeflateState.ds_self_blk s = b0 ->
  GzRunFacts.gz_runL 0 0 garb
    (fun hk => ZIface.sbind (Deflate.deflateEnd_core (ZHooksS.gh_z hk) s) (fun _ => ZIface.sret (None, zr)))
    (((((rest ++ [b0]) ++ lw) ++ lp) ++ lh) ++ lb) (dinit_rel rest).
Proof.
  intros garb s rest b0 lw lp lh lb zr E1 E2 E3 E4 E5. subst lb lh lp lw b0.
  eapply (gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept rest); [lia | lia | lia | |].
  - apply (GzRunFacts.gz_runL_perm 0 0 garb _
             (gz_oblk (DeflateState.ds_pending_buf_blk s) ++ gz_oblk (DeflateState.ds_head_blk s)
              ++ gz_oblk (DeflateState.ds_prev_blk s) ++ gz_oblk (DeflateState.ds_window_blk s)
              ++ [DeflateState.ds_self_blk s] ++ rest)).
    + apply Permutation_sym, perm_rev_own.
    + intros ? k k' P Hk. exact (perm_trans (Permutation_sym P) Hk).
    + eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0) (R := fun _ kept => kept = rest);
        [lia | lia | intros ? k E; subst k; apply Permutation_refl |].
      apply end_core_runL; reflexivity.
  - intros ? kept PK. apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold dinit_rel. cbn [fst]. exact PK.
Qed.

Ltac k5_tac :=
  unfold Api14.dinit14_k5;
  match goal with |- context [DeflateState.ds_window_blk ?s] =>
    let S5 := fresh "S5" in set (S5 := s);
    let xw := fresh "xw" in let EW := fresh "EW" in
    remember (DeflateState.ds_window_blk S5) as xw eqn:EW; lazy in EW; subst xw;
    let xp := fresh "xp" in let EP := fresh "EP" in
    remember (DeflateState.ds_prev_blk S5) as xp eqn:EP; lazy in EP; subst xp;
    let xh := fresh "xh" in let EH := fresh "EH" in
    remember (DeflateState.ds_head_blk S5) as xh eqn:EH; lazy in EH; subst xh;
    let xb := fresh "xb" in let EB := fresh "EB" in
    remember (DeflateState.ds_pending_buf_blk S5) as xb eqn:EB; lazy in EB; subst xb
  end; cbv beta iota zeta.

Lemma init_dinv_of_reset : forall (gw gp gh gb : Z -> Z) (b0 bw bp bh bb : blk) (zc : ZCall) (level strategy : Z)
    (s' : DeflateState.deflate_state) (rc : Z),
    Deflate.di_bad level 8 31 8 strategy = false ->
    Api14.deflateReset14
      (Deflate.s_fin (Deflate.s_pb (Deflate.s_lbs (Deflate.s_hd (Deflate.s_prv (Deflate.s_win
         (Deflate.s_setup (fun _ => 0) b0 (Deflate.cs_init zc) (Deflate.di_wrap 31) (Deflate.di_wb9 31) 8)
         (Some (bw, gw))) (Some (bp, gp))) (Some (bh, gh))) 8) (Some (bb, gb))) (Deflate.di_level level) strategy 8)
    = (s', rc) ->
    GzDinvFacts.gz_dinv (zr_strm (DeflateState.zret_of_cs (DeflateState.ds_strm s') rc)) s'.
Proof.
  intros gw gp gh gb b0 bw bp bh bb zc level strategy s' rc DB ER.
  unfold Deflate.di_bad, Deflate.di_chk in DB. rewrite !Bool.orb_false_iff in DB.
  destruct DB as (_ & (((((((((_ & _) & _) & _) & _) & L0) & L9) & S0) & S4) & _)).
  apply Z.ltb_ge in L0. apply Z.ltb_ge in L9. apply Z.ltb_ge in S0. apply Z.ltb_ge in S4. unfold Z_FIXED in S4.
  assert (W2 : Deflate.di_wrap 31 = 2) by reflexivity.
  assert (WB : Deflate.di_wb9 31 = 15) by reflexivity.
  rewrite (GzDinvFacts.init_reset_eq gw gp gh gb b0 bw bp bh bb (Deflate.cs_init zc) (Deflate.di_wrap 31) (Deflate.di_wb9 31)
             (Deflate.di_level level) strategy ltac:(rewrite W2; lia)) in ER.
  injection ER as Eds Erc. subst s' rc.
  set (SLM := DeflInitLib.sLM (fun _ => 0) gw gp gh gb b0 bw bp bh bb (Deflate.cs_init zc) (Deflate.di_wrap 31)
                (Deflate.di_wb9 31) 8 (Deflate.di_level level) strategy 8).
  pose proof (DeflInitLib.sizes_LM (fun _ => 0) gw gp gh gb b0 bw bp bh bb (Deflate.cs_init zc) (Deflate.di_wrap 31)
                (Deflate.di_wb9 31) 8 (Deflate.di_level level) strategy 8) as (_ & _ & Llb & _ & _ & _ & _ & _ & Lwr & _ & Lgz & _).
  fold SLM in Llb, Lwr, Lgz.
  assert (DIL : DeflateInv.DI SLM).
  { apply DeflInvInit.DI_LM; [rewrite WB; lia | lia | lia | lia | reflexivity | rewrite W2; lia]. }
  assert (ZC : DeflateState.cs_next_in (Deflate.cs_init zc) = 0 /\ DeflateState.cs_out_rev (Deflate.cs_init zc) = [])
    by (destruct zc; split; reflexivity).
  pose proof (DeflInitLib.zret_LM (fun _ => 0) gw gp gh gb b0 bw bp bh bb (Deflate.cs_init zc) (Deflate.di_wrap 31)
                (Deflate.di_wb9 31) 8 (Deflate.di_level level) strategy 8 Z_OK (proj1 ZC) (proj2 ZC))
    as (_ & _ & _ & Zti & Zto & Zad & Zdt).
  fold SLM in Zti, Zto, Zad, Zdt.
  unfold DeflInitLib.rk_adler' in Zad. rewrite W2 in Zad, Lwr. cbn [Z.eqb] in Zad.
  destruct (GzDinvFacts.slm_new gw gp gh gb b0 bw bp bh bb (Deflate.cs_init zc) (Deflate.di_wrap 31) (Deflate.di_wb9 31)
    (Deflate.di_level level) strategy DIL) as (LZ & HZ & BK & MT).
  exact (GzDinvFacts.init_state_dinv SLM DIL Lgz Llb Lwr Zti Zto Zad Zdt LZ HZ BK MT).
Qed.

Lemma dinit14_runL : forall garb zc level strategy own,
  GzRunFacts.gz_runL 5 5 garb (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level 8 31 8 strategy) own
    (dinit_rel own).
Proof.
  intros garb zc level strategy own. unfold Api14.deflateInit2_14_m.
  match goal with |- context [if ?c then _ else _] => destruct c eqn:DB end.
  { apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold dinit_rel. cbn [fst]. apply Permutation_refl. }
  unfold Api14.dinit14_body.
  eapply (gz_runL_bindN 1 1 4 4) with (R1 := fun r kept => kept = own ++ gz_oblk (option_map fst r)); [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_zalloc;
      [intros b; apply req_okT_of_bool; vm_compute; reflexivity | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity
      | intros t; reflexivity]. }
  intros r0 kept E; subst kept. destruct r0 as [[b0 f0]|]; cbn [option_map gz_oblk]; cbv beta iota.
  2:{ eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0); [lia | lia | intros a k H; exact H |].
      apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold dinit_rel. cbn [fst]. rewrite app_nil_r. reflexivity. }
  unfold Api14.dinit14_k1.
  eapply (gz_runL_bindN 1 1 3 3) with (R1 := fun r kept => kept = (own ++ [b0]) ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_zalloc;
      [intros b; apply req_okT_of_bool; vm_compute; reflexivity | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity
      | intros t; reflexivity]. }
  intros rw kept E; subst kept. unfold Api14.dinit14_k2.
  eapply (gz_runL_bindN 1 1 2 2)
    with (R1 := fun r kept => kept = ((own ++ [b0]) ++ gz_oblk (option_map fst rw)) ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_zalloc;
      [intros b; rewrite DeflInitLib.s_win_w_size; apply req_okT_of_bool; vm_compute; reflexivity
      | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity | intros t; reflexivity]. }
  intros rp kept E; subst kept. unfold Api14.dinit14_k3.
  eapply (gz_runL_bindN 1 1 1 1)
    with (R1 := fun r kept => kept = (((own ++ [b0]) ++ gz_oblk (option_map fst rw)) ++ gz_oblk (option_map fst rp))
                                     ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_zalloc;
      [intros b; rewrite DeflInitLib.s_prv_hash_size, DeflInitLib.s_win_hash_size; apply req_okT_of_bool; vm_compute;
       reflexivity
      | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity | intros t; reflexivity]. }
  intros rh kept E; subst kept. unfold Api14.dinit14_k4.
  eapply (gz_runL_bindN 1 1 0 0)
    with (R1 := fun r kept => kept = ((((own ++ [b0]) ++ gz_oblk (option_map fst rw)) ++ gz_oblk (option_map fst rp))
                                      ++ gz_oblk (option_map fst rh)) ++ gz_oblk (option_map fst r));
    [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_zalloc;
      [intros b; rewrite DeflInitLib.s_lbs_lit_bufsize; apply req_okT_of_bool; vm_compute; reflexivity
      | cbn [option_map gz_oblk]; rewrite app_nil_r; reflexivity | intros t; reflexivity]. }
  intros rb kept E; subst kept.
  destruct rw as [[bw fw]|]; destruct rp as [[bp fp]|]; destruct rh as [[bh fh]|]; destruct rb as [[bb fb]|];
    cbn [option_map gz_oblk]; k5_tac.
  1: {
    match goal with |- context [Api14.deflateReset14 ?x] => set (SF := x) end.
    assert (CK : Deflate.deflateStateCheck SF = false) by reflexivity.
    assert (WR0 : DeflateState.ds_wrap SF = 2) by reflexivity.
    assert (DB0 : gz_def_blks SF = [b0; bw; bp; bh; bb]) by reflexivity.
    pose proof (reset14_fields SF CK WR0) as (RC & ST & WR & GH & DBK).
    destruct (Api14.deflateReset14 SF) as [s' rc] eqn:ER. cbn [fst snd] in RC, ST, WR, GH, DBK.
    apply GzRunFacts.gz_runL_ret; [lia | lia |]. unfold dinit_rel. cbn [fst snd].
    split; [rewrite DBK, DB0; rewrite <- !app_assoc; reflexivity|].
    split; [cbn; exact RC|].
    split; [unfold Deflate.deflateStateCheck; rewrite ST; reflexivity|].
    split; [exact GH|].
    split; [apply DeflateHdrpDef.HDRP_gzip; [exact ST | exact WR]|].

    unfold SF in ER. exact (init_dinv_of_reset _ _ _ _ _ _ _ _ _ zc level strategy s' rc DB ER). }

  all: apply k5_fail_runL; reflexivity.
Qed.

Lemma def_end_framed : forall garb z (ds : DeflateState.deflate_state) extra, Deflate.deflateStateCheck ds = false ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => Deflate.deflateEnd_m (ZHooksS.gh_z hk) ds (mkZCall [] 0 z))
    (gz_def_blks ds ++ extra) (fun _ kept => Permutation kept extra).
Proof.
  intros garb z ds extra DSC. unfold Deflate.deflateEnd_m. rewrite DSC. cbv beta iota.
  eapply (gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept extra); [lia | lia | lia | |].
  - apply (GzRunFacts.gz_runL_perm 0 0 garb _
             (gz_oblk (DeflateState.ds_pending_buf_blk ds) ++ gz_oblk (DeflateState.ds_head_blk ds)
              ++ gz_oblk (DeflateState.ds_prev_blk ds) ++ gz_oblk (DeflateState.ds_window_blk ds)
              ++ [DeflateState.ds_self_blk ds] ++ extra)).
    + unfold gz_def_blks.
      replace (gz_oblk (DeflateState.ds_pending_buf_blk ds) ++ gz_oblk (DeflateState.ds_head_blk ds)
               ++ gz_oblk (DeflateState.ds_prev_blk ds) ++ gz_oblk (DeflateState.ds_window_blk ds)
               ++ [DeflateState.ds_self_blk ds] ++ extra)
        with ((gz_oblk (DeflateState.ds_pending_buf_blk ds) ++ gz_oblk (DeflateState.ds_head_blk ds)
               ++ gz_oblk (DeflateState.ds_prev_blk ds) ++ gz_oblk (DeflateState.ds_window_blk ds)
               ++ [DeflateState.ds_self_blk ds]) ++ extra) by (rewrite <- !app_assoc; reflexivity).
      apply Permutation_app_tail. exact (perm5 _ _ _ _ [DeflateState.ds_self_blk ds]).
    + intros ? k k' P Hk. exact (perm_trans (Permutation_sym P) Hk).
    + eapply GzRunFacts.gz_runL_weaken with (n := 0) (j := 0) (R := fun _ kept => kept = extra);
        [lia | lia | intros ? k E; subst k; apply Permutation_refl |].
      apply end_core_runL; reflexivity.
  - intros ? kept PK. apply GzRunFacts.gz_runL_ret; [lia | lia | exact PK].
Qed.

Lemma byte_list_fresh : forall f n, byte_list (fresh_bytes f n).
Proof.
  intros f n. unfold byte_list, fresh_bytes. apply Forall_forall. intros x Hx.
  apply in_map_iff in Hx as (i & <- & _). unfold init_u8, wrap8.
  change 255 with (Z.ones 8). rewrite Z.land_ones by lia.
  match goal with |- context [?a mod ?b] => pose proof (Z.mod_pos_bound a b) end. lia.
Qed.

Lemma zlen_fresh : forall f n, 0 <= n -> zlen (fresh_bytes f n) = n.
Proof. intros f n H. unfold zlen, fresh_bytes. rewrite length_map, length_seq. lia. Qed.

Lemma land_2want : forall w, 2 <= w -> 2 * w <= 8388640 -> Z.land (2 * w) UINT_MAX = 2 * w.
Proof.
  intros w H1 H2. unfold UINT_MAX. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

Lemma land_want : forall w, 2 <= w -> 2 * w <= 8388640 -> Z.land w UINT_MAX = w.
Proof.
  intros w H1 H2. unfold UINT_MAX. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia.
  apply Z.mod_small. lia.
Qed.

Lemma gz_error_mem_runL : forall garb g msg own,
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg) ->
  Permutation (gz_blks g) own ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => GzErrorS.gz_error_h hk g Z_MEM_ERROR msg) own
    (fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_MEM_ERROR msg None).
Proof.
  intros garb g msg own HA P. unfold GzErrorS.gz_error_h.
  eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0) 0 0); [lia | lia | intros a k H; exact H |].
  apply (GzRunFacts.gz_runL_bind 0 0 0 0)
    with (R1 := fun _ kept => Permutation (GzErrorRun.gz_blks_nomsg g) kept); [lia | |].
  - unfold GzErrorS.gz_msg_free_h, gz_msg_freed. pose proof (GzErrorRun.gz_blks_msg g) as PM.
    destruct (gz_msg g) as [|b s] eqn:EM; cbv beta iota.
    + cbn [GzErrorRun.msgblk app] in PM. apply GzRunFacts.gz_runL_ret; [lia | lia |].
      eapply perm_trans; [apply Permutation_sym; exact PM | exact P].
    + destruct (gz_err g =? Z_MEM_ERROR) eqn:EE.
      * apply Z.eqb_eq in EE. pose proof (HA EE) as X. discriminate X.
      * cbn [GzErrorRun.msgblk app] in PM.
        assert (P2 : Permutation own (b :: GzErrorRun.gz_blks_nomsg g))
          by (eapply perm_trans; [apply Permutation_sym; exact P | exact PM]).
        apply GzRunFacts.gz_runL_free.
        -- eapply Permutation_in; [apply Permutation_sym; exact P2 | left; reflexivity].
        -- pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P2) as P3. cbn [GzRunS.gz_rem1] in P3.
           rewrite N.eqb_refl in P3. apply Permutation_sym. exact P3.
  - intros [] kept PK. destruct msg as [s|]; [rewrite Z.eqb_refl|];
      (apply GzRunFacts.gz_runL_ret; [lia | lia |]); split; try reflexivity;
      cbn [gz_error_m]; try rewrite Z.eqb_refl;
      (eapply perm_trans; [apply GzErrorRun.blks_errmsg | exact PK]).
Qed.

Lemma blks_set_in : forall g b bs, gz_in g = None ->
  Permutation (gz_blks (gz_set_in (Some (b, bs)) g)) (gz_blks g ++ [b]).
Proof.
  intros g b bs H. destruct g; cbn in H; subst. unfold gz_blks, gz_set_in. cbn.
  do 2 apply perm_skip. apply Permutation_cons_append.
Qed.

Lemma blks_set_out : forall g b bs, gz_out g = None ->
  Permutation (gz_blks (gz_set_out (Some (b, bs)) g)) (gz_blks g ++ [b]).
Proof.
  intros g b bs H. destruct g; cbn in H; subst. unfold gz_blks, gz_set_out. cbn.
  do 2 apply perm_skip. rewrite <- !app_assoc. apply Permutation_app_head. cbn. rewrite app_assoc.
  apply Permutation_cons_append.
Qed.

Lemma blks_set_strm : forall g z ds, gz_strm g = GzNoStrm ->
  Permutation (gz_blks (gz_set_strm (GzDef z ds) g)) (gz_blks g ++ gz_def_blks ds).
Proof.
  intros g z ds H. destruct g; cbn in H; subst. unfold gz_blks, gz_set_strm. cbn.
  rewrite ?app_nil_r, <- ?app_assoc. apply Permutation_refl.
Qed.

Lemma free_perm_runL : forall garb b own rest R,
  Permutation own (b :: rest) -> (forall k, Permutation k rest -> R tt k) ->
  GzRunFacts.gz_runL 0 0 garb (fun hk => ZHooksS.gh_free hk b) own R.
Proof.
  intros garb b own rest R P HR. apply GzRunFacts.gz_runL_free.
  - eapply Permutation_in; [apply Permutation_sym; exact P | left; reflexivity].
  - apply HR. pose proof (GzRunFacts.gz_rem1_perm_cong b _ _ P) as P3. cbn [GzRunS.gz_rem1] in P3.
    rewrite N.eqb_refl in P3. exact P3.
Qed.

Lemma init_fail_tail : forall n j garb g own,
  0 <= n -> 0 <= j -> GzWriteRun.gz_wokw g -> Permutation (gz_blks g) own ->
  GzRunFacts.gz_runL n j garb
    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g Z_MEM_ERROR (Some MSG_OOM)) (fun g1 => ZIface.sret (-1, g1)))
    own (GzWriteRun.wrel g).
Proof.
  intros n j garb g own N0 J0 WW P.
  eapply (GzRunFacts.gz_runL_weaken (0 + 0) (0 + 0)); [lia | lia | intros a k H; exact H |].
  apply (GzRunFacts.gz_runL_bind 0 0 0 0)
    with (R1 := fun g1 kept => Permutation (gz_blks g1) kept /\ g1 = gz_error_m g Z_MEM_ERROR (Some MSG_OOM) None);
    [lia | apply gz_error_mem_runL; [exact (proj1 (proj2 WW)) | exact P] |].
  intros g1 kept [P1 E1]. subst g1. apply GzRunFacts.gz_runL_ret; [lia | lia |].
  unfold GzWriteRun.wrel. cbn [snd]. split; [apply GzErrorRun.gz_error_m_wokw; exact WW|].
  split; [exact P1 | split; [reflexivity|]]. intros _.
  unfold gz_s32. change (gz_err (gz_error_m g Z_MEM_ERROR (Some MSG_OOM) None)) with ZIface.Z_MEM_ERROR.
  unfold ZIface.Z_MEM_ERROR. lia.
Qed.

Lemma gz_runL_wit_t : forall {A} n j garb (m : GH -> SMG A) own R, GzRunFacts.gz_runL n j garb m own R ->
  GzRunFacts.gz_runL n j garb m own (fun a kept => R a kept /\ exists gh gh', m (ZHooksS.hooksS garb) gh = Prog.MRet (a, gh')).
Proof.
  intros A n j garb m own R H gh SW.
  destruct (H gh SW) as (a & gh' & es & E & L & S & C & EV & T & N & Q & P & SW' & R0).
  exists a, gh', es. split; [exact E|]. split; [exact L|]. split; [exact S|]. split; [exact C|]. split; [exact EV|].
  split; [exact T|]. split; [exact N|]. split; [exact Q|]. split; [exact P|]. split; [exact SW'|].
  split; [exact R0 | exists gh, gh'; exact E].
Qed.

Lemma gz_init_runL : forall g, GzWriteRun.gz_wokw g -> gz_size g = 0 ->
  GzRunFacts.gz_runL 7 7 ZHooksD.G0 (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) (gz_blks g)
    (GzWriteRun.wrel g).
Proof.
  intros g WW SZ. pose proof WW as (WK & WX). pose proof WK as (MD & W2 & W8 & DR & SK & AG & RS & FN & Z0 & ZN).
  destruct (Z0 SZ) as (IN0 & OUT0 & STR0 & AV0). pose proof WX as (XA & XB & XC).
  unfold gz_init_m. cbv zeta. rewrite (land_2want (gz_want g)), (land_want (gz_want g)) by lia.
  eapply (gz_runL_bindN 1 1 6 6)
    with (R1 := fun ri kept => match ri with None => kept = gz_blks g
                                | Some (bi, _) => kept = gz_blks g ++ [bi] end); [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_malloc; [intros b; apply req_okT_of_bool; apply andb_true_intro;
      split; apply Z.leb_le; lia | reflexivity | intros t; reflexivity]. }
  intros [[bi fi]|] kept HK; subst kept.
  2: { apply init_fail_tail; [lia | lia | exact WW | apply Permutation_refl]. }
  destruct (gz_direct g =? 0) eqn:D0; cbn [negb].
  2: {
    apply Z.eqb_neq in D0. apply GzRunFacts.gz_runL_ret; [lia | lia |].
    unfold GzWriteRun.wrel. cbn [snd]. split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
    - split; [|split].
      + unfold gz_wok. cbn -[zlen fresh_bytes byte_list].
        split; [exact MD|]. split; [lia|]. split; [lia|]. split; [exact DR|]. split; [exact SK|].
        split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
        split; [intros H; lia|]. intros _. split; [reflexivity|].
        split; [exists bi, (fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                split; [apply zlen_fresh; lia | apply byte_list_fresh]|].
        split; [left; split; [exact AV0 | left; reflexivity]|].
        split; [intros _; split; [exact OUT0 | exact STR0]|]. intros H; lia.
      + exact XA.
      + split; [cbn; rewrite STR0; intros z ds H; discriminate H | exact XC].
    - eapply perm_trans; [| apply Permutation_refl].
      exact (blks_set_in g bi _ IN0). }

  apply Z.eqb_eq in D0.
  eapply (gz_runL_bindN 1 1 5 5)
    with (R1 := fun ro kept => match ro with None => kept = gz_blks g ++ [bi]
                                | Some (bo, _) => kept = (gz_blks g ++ [bi]) ++ [bo] end); [lia | lia | lia | |].
  { apply GzRunFacts.gz_runL_malloc; [intros b; apply req_okT_of_bool; apply andb_true_intro;
      split; apply Z.leb_le; lia | reflexivity | intros t; reflexivity]. }
  intros [[bo fo]|] kept HK; subst kept.
  2: {
    eapply (gz_runL_bindN 0 0 5 5) with (R1 := fun _ kept => Permutation kept (gz_blks g));
      [lia | lia | lia | |].
    - eapply free_perm_runL; [apply Permutation_sym, Permutation_cons_append | intros k Pk; exact Pk].
    - intros [] kept Pk. apply init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact Pk]. }
  eapply (gz_runL_bindN 5 5 0 0)
    ; [lia | lia | lia | apply gz_runL_wit_t, dinit14_runL |].
  intros [od zr] kept (DRL & gh0 & gh1 & EQI). unfold dinit_rel in DRL. cbn [fst snd] in DRL.
  cbv beta in EQI.
  destruct od as [ds|].
  - destruct DRL as (-> & RC & CK & GH & HD & DV).
    apply GzSizeInv.deflateInit2_14_wcfg in EQI. unfold GzSizeInv.gz_wcfg in EQI. injection EQI as EWi ELi. rewrite RC, Z.eqb_refl.
    apply GzRunFacts.gz_runL_ret; [lia | lia |].
    unfold GzWriteRun.wrel. cbn [snd]. split; [|split; [| split; [reflexivity | intros ES; change (gz_s32 (gz_err g)); exact ES]]].
    + split; [|split].
      * unfold gz_wok. cbn -[zlen fresh_bytes byte_list].
        split; [exact MD|]. split; [lia|]. split; [lia|]. split; [exact DR|]. split; [exact SK|].
        split; [exact AG|]. split; [exact RS|]. split; [exact FN|].
        split; [intros H; lia|]. intros _. split; [reflexivity|].
        split; [exists bi, (fresh_bytes fi (2 * gz_want g)); split; [reflexivity|];
                split; [apply zlen_fresh; lia | apply byte_list_fresh]|].
        split; [left; split; [exact AV0 | left; reflexivity]|].
        split; [intros H; lia|]. intros _.
        exists bo, (fresh_bytes fo (gz_want g)), (zr_strm zr), ds, 0.
        split; [reflexivity|]. split; [apply zlen_fresh; lia|]. split; [apply byte_list_fresh|].
        split; [reflexivity|]. split; [exact GH|]. split; [exact EWi|]. split; [exact ELi|]. split; [exact HD|].
        split; [reflexivity|].
        split; [lia|]. split; [lia|]. split; [lia | lia].
      * exact XA.
      * split; [cbn; intros z' ds' H; injection H as <- <-; split; [exact CK | exact DV] | exact XC].
    + change (gz_blks (gz_set_strm (GzDef (zr_strm zr) ds) (gz_set_out (Some (bo, fresh_bytes fo (gz_want g)))
               (gz_set_in (Some (bi, fresh_bytes fi (2 * gz_want g))) g))))
        with (gz_blks (gz_set_next 0 (gz_set_next_out (GpBuf 0) (gz_set_avail_out (gz_want g) (gz_set_size (gz_want g)
               (gz_set_next_in (GpAt 0) (gz_set_strm (GzDef (zr_strm zr) ds) (gz_set_out (Some (bo, fresh_bytes fo (gz_want g)))
               (gz_set_in (Some (bi, fresh_bytes fi (2 * gz_want g))) g))))))))).
      eapply perm_trans; [apply blks_set_strm; exact STR0|]. apply Permutation_app_tail.
      eapply perm_trans; [apply blks_set_out; exact OUT0|]. apply Permutation_app_tail.
      apply blks_set_in. exact IN0.
  -
    eapply (gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g ++ [bi]));
      [lia | lia | lia | |].
    + eapply free_perm_runL; [| intros k Pk; exact Pk].
      eapply perm_trans; [exact DRL | apply Permutation_sym, Permutation_cons_append].
    + intros [] kept1 P1.
      eapply (gz_runL_bindN 0 0 0 0) with (R1 := fun _ kept => Permutation kept (gz_blks g));
        [lia | lia | lia | |].
      * eapply free_perm_runL; [| intros k Pk; exact Pk].
        eapply perm_trans; [exact P1 | apply Permutation_sym, Permutation_cons_append].
      * intros [] kept2 P2. apply init_fail_tail; [lia | lia | exact WW | apply Permutation_sym; exact P2].
Qed.

Lemma gz_init_run : GzWriteRun.gz_init_run_stmt.
Proof. intros g WW SZ. apply GzRunFacts.gz_runS_of_runL. exact (gz_init_runL g WW SZ). Qed.

Ltac lfr1 :=
  lazymatch goal with
  | |- GzRunFacts.gz_lfr _ (fun _ => ZIface.sret _) => apply GzRunFacts.gz_lfr_ret
  | |- GzRunFacts.gz_lfr _ (fun hk => ZIface.sbind _ _) => apply GzRunFacts.gz_lfr_bind; [| intros ?]
  | |- GzRunFacts.gz_lfr _ (fun hk => if ?c then _ else _) => destruct c
  | |- GzRunFacts.gz_lfr _ (fun hk => match ?o with Some _ => _ | None => _ end) => destruct o
  | |- GzRunFacts.gz_lfr _ (fun hk => match ?p with (_, _) => _ end) => destruct p
  | |- GzRunFacts.gz_lfr _ (fun hk => match ?c with CoOk => _ | CoWrite _ => _ | CoCorrupt => _ end) => destruct c
  | |- GzRunFacts.gz_lfr _ (fun hk => ZHooksS.gh_malloc hk _) => apply GzRunFacts.gz_lfr_malloc
  | |- GzRunFacts.gz_lfr _ (fun hk => ZHooksS.gh_free hk _) => apply GzRunFacts.gz_lfr_free
  | |- GzRunFacts.gz_lfr _ (fun hk => ZIface.zalloc (ZHooksS.gh_z hk) _ _) => apply GzRunFacts.gz_lfr_zalloc
  | |- GzRunFacts.gz_lfr _ (fun hk => ZIface.zfree (ZHooksS.gh_z hk) _) => apply GzRunFacts.gz_lfr_zfree
  | |- GzRunFacts.gz_lfr _ (fun hk => ZHooksS.gh_write hk _ _) => apply GzRunFacts.gz_lfr_write
  | |- GzRunFacts.gz_lfr _ (fun hk => ZHooksS.gh_errno hk) => apply GzRunFacts.gz_lfr_errno
  | |- GzRunFacts.gz_lfr _ ZHooksS.gh_errno => apply GzRunFacts.gz_lfr_errno
  | |- GzRunFacts.gz_lfr _ (fun hk => ZHooksS.gh_set_errno hk _) => apply GzRunFacts.gz_lfr_set_errno
  end.
Ltac lfr := repeat (cbv beta iota zeta; lfr1).

Ltac lfrK tac := repeat (cbv beta iota zeta; first [tac | lfr1]).

Lemma lfr_error_h : forall garb g err msg, GzRunFacts.gz_lfr garb (fun hk => GzErrorS.gz_error_h hk g err msg).
Proof.
  intros garb g err msg. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. lfr.
Qed.

Lemma lfr_try_free : forall garb o, GzRunFacts.gz_lfr garb (fun hk => Deflate.try_free (ZHooksS.gh_z hk) o).
Proof. intros garb o. unfold Deflate.try_free. lfr. Qed.

Lemma lfr_end_core : forall garb s, GzRunFacts.gz_lfr garb (fun hk => Deflate.deflateEnd_core (ZHooksS.gh_z hk) s).
Proof.
  intros garb s. unfold Deflate.deflateEnd_core.
  repeat (cbv beta iota zeta;
          first [ apply GzRunFacts.gz_lfr_bind; [apply lfr_try_free | intros ?]
                | lfr1 ]).
Qed.

Lemma lfr_dinit14 : forall garb zc level method wb ml strategy,
  GzRunFacts.gz_lfr garb (fun hk => Api14.deflateInit2_14_m (ZHooksS.gh_z hk) zc level method wb ml strategy).
Proof.
  intros garb zc level method wb ml strategy.
  unfold Api14.deflateInit2_14_m, Api14.dinit14_body, Api14.dinit14_k1, Api14.dinit14_k2, Api14.dinit14_k3,
    Api14.dinit14_k4, Api14.dinit14_k5.
  repeat (cbv beta iota zeta;
          first [ apply GzRunFacts.gz_lfr_bind; [apply lfr_end_core | intros ?]
                | lfr1
                | match goal with |- context [match ?x with Some _ => _ | None => _ end] => destruct x end ]).
Qed.

Lemma lfr_init : forall garb g, GzRunFacts.gz_lfr garb (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g).
Proof.
  intros garb g. unfold gz_init_m.
  repeat (cbv beta iota zeta;
          first [ apply GzRunFacts.gz_lfr_bind; [first [apply lfr_error_h | apply lfr_dinit14] | intros ?]
                | lfr1 ]).
Qed.

Lemma lfr_write0 : forall garb g bs, GzRunFacts.gz_lfr garb (fun hk => write0 hk g bs).
Proof. intros garb g bs. unfold write0. lfr. Qed.

Lemma lfr_wr_direct : forall garb fuel g ext, GzRunFacts.gz_lfr garb (fun hk => wr_direct hk fuel g ext).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g ext; cbn [wr_direct];
    lfrK ltac:(first [apply lfr_write0 | apply IH]).
Qed.

Lemma lfr_wr_out : forall garb fuel g, GzRunFacts.gz_lfr garb (fun hk => wr_out hk fuel g).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g; cbn [wr_out];
    lfrK ltac:(first [apply lfr_write0 | apply IH]).
Qed.

Lemma lfr_dloop : forall garb fuel g ext flush ret, GzRunFacts.gz_lfr garb (fun hk => dloop hk fuel g ext flush ret).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g ext flush ret; cbn [dloop];
    lfrK ltac:(first [apply lfr_wr_out | apply IH]).
Qed.

Lemma lfr_comp_tail : forall garb g ext flush,
  GzRunFacts.gz_lfr garb (fun hk => gz_comp_tail hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof.
  intros garb g ext flush. unfold gz_comp_tail. lfrK ltac:(first [apply lfr_dloop | apply lfr_error_h]).
Qed.

Lemma lfr_comp_x : forall garb g ext flush,
  GzRunFacts.gz_lfr garb (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush).
Proof.
  intros garb g ext flush. unfold gz_comp_x, werr.
  lfrK ltac:(first [apply lfr_init | apply lfr_wr_direct | apply lfr_comp_tail | apply lfr_error_h]).
Qed.

Lemma lfr_comp : forall garb g flush,
  GzRunFacts.gz_lfr garb (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush).
Proof. intros garb g flush. unfold gz_comp_m. lfrK ltac:(apply lfr_comp_x). Qed.

Lemma lfr_zero_loop : forall garb fuel first g,
  GzRunFacts.gz_lfr garb (fun hk => zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel first g).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros first g; cbn [zero_loop];
    lfrK ltac:(first [apply lfr_comp | apply IH]).
Qed.

Lemma lfr_zero : forall garb g,
  GzRunFacts.gz_lfr garb (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g).
Proof.
  intros garb g. unfold gz_zero_m. lfrK ltac:(first [apply lfr_init | apply lfr_comp | apply lfr_zero_loop]).
Qed.

Lemma lfr_wbuf_loop : forall garb fuel g src len put,
  GzRunFacts.gz_lfr garb (fun hk => wbuf_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g src len put; cbn [wbuf_loop];
    lfrK ltac:(first [apply lfr_comp | apply IH]).
Qed.

Lemma lfr_wdir_loop : forall garb fuel g src len put,
  GzRunFacts.gz_lfr garb (fun hk => wdir_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m fuel g src len put).
Proof.
  intros garb fuel. induction fuel as [|f IH]; intros g src len put; cbn [wdir_loop];
    lfrK ltac:(first [apply lfr_comp_x | apply IH]).
Qed.

Lemma lfr_write : forall garb g a src len,
  GzRunFacts.gz_lfr garb (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof.
  intros garb g a src len. unfold gz_write_m.
  lfrK ltac:(first [apply lfr_init | apply lfr_zero | apply lfr_comp | apply lfr_wbuf_loop | apply lfr_wdir_loop]).
Qed.

Lemma lfr_gzwrite : forall garb g a src len,
  GzRunFacts.gz_lfr garb (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).
Proof.
  intros garb g a src len. unfold gzwrite_m. lfrK ltac:(first [apply lfr_error_h | apply lfr_write]).
Qed.

Lemma gz_write_lfr : GzWriteRun.gz_write_lfr_stmt.
Proof.
  intros garb g flush a src len.
  split; [apply lfr_init|]. split; [apply lfr_comp|]. split; [apply lfr_zero|].
  split; [apply lfr_write | apply lfr_gzwrite].
Qed.

Lemma wrel_s32_entry : forall g r kept, GzWriteRun.wrel g r kept -> gz_s32 (gz_err g) -> gz_s32 (gz_err (snd r)).
Proof. intros g r kept (_ & _ & _ & S) E. exact (S E). Qed.

Lemma wrel_chain : forall g r kept r' kept',
  GzWriteRun.wrel g r kept -> GzWriteRun.wrel (snd r) r' kept' -> GzWriteRun.wrel g r' kept'.
Proof.
  intros g r kept r' kept' (_ & _ & S1 & E1) (W2 & P2 & S2 & E2).
  split; [exact W2|]. split; [exact P2|]. split; [rewrite S2; exact S1|]. intros E. exact (E2 (E1 E)).
Qed.

Lemma gz_runL_wrel_chain : forall n1 j1 n2 j2 garb (m : GH -> SMG (Z * gzst)) (k : Z * gzst -> GH -> SMG (Z * gzst))
                                  g own,
  0 <= j2 ->
  GzRunFacts.gz_runL n1 j1 garb m own (GzWriteRun.wrel g) ->
  (forall r kept, GzWriteRun.wrel g r kept -> GzRunFacts.gz_runL n2 j2 garb (k r) kept (GzWriteRun.wrel (snd r))) ->
  GzRunFacts.gz_runL (n1 + n2) (j1 + j2) garb (fun hk => ZIface.sbind (m hk) (fun r => k r hk)) own (GzWriteRun.wrel g).
Proof.
  intros n1 j1 n2 j2 garb m k g own J2 H1 H2.
  apply (GzRunFacts.gz_runL_bind n1 j1 n2 j2 garb m k own (GzWriteRun.wrel g) (GzWriteRun.wrel g) J2 H1).
  intros r kept W1.
  eapply GzRunFacts.gz_runL_weaken; [apply Z.le_refl | apply Z.le_refl | | exact (H2 r kept W1)].
  intros r' kept' W2. exact (wrel_chain g r kept r' kept' W1 W2).
Qed.
