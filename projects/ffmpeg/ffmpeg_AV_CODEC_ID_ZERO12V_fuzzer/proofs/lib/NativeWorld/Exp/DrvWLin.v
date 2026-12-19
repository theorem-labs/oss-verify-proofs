From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AlPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.AvSite.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.CallK.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv2Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S0.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6S2.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6SDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvLDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvRDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvUDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvWDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Mset1.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmPre.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.PmSiteB.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH00.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.YH02.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable.YL0o.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.ZImage.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
Local Notation Hn := (@OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.ReaY02.Hn native_image_ctx) (only parsing).
(* DrvWLin: DrvVLin on DrvWDefs (lin_sum_le with the second normal form nrm2: nrm2_sound), plus the goto's new parts
   (strengthen3_ok, ss_covers3W_sound, reord_perm) and cond_refuted_sound.  DrvVLin's header:
   soundness of DrvVDefs' linear-fact checks: nrm, lin_sum_le, lf_lin, rngV, fitsV, src_of (addr_src),
   meas_decD, and the scan's extra extent facts (scan_fx, add_lf). *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP0l YP0k YP02 YP03 YP06 YK14 YO0i YO0f YM05.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import YH00 YH02.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07 YL01 YL0d YL08 YO0d FStep YN3v YL0c.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Lib.Reusable Require Import YL0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import ZImage.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX CallF.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import CallK AvSite PmPre AlPre PmSiteB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import AlgnB FoldBytes.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResB.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv2Defs DrvRDefs Mset1 Drv5Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LoopCov LoopX JoinCov.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBLoop ExtD0 DrvSFr.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvLDefs DrvSDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import Drv6Defs Drv6S0 Drv6S2 Drv6SDefs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import LinFM LinCov LinExit.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvWDefs.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Section e.
Variable E : env.

Lemma neg_canon : forall x y, zcanon (x + zcanon (y * zcanon (-1))) = zcanon (x - y).
Proof.
intros x y. unfold zcanon. assert (HM : M64 <> 0) by (unfold M64; lia).
rewrite (Z.add_mod_idemp_r x _ _ HM), <- (Z.add_mod_idemp_r x (y * ((-1) mod M64)) _ HM).
rewrite (Z.mul_mod_idemp_r y (-1) _ HM), (Z.add_mod_idemp_r x _ _ HM). f_equal. lia.
Qed.
Lemma negof_U : forall v b, negof v = Some b -> U E v = zcanon (U E b * zcanon (-1)).
Proof.
intros v b H. destruct v; try discriminate. destruct op; try discriminate. destruct v2; try discriminate.
cbn [negof] in H. destruct (z =? -1) eqn:Hz; [|discriminate]. apply Z.eqb_eq in Hz. subst z. injection H as <-.
rewrite U_SMd. cbn [zmd_raw]. rewrite U_SLit. reflexivity.
Qed.
Theorem nrm_sound : forall v, U E (nrm v) = U E v.
Proof.
induction v as [z|n z|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2|sg w v IH|dd i n|op v IH|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2 v3 IH3];
  try reflexivity.
destruct op; cbn [nrm]; try (rewrite !U_SAlu, IH1, IH2; reflexivity).
destruct (negof v2) as [b|] eqn:H2.
- rewrite U_SAlu, IH1, (U_SAlu E ALU_ADD), (negof_U v2 b H2). cbn [zalu_raw]. symmetry. apply neg_canon.
- destruct (negof v1) as [a|] eqn:H1.
  + rewrite U_SAlu, IH2, (U_SAlu E ALU_ADD), (negof_U v1 a H1). cbn [zalu_raw]. rewrite Z.add_comm. symmetry. apply neg_canon.
  + rewrite !U_SAlu, IH1, IH2. reflexivity.
Qed.

Definition sumU (l : list sv) : Z := fold_right (fun x a => U E x + a) 0 l.
Lemma sumU_nrm : forall l, sumU (map nrm l) = sumU l.
Proof. unfold sumU. induction l as [|x l IH]; cbn [map fold_right]; [reflexivity|]. rewrite nrm_sound, IH. reflexivity. Qed.
Lemma trs_sound : forall e vs, (forall t, e t = true -> 0 <= tden E vs t) ->
  forall l t, trs e vs l = Some t -> tden E vs t = sumU l.
Proof.
intros e vs He l. induction l as [|x l IH]; intros t H; cbn [trs] in H.
- injection H as <-. rewrite tden_const. reflexivity.
- destruct (tr e vs x) as [a|] eqn:Ha; [|discriminate]. destruct (trs e vs l) as [b|] eqn:Hb; [|discriminate].
  injection H as <-. rewrite tden_add, (IH b eq_refl), <- (tr_sound E e vs He x a Ha). reflexivity.
Qed.

Lemma mkctx3_ok : forall G extra, facts_ok E G -> let C := mkctx3 G extra in
  (forall t, lc_e C t = true -> 0 <= tden E (lc_vs C) t) /\ Forall (valid E (lc_vs C)) (lc_B C).
Proof.
intros G extra HG. cbn zeta. unfold mkctx3. cbn [lc_e lc_vs lc_B]. set (vs := mkvs G extra).
assert (He : forall t, ent3 (map (vb G) vs) (length vs) (base2 G vs (map (vb G) vs) (base1 G vs (map (vb G) vs))) t = true ->
  0 <= tden E vs t).
{ intros t Ht. unfold ent3 in Ht. destruct (ent_box _ t) eqn:Hb; [exact (ent_box_sound E G vs t HG Hb)|].
  destruct (Z_lt_le_dec (tden E vs t) 0) as [Hn|Hp]; [|exact Hp]. exfalso.
  apply (unsat_g_sound E vs _ _ _ Ht); [|exact (base2_valid E G vs HG)].
  constructor; [|constructor]. unfold valid. rewrite tden_add, !tden_const. lia. }
split; [exact He|]. apply Forall_app. split; [exact (box_cs_valid E G vs HG)|].
apply conds_cs_valid; [exact He | exact (lconds_ok E G HG)].
Qed.

Lemma sumU_f : forall f, (forall v, U E (f v) = U E v) -> forall l, sumU (map f l) = sumU l.
Proof. intros f Hf. unfold sumU. induction l as [|x l IH]; cbn [map fold_right]; [reflexivity|]. rewrite Hf, IH. reflexivity. Qed.
Theorem lin_sum_le_f_sound : forall f, (forall v, U E (f v) = U E v) ->
  forall G xs ys d, facts_ok E G -> lin_sum_le_f f G xs ys d = true -> sumU xs + d <= sumU ys.
Proof.
intros f Hf G xs ys d HG H. unfold lin_sum_le_f in H.
destruct (mkctx3_ok G (map f xs ++ map f ys) HG) as [He HB].
set (C := mkctx3 G (map f xs ++ map f ys)) in *. set (vs := lc_vs C) in *.
destruct (trs (lc_e C) vs (map f xs)) as [ta|] eqn:Ha; [|discriminate].
destruct (trs (lc_e C) vs (map f ys)) as [tb|] eqn:Hb; [|discriminate].
pose proof (trs_sound _ vs He _ ta Ha) as Ta. pose proof (trs_sound _ vs He _ tb Hb) as Tb.
rewrite (sumU_f f Hf) in Ta, Tb.
destruct (lc_e C _) eqn:Hc.
- pose proof (He _ Hc) as Q. rewrite tden_add, tden_sub, tden_const in Q. lia.
- destruct (Z_le_gt_dec (sumU xs + d) (sumU ys)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  apply (unsat_g_sound E vs _ _ _ H); [|exact HB].
  constructor; [|constructor]. unfold valid. rewrite tden_add, tden_sub, tden_const. lia.
Qed.

(* nrm2: congruence modulo 2^64 *)
Definition cong (a b : Z) : Prop := exists q, a = b + q * M64.
Lemma cong_refl : forall a, cong a a.
Proof. intros a. exists 0. lia. Qed.
Lemma cong_trans : forall a b c, cong a b -> cong b c -> cong a c.
Proof. intros a b c [q1 H1] [q2 H2]. exists (q1 + q2). rewrite Z.mul_add_distr_r. lia. Qed.
Lemma cong_add : forall a b c d, cong a b -> cong c d -> cong (a + c) (b + d).
Proof. intros a b c d [q1 H1] [q2 H2]. exists (q1 + q2). rewrite Z.mul_add_distr_r. lia. Qed.
Lemma cong_opp : forall a b, cong a b -> cong (- a) (- b).
Proof. intros a b [q H]. exists (- q). rewrite Z.mul_opp_l. lia. Qed.
Lemma cong_canon : forall x, cong (zcanon x) x.
Proof.
intros x. unfold zcanon. exists (- (x / M64)). rewrite Z.mul_opp_l.
assert (HM : M64 <> 0) by (unfold M64; lia). pose proof (Z.div_mod x M64 HM) as Hd. rewrite Z.mul_comm in Hd. lia.
Qed.
Lemma cong_eq : forall a b, 0 <= a < M64 -> 0 <= b < M64 -> cong a b -> a = b.
Proof.
intros a b Ha Hb [q H]. rewrite <- (Z.mod_small a M64 Ha), <- (Z.mod_small b M64 Hb), H. apply Z_mod_plus_full.
Qed.
Definition ssum (l : list (bool * sv)) : Z := fold_right (fun (p : bool * sv) (a : Z) => (if fst p then U E (snd p) else - U E (snd p)) + a) 0 l.
Lemma ssum_app : forall l1 l2, ssum (l1 ++ l2) = ssum l1 + ssum l2.
Proof. intros l1 l2. unfold ssum. induction l1 as [|p l1 IH]; cbn [app fold_right]; [lia|]. rewrite IH. lia. Qed.
Lemma single : forall (sg : bool) (v : sv), cong (if sg then U E v else - U E v) (ssum [(sg, v)]).
Proof. intros sg v. unfold ssum. cbn [fold_right fst snd]. exists 0. lia. Qed.
Lemma sgn_neg : forall (sg : bool) x, (if negb sg then x else - x) = - (if sg then x else - x).
Proof. intros [|] x; cbn; lia. Qed.
Lemma sflat_cong : forall (v : sv) (sg : bool), cong (if sg then U E v else - U E v) (ssum (sflat sg v)).
Proof.
induction v as [z|n z|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2|sg w v IH|dd i n|op v IH|op v1 IH1 v2 IH2|op v1 IH1 v2 IH2 v3 IH3];
  intros sgn; try apply single.
- destruct op; try apply single; cbn [sflat]; rewrite ssum_app, U_SAlu; cbn [zalu_raw].
  + eapply cong_trans; [| exact (cong_add _ _ _ _ (IH1 sgn) (IH2 sgn))].
    destruct sgn.
    * exact (cong_canon _).
    * eapply cong_trans; [exact (cong_opp _ _ (cong_canon _)) | exists 0; lia].
  + eapply cong_trans; [| exact (cong_add _ _ _ _ (IH1 sgn) (IH2 (negb sgn)))]. rewrite sgn_neg.
    destruct sgn.
    * eapply cong_trans; [exact (cong_canon _) | exists 0; lia].
    * eapply cong_trans; [exact (cong_opp _ _ (cong_canon _)) | exists 0; lia].
- destruct op; try apply single. destruct v2 as [z| | | | | | | | | |]; try apply single.
  cbn [sflat]. destruct (z =? -1) eqn:Hz; [|apply single]. apply Z.eqb_eq in Hz. subst z.
  eapply cong_trans; [| exact (IH1 (negb sgn))]. rewrite sgn_neg.
  rewrite U_SMd, U_SLit. cbn [zmd_raw].
  assert (C1 : cong (U E v1 * zcanon (-1)) (- U E v1)).
  { assert (Hm : zcanon (-1) = M64 - 1) by (unfold zcanon, M64; reflexivity).
    exists (U E v1). rewrite Hm, Z.mul_sub_distr_l. lia. }
  destruct sgn.
  + exact (cong_trans _ _ _ (cong_canon _) C1).
  + eapply cong_trans; [exact (cong_opp _ _ (cong_trans _ _ _ (cong_canon _) C1)) | exists 0; lia].
Qed.
Definition lsum (l : list sv) : Z := fold_right (fun (x : sv) (a : Z) => U E x + a) 0 l.
Lemma sumv_cong : forall l, cong (U E (sumv l)) (lsum l).
Proof.
induction l as [|x l IH]; [cbn [sumv lsum fold_right]; rewrite U_SLit; exact (cong_canon 0)|].
destruct l as [|y l].
- cbn [sumv lsum fold_right]. exists 0. lia.
- change (sumv (x :: y :: l)) with (SAlu ALU_ADD x (sumv (y :: l))). rewrite U_SAlu. cbn [zalu_raw].
  eapply cong_trans; [exact (cong_canon _)|]. change (lsum (x :: y :: l)) with (U E x + lsum (y :: l)).
  exact (cong_add _ _ _ _ (cong_refl _) IH).
Qed.
Lemma ssum_split : forall l, ssum l = lsum (map snd (List.filter fst l)) - lsum (map snd (List.filter (fun p => negb (fst p)) l)).
Proof.
unfold ssum, lsum. induction l as [|[[|] v] l IH]; cbn [List.filter map fold_right fst snd negb]; [lia | |]; rewrite IH; lia.
Qed.
Theorem nrm2_sound : forall v, U E (nrm2 v) = U E v.
Proof.
intros v. apply cong_eq; [apply U_range | apply U_range|].
pose proof (sflat_cong v true) as H. cbn beta iota in H. rewrite ssum_split in H.
unfold nrm2. set (l := sflat true v) in *.
set (ps := map snd (List.filter fst l)) in *.
destruct (map snd (List.filter (fun p => negb (fst p)) l)) as [|n ns] eqn:Hn.
- cbn [lsum fold_right] in H. eapply cong_trans; [exact (sumv_cong ps)|].
  destruct H as [q H]. exists (- q). rewrite Z.mul_opp_l. lia.
- rewrite U_SAlu. cbn [zalu_raw]. eapply cong_trans; [exact (cong_canon _)|].
  eapply cong_trans; [exact (cong_add _ _ _ _ (sumv_cong ps) (cong_opp _ _ (sumv_cong (n :: ns))))|].
  destruct H as [q H]. exists (- q). rewrite Z.mul_opp_l. lia.
Qed.

Theorem lin_sum_le_sound : forall G xs ys d, facts_ok E G -> lin_sum_le G xs ys d = true -> sumU xs + d <= sumU ys.
Proof.
intros G xs ys d HG H. unfold lin_sum_le in H.
destruct (lin_sum_le_f nrm G xs ys d) eqn:H1; [exact (lin_sum_le_f_sound nrm nrm_sound G xs ys d HG H1)|].
destruct (forallb _ _); [discriminate|]. exact (lin_sum_le_f_sound nrm2 nrm2_sound G xs ys d HG H).
Qed.

(* a leaf whose newest condition is refuted *)
Theorem cond_refuted_sound : forall G, facts_ok E G -> cond_refuted G = true -> False.
Proof.
intros G HG H. pose proof HG as (_ & HC & _). unfold cond_refuted in H.
destruct (f_conds G) as [|c l]; [discriminate|]. destruct HC as [Hc _]. unfold acond_ok in Hc.
destruct (ac_c c); try discriminate H; cbn [branch_taken] in Hc;
  pose proof (lin_sum_le_sound G _ _ _ HG H) as Q; cbn [sumU fold_right] in Q; unfold U in Q.
- rewrite bv_ltu_unsigned in Hc. apply Z.ltb_lt in Hc. lia.
- apply negb_true_iff in Hc. rewrite bv_ltu_unsigned in Hc. apply Z.ltb_ge in Hc. lia.
Qed.

Lemma sumU_atoms : forall l, sumU (map atom0 l) = asum E l.
Proof.
unfold sumU. induction l as [|n l IH]; cbn [map fold_right asum]; [reflexivity|]. rewrite IH. unfold atom0. rewrite U_atom0. reflexivity.
Qed.
Theorem lf_lin_sound : forall G p, facts_ok E G -> lf_lin G p = true -> lden E (fst p) <= lden E (snd p).
Proof.
intros G [[a ca] [b cb]] HG H. unfold lf_lin in H. cbn [fst snd] in *.
pose proof (lin_sum_le_sound G _ _ _ HG H) as Q. rewrite !sumU_atoms in Q. unfold lden. cbn [fst snd]. lia.
Qed.

Theorem rngV_sound : forall N G v l h, facts_ok E G -> rngV N G v = Some (l, h) -> l <= U E v <= h.
Proof.
intros N G v l h HG H. unfold rngV in H.
assert (H0 : fst (match rng6 G v with Some r => r | None => (0, 2 ^ 64 - 1) end) <= U E v <=
             snd (match rng6 G v with Some r => r | None => (0, 2 ^ 64 - 1) end)).
{ pose proof (rng6_sound E G v HG) as Hr. pose proof (U_range E v) as Hu. unfold M64 in Hu.
  destruct (rng6 G v) as [[l0 h0]|]; cbn in Hr |- *; lia. }
destruct (match rng6 G v with Some r => r | None => (0, 2 ^ 64 - 1) end) as [l0 h0]. cbn [fst snd] in H0.
injection H as Hl Hh. split.
- destruct (l0 <? 1); [|lia]. destruct (lin_sum_le G [] [v] 1) eqn:Q; [|lia].
  pose proof (lin_sum_le_sound G _ _ _ HG Q) as Q'. cbn [sumU fold_right] in Q'. lia.
- destruct (N <? h0); [|lia]. destruct (lin_sum_le G [v] [] (- N)) eqn:Q; [|lia].
  pose proof (lin_sum_le_sound G _ _ _ HG Q) as Q'. cbn [sumU fold_right] in Q'. lia.
Qed.

Theorem fitsV_sound : forall G gs v ba pl o, facts_ok E G -> gsz gs (ba_n ba) = Some (ba_s ba) ->
  ba_lo ba <= o <= ba_hi ba -> (ba_lin ba = true -> o = lin_denot E (ba_r ba) + ba_c ba) ->
  U E v = (bv_unsigned (ew E (ba_n ba)) + o) mod M64 -> bv_unsigned (ew E (ba_n ba)) + U E (ba_s ba) <= 2 ^ 62 ->
  fitsV G ba v pl = true -> 0 <= ba_lo ba /\ 0 <= o /\ o + U E pl <= U E (ba_s ba).
Proof.
intros G gs v ba pl o HG Hg Ho Hlin HU Hb H. unfold fitsV in H.
destruct (fits G ba pl) eqn:Hf.
- assert (Hl0 : 0 <= ba_lo ba) by (unfold fits in Hf; apply andb_prop in Hf as [Hf _]; apply Z.leb_le; exact Hf).
  destruct (fits_sound E G gs v ba pl o HG (conj Hg (ex_intro _ o (conj Ho (conj HU Hlin)))) Ho Hlin Hf) as [A B].
  tauto.
- destruct ((0 <=? ba_lo ba) && (ba_hi ba <? 2 ^ 62)) eqn:Hc; [|discriminate].
  apply andb_prop in Hc as [C1 C2]. apply Z.leb_le in C1. apply Z.ltb_lt in C2.
  pose proof (lin_sum_le_sound G _ _ _ HG H) as Q. cbn [sumU fold_right] in Q. unfold atom0 in Q. rewrite U_atom0 in Q.
  pose proof (bv_unsigned_in_range 64 (ew E (ba_n ba))) as Hr. unfold bv_modulus in Hr. cbn [Z.of_N] in Hr.
  pose proof (U_range E (ba_s ba)) as Hs.
  rewrite Z.mod_small in HU by (unfold M64; lia). lia.
Qed.

Lemma src_find_sound : forall G gs0 v l b, facts_ok E G -> src_find G gs0 v l = Some b -> ba_ok E G gs0 v b.
Proof.
intros G gs0 v l. induction l as [|p l IH]; intros b HG H; cbn [src_find] in H; [discriminate|].
destruct (gsz gs0 (fst p)) as [s|] eqn:Hg; [|exact (IH b HG H)].
destruct (src_blk G v (fst p) s) as [b'|] eqn:Hs; [|exact (IH b HG H)].
injection H as <-. unfold src_blk in Hs.
destruct (rng6 G s) as [[l0 h]|] eqn:Hr; [|discriminate].
destruct (h <? 2 ^ 62) eqn:Hh; [|discriminate].
destruct (lin_sum_le G [atom0 (fst p)] [v] 0) eqn:Q1; [|discriminate].
destruct (lin_sum_le G [v] [atom0 (fst p); s] 0) eqn:Q2; [|discriminate].
injection Hs as <-.
pose proof (lin_sum_le_sound G _ _ _ HG Q1) as L1. pose proof (lin_sum_le_sound G _ _ _ HG Q2) as L2.
cbn [sumU fold_right] in L1, L2. unfold atom0 in L1, L2. rewrite U_atom0 in L1, L2.
pose proof (rng6_sound E G s HG) as Hs. rewrite Hr in Hs. cbn in Hs.
unfold ba_ok. cbn [ba_n ba_s ba_lo ba_hi ba_lin]. split; [exact Hg|].
exists (U E v - bv_unsigned (ew E (fst p))). split; [lia|]. split; [|discriminate].
replace (bv_unsigned (ew E (fst p)) + (U E v - bv_unsigned (ew E (fst p)))) with (U E v) by lia.
symmetry. apply Z.mod_small. exact (U_range E v).
Qed.
Theorem src_of_blk : forall G gs v b, facts_ok E G -> src_of G gs v = Some (M6Blk b) -> ba_ok E G gs v b.
Proof.
intros G gs v b HG H. unfold src_of in H.
assert (K : addr_src G gs v = Some b -> ba_ok E G gs v b).
{ intros Ha. unfold addr_src in Ha. destruct (addr_blk6 G gs v) as [b'|] eqn:Hb.
  - injection Ha as <-. exact (addr_blk6_sound E G gs v b' HG Hb).
  - exact (src_find_sound G gs v gs b HG Ha). }
destruct (lin_nf v) as [[[|x l] c]|]; [discriminate| |]; apply K;
  (destruct (addr_src G gs v) as [b'|]; [congruence | discriminate]).
Qed.
Theorem src_of_abs : forall G gs v src, src_of G gs v = Some (M6Abs src) ->
  exists c, lin_nf v = Some ([], c) /\ src = c mod 2 ^ 64.
Proof.
intros G gs v src H. unfold src_of in H.
destruct (lin_nf v) as [[[|x l] c]|]; [injection H as <-; exists c; split; reflexivity| |];
  (destruct (addr_src G gs v); discriminate).
Qed.

Theorem meas_decD_sound : forall G s m d, facts_ok E G -> meas_decD G s m d = true ->
  (rank (renv E s) m + d <= rank E m \/ (rank (renv E s) m = 0 /\ rank (renv E s) m < rank E m))%nat.
Proof.
intros G s m d HG H. unfold meas_decD in H. revert H.
destruct (Nat.eqb d 1 && meas_decL G s m) eqn:H1; intros H.
- apply andb_prop in H1 as [Hd Hm]. apply Nat.eqb_eq in Hd. subst d.
  pose proof (meas_decL_sound E G s m HG Hm). lia.
- destruct m as [v|v b].
  + destruct (lin_sum_le G [subst s v] [v] (Z.of_nat d)) eqn:Hl.
    * left. cbn [rank]. rewrite subst_denot.
      pose proof (lin_sum_le_sound G _ _ _ HG Hl) as Q. cbn [sumU fold_right] in Q.
      pose proof (U_range E (subst s v)) as R1. pose proof (U_range E v) as R2. unfold U in Q, R1, R2.
      apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, !Z2Nat.id by lia. lia.
    * apply andb_prop in H as [Hz Hm]. right. pose proof (meas_decL_sound E G s _ HG Hm) as Hlt. split; [|exact Hlt].
      cbn [rank] in *. rewrite subst_denot.
      pose proof (lin_sum_le_sound G _ _ _ HG Hz) as Q. cbn [sumU fold_right] in Q. unfold U in Q. lia.
  + cbn [rank]. rewrite subst_denot. left.
    apply andb_prop in H as [H Hu]. pose proof (lin_sum_le_sound G _ _ _ HG H) as Q. cbn [sumU fold_right] in Q.
    pose proof (lin_ub_sound E G _ b HG Hu) as Hh.
    pose proof (U_range E (subst s v)) as R1. pose proof (U_range E v) as R2. unfold U in Q, Hh, R1, R2.
    apply Nat2Z.inj_le. rewrite Nat2Z.inj_add, !Z2Nat.id by lia. lia.
Qed.

Theorem scan_fx_ok : forall s P S0, facts_ok E (ss_facts (bss S0)) -> lfacts_ok E (scan_fx s P S0).
Proof.
intros s P S0 HG. unfold scan_fx, lfacts_ok. apply Forall_forall. intros p Hp. apply filter_In in Hp as [_ Hp].
exact (lf_lin_sound _ p HG Hp).
Qed.
End e.

Lemma add_lf_ok {fx : FPState} : forall segs E S ms Fx, st_okB segs E S ms -> lfacts_ok E Fx -> st_okB segs E (add_lf S Fx) ms.
Proof.
intros segs E S ms Fx ((HS & HX) & Hd & Hw & Hn) HF. unfold add_lf, st_okB, st_okFX in *. cbn [bss bxx bx_e bx_d bx_w bx_n sx_ss sx_x xs_rs xs_le] in *.
split; [split; [exact HS|]|]; [| split; [exact Hd | split; [exact Hw | exact Hn]]].
apply (ext_ok_lf segs E _ _ (sx_x (bx_e S)) _ HX). apply lfacts_app; [exact (proj1 HX) | exact HF].
Qed.


(* ---------- the goto ---------- *)
Theorem strengthen3_ok : forall E P s G, facts_ok E G -> facts_ok E (strengthen3 P s G).
Proof.
intros E P s G HG. unfold strengthen3.
apply fold_add_dec_ok; [exact (mkctx3_ok E G _ HG)|]. apply fold_narrow_ok; [exact (mkctx3_ok E G _ HG) | exact HG].
Qed.
Theorem ss_covers3W_sound {fx : FPState} : forall segs ps s P L E ms, ss_covers3W ps s P L = true -> st_okF segs E L ms ->
  st_okF segs (renv E s) P ms /\ (forall p, In p ps -> ew (renv E s) p = ew E p) /\ ed (renv E s) = ed E.
Proof.
intros segs ps s P L E ms H HS. unfold ss_covers3W in H. apply orb_prop in H as [H|H].
- exfalso. exact (lin_unsat_sound E _ (st_okF_facts segs E L ms HS) H).
- apply (ss_covers3_sound segs ps s P _ E ms H). apply st_okF_with_facts; [exact HS|].
  apply strengthen3_ok. exact (st_okF_facts segs E L ms HS).
Qed.
Lemma pick_perm : forall p rs x t, pick p rs = Some (x, t) -> Permutation rs (x :: t).
Proof.
intros p rs. induction rs as [|r rs IH]; intros x t H; cbn [pick] in H; [discriminate|].
destruct (rkey_eqb p r).
- injection H as <- <-. apply Permutation_refl.
- destruct (pick p rs) as [[y t']|] eqn:Hp; [|discriminate]. injection H as <- <-.
  eapply perm_trans; [apply perm_skip; exact (IH y t' eq_refl) | apply perm_swap].
Qed.
Theorem reord_perm : forall ref rs, Permutation rs (reord_m ref rs).
Proof.
induction ref as [|p ref IH]; intros rs; cbn [reord_m]; [apply Permutation_refl|].
destruct (pick p rs) as [[x rest]|] eqn:Hp; [|apply Permutation_refl].
eapply perm_trans; [exact (pick_perm p rs x rest Hp) | apply perm_skip, IH].
Qed.

Print Assumptions lin_sum_le_sound.
Print Assumptions fitsV_sound.
Print Assumptions src_of_blk.
Print Assumptions meas_decD_sound.
Print Assumptions add_lf_ok.
Print Assumptions nrm2_sound.
Print Assumptions cond_refuted_sound.
Print Assumptions ss_covers3W_sound.
Print Assumptions reord_perm.

End NativeWorldImage.
