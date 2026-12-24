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
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvVDefs.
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
(* DrvVLin: soundness of DrvVDefs' linear-fact checks: nrm, lin_sum_le, lf_lin, rngV, fitsV, src_of (addr_src),
   meas_decD, and the scan's extra extent facts (scan_fx, add_lf). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr.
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
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvUDefs DrvVDefs.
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

Theorem lin_sum_le_sound : forall G xs ys d, facts_ok E G -> lin_sum_le G xs ys d = true -> sumU xs + d <= sumU ys.
Proof.
intros G xs ys d HG H. unfold lin_sum_le in H.
destruct (mkctx3_ok G (map nrm xs ++ map nrm ys) HG) as [He HB].
set (C := mkctx3 G (map nrm xs ++ map nrm ys)) in *. set (vs := lc_vs C) in *.
destruct (trs (lc_e C) vs (map nrm xs)) as [ta|] eqn:Ha; [|discriminate].
destruct (trs (lc_e C) vs (map nrm ys)) as [tb|] eqn:Hb; [|discriminate].
pose proof (trs_sound _ vs He _ ta Ha) as Ta. pose proof (trs_sound _ vs He _ tb Hb) as Tb.
rewrite sumU_nrm in Ta, Tb.
destruct (lc_e C _) eqn:Hc.
- pose proof (He _ Hc) as Q. rewrite tden_add, tden_sub, tden_const in Q. lia.
- destruct (Z_le_gt_dec (sumU xs + d) (sumU ys)) as [Hle|Hgt]; [exact Hle|]. exfalso.
  apply (unsat_g_sound E vs _ _ _ H); [|exact HB].
  constructor; [|constructor]. unfold valid. rewrite tden_add, tden_sub, tden_const. lia.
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

Print Assumptions lin_sum_le_sound.
Print Assumptions fitsV_sound.
Print Assumptions src_of_blk.
Print Assumptions meas_decD_sound.
Print Assumptions add_lf_ok.

End NativeWorldImage.
