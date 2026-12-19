From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld Require Import NativeRunImage.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv5Lem.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.Drv6Defs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvDefs.
Require OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp.DrvSound.
Section NativeWorldImage.
Context `{native_image_ctx : NativeRunImage}.
(* Soundness of Drv6's ranges and bounds: rng6 (library range, branch conditions, ADD / SUB / 32-bit ADD / sign
   extension, NE knock-out), lin_exact / le_check, split_c / same_base, addr_blk6 and fits. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YP0m YP0e YP09 YP0l.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YL07.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.NativeWorld.Exp Require Import DrvDefs DrvSound Drv5Defs Drv5Lem Drv6Defs.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require EngBr.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Open Scope Z_scope.

Definition in_rng (x : Z) (r : option (Z * Z)) : Prop := match r with Some (l, h) => l <= x <= h | None => True end.
Lemma imeet6_sound : forall x a b, in_rng x a -> in_rng x b -> in_rng x (imeet6 a b).
Proof. intros x [[? ?]|] [[? ?]|]; cbn; intros; try exact I; try assumption. lia. Qed.

Section e. Variable E : env.
Lemma U_strip0 : forall v, U E (strip0 v) = U E v.
Proof.
induction v; cbn [strip0]; try reflexivity.
destruct op; try reflexivity. destruct v2; try reflexivity. destruct z; try reflexivity.
rewrite IHv1, U_SAlu, U_SLit. cbn [zalu_raw]. pose proof (U_range E v1). unfold zcanon, M64 in *.
rewrite Z.mod_0_l by lia. rewrite Z.add_0_r. symmetry. apply Z.mod_small. lia.
Qed.

Lemma ltu_U : forall a b, bv_ltu (sv_denot E a) (sv_denot E b) = (U E a <? U E b).
Proof. reflexivity. Qed.
Lemma eqb_U : forall a b, bv_eqb (sv_denot E a) (sv_denot E b) = (U E a =? U E b).
Proof. reflexivity. Qed.

Lemma cond_rng_sound : forall v c, acond_ok E c -> in_rng (U E v) (cond_rng v c).
Proof.
intros v [cc ca cb] Hc. unfold acond_ok in Hc. cbn [ac_c ac_a ac_b] in Hc. unfold cond_rng; cbn [ac_c ac_a ac_b].
pose proof (U_strip0 ca) as Ua. pose proof (U_strip0 cb) as Ub.
apply imeet6_sound.
- destruct (lit_of (strip0 cb)) as [k|] eqn:Hk; [|exact I].
  apply lit_of_some in Hk. rewrite Hk, U_SLit in Ub.
  destruct (sv_eqb (strip0 ca) v) eqn:He; [|exact I]. apply sv_eqb_eq in He. rewrite He in Ua.
  pose proof (U_range E v). pose proof (U_range E cb). unfold M64 in *.
  destruct cc; cbn [rng_l in_rng branch_taken] in *; try exact I;
  rewrite ?eqb_U, ?ltu_U in Hc; rewrite <- Ua, <- Ub in *.
  + apply Z.eqb_eq in Hc. lia.
  + apply Z.ltb_lt in Hc. lia.
  + apply negb_true_iff, Z.ltb_ge in Hc. lia.
- destruct (lit_of (strip0 ca)) as [k|] eqn:Hk; [|exact I].
  apply lit_of_some in Hk. rewrite Hk, U_SLit in Ua.
  destruct (sv_eqb (strip0 cb) v) eqn:He; [|exact I]. apply sv_eqb_eq in He. rewrite He in Ub.
  pose proof (U_range E v). pose proof (U_range E ca). unfold M64 in *.
  destruct cc; cbn [rng_r in_rng branch_taken] in *; try exact I;
  rewrite ?eqb_U, ?ltu_U in Hc; rewrite <- Ua, <- Ub in *.
  + apply Z.eqb_eq in Hc. lia.
  + apply Z.ltb_lt in Hc. lia.
  + apply negb_true_iff, Z.ltb_ge in Hc. lia.
Qed.

Lemma conds_rng_sound : forall G v, facts_ok E G -> in_rng (U E v) (conds_rng G v).
Proof.
intros G v (_ & Hc & _). unfold conds_rng.
assert (H : forall l acc, conds_ok E l -> in_rng (U E v) acc ->
  in_rng (U E v) (fold_left (fun acc c => imeet6 acc (cond_rng v c)) l acc)).
{ induction l as [|c l IH]; cbn; intros acc Hl Ha; [exact Ha|]. destruct Hl as [H1 H2].
  apply IH; [exact H2|]. apply imeet6_sound; [exact Ha | exact (cond_rng_sound v c H1)]. }
apply H; [exact Hc | exact I].
Qed.

Lemma knock_ne_sound : forall G v r, facts_ok E G -> in_rng (U E v) r -> in_rng (U E v) (knock_ne G (strip0 v) r).
Proof.
intros G v r (_ & Hc & _). unfold knock_ne. revert r. induction (f_conds G) as [|c l IH]; cbn; intros r Hr; [exact Hr|].
destruct Hc as [H1 H2]. apply (IH H2). clear IH H2.
unfold knock1. destruct r as [[lo hi]|]; [|exact I].
destruct c as [cc ca cb]; cbn [ac_c ac_a ac_b] in *. unfold acond_ok in H1; cbn [ac_c ac_a ac_b] in H1.
destruct cc; try exact Hr.
destruct (lit_of (strip0 cb)) as [k|] eqn:Hk; [|exact Hr].
destruct (sv_eqb (strip0 ca) (strip0 v)) eqn:He; [|exact Hr].
apply lit_of_some in Hk. apply sv_eqb_eq in He.
pose proof (U_strip0 ca) as Ua. pose proof (U_strip0 cb) as Ub. pose proof (U_strip0 v) as Uv.
rewrite Hk, U_SLit in Ub. rewrite He in Ua.
cbn [branch_taken] in H1. rewrite eqb_U in H1. apply negb_true_iff, Z.eqb_neq in H1.
cbn in Hr |- *. assert (U E v <> zcanon k) by congruence.
destruct (lo =? zcanon k) eqn:E1, (hi =? zcanon k) eqn:E2; rewrite ?Z.eqb_eq, ?Z.eqb_neq in E1, E2; lia.
Qed.

Lemma U_SAluw_add_small : forall a b, 0 <= U E a < 2 ^ 31 -> 0 <= U E b < 2 ^ 31 -> U E a + U E b < 2 ^ 31 ->
  U E (SAluw ALU_ADD a b) = U E a + U E b.
Proof.
intros a b Ha Hb Hs. rewrite U_of_S, S_SAluw. cbn [zalu_raw].
rewrite !Z.mod_small by lia. rewrite EngBr.swrap_small by (cbn; lia).
unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia.
Qed.
Lemma U_SExt32_small : forall a, 0 <= U E a < 2 ^ 31 -> U E (SExt true 32 a) = U E a.
Proof.
intros a Ha. rewrite U_SExt. rewrite Z.mod_small by (cbn; lia). rewrite EngBr.swrap_small by (cbn; lia).
unfold zcanon, M64. apply Z.mod_small. lia.
Qed.

Theorem rng6_sound : forall G v, facts_ok E G -> in_rng (U E v) (rng6 G v).
Proof.
intros G v HG. induction v; cbn [rng6];
(apply knock_ne_sound; [exact HG|]); apply imeet6_sound;
try (apply imeet6_sound; [ unfold in_rng; destruct (len_itv G _) as [[? ?]|] eqn:Hl; [exact (len_itv_sound E G _ _ _ HG Hl) | exact I]
                        | rewrite <- (U_strip0 _); apply conds_rng_sound; exact HG ]);
try exact I.
- (* SAlu *)
  pose proof (U_range E v1). pose proof (U_range E v2). unfold M64 in *.
  destruct op; try exact I.
  + destruct (rng6 G v1) as [[l1 h1]|]; [|exact I]. destruct (rng6 G v2) as [[l2 h2]|]; [|exact I].
    cbn in IHv1, IHv2. destruct (h1 + h2 <? 2 ^ 64) eqn:Hs; [|exact I]. apply Z.ltb_lt in Hs.
    cbn. rewrite U_SAlu. cbn [zalu_raw]. unfold zcanon, M64. rewrite Z.mod_small by lia. lia.
  + destruct (rng6 G v1) as [[l1 h1]|]; [|exact I]. destruct (rng6 G v2) as [[l2 h2]|]; [|exact I].
    cbn in IHv1, IHv2. destruct (0 <=? l1 - h2) eqn:Hs; [|exact I]. apply Z.leb_le in Hs.
    cbn. rewrite U_SAlu. cbn [zalu_raw]. unfold zcanon, M64. rewrite Z.mod_small by lia. lia.
- (* SAluw *)
  destruct op; try exact I.
  destruct (rng6 G v1) as [[l1 h1]|]; [|exact I]. destruct (rng6 G v2) as [[l2 h2]|]; [|exact I].
  cbn in IHv1, IHv2.
  destruct ((0 <=? l1) && (0 <=? l2) && (h1 <? 2 ^ 31) && (h2 <? 2 ^ 31) && (h1 + h2 <? 2 ^ 31)) eqn:Hs; [|exact I].
  repeat rewrite andb_true_iff in Hs. rewrite !Z.leb_le, !Z.ltb_lt in Hs.
  cbn. rewrite U_SAluw_add_small by lia. lia.
- (* SExt *)
  destruct (sg && (w =? 32)%N) eqn:Hw; [|exact I]. apply andb_prop in Hw as [-> Hw]. apply N.eqb_eq in Hw. subst w.
  destruct (rng6 G v) as [[l h]|]; [|exact I]. cbn in IHv.
  destruct ((0 <=? l) && (h <? 2 ^ 31)) eqn:Hs; [|exact I]. apply andb_prop in Hs as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. cbn. rewrite U_SExt32_small by lia. lia.
Qed.

Lemma lo_of_le : forall G v, facts_ok E G -> lo_of G v <= U E v.
Proof.
intros G v HG. unfold lo_of. pose proof (rng6_sound G v HG) as H. pose proof (U_range E v).
destruct (rng6 G v) as [[l h]|]; cbn in H; lia.
Qed.

(* ---------- linear forms ---------- *)
Lemma lin_exact_sound : forall G v l c, facts_ok E G -> lin_exact G v = Some (l, c) -> U E v = lin_denot E l + c.
Proof.
intros G v l c HG H. unfold lin_exact in H.
destruct (lin_nf v) as [[l0 c0]|] eqn:Hn; [|discriminate].
destruct (lin_itv G l0) as [[lo hi]|] eqn:Hi; [|discriminate].
destruct ((0 <=? lo + c0) && (hi + c0 <? 2 ^ 64)) eqn:Hb; [|discriminate]. injection H as <- <-.
apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
pose proof (lin_itv_sound E G l0 lo hi (proj1 HG) Hi).
rewrite (lin_nf_sound E v l0 c0 Hn). unfold M64. apply Z.mod_small. lia.
Qed.
Lemma lin_sub_denot : forall a b, lin_denot E (lin_sub a b) = lin_denot E a - lin_denot E b.
Proof. intros a b. unfold lin_sub. rewrite lin_clean_denot, lin_merge_denot, lin_scale_denot. lia. Qed.
Lemma le_check_sound : forall G a b d, facts_ok E G -> le_check G a b d = true ->
  lin_denot E (fst a) + snd a + d <= lin_denot E (fst b) + snd b.
Proof.
intros G a b d HG H. unfold le_check in H.
destruct (lin_itv G (lin_sub (fst a) (fst b))) as [[lo hi]|] eqn:Hi; [|discriminate].
apply Z.leb_le in H. pose proof (lin_itv_sound E G _ lo hi (proj1 HG) Hi). rewrite lin_sub_denot in *. lia.
Qed.

Lemma split_c_sound : forall v, U E v = (U E (fst (split_c v)) + snd (split_c v)) mod M64.
Proof.
assert (T : forall w, U E w = (U E w + 0) mod M64) by (intros w; rewrite Z.add_0_r; symmetry; apply Z.mod_small; apply U_range).
intros v. induction v as [z|n z|o a IHa b IHb|o a IHa b IHb|o a IHa b IHb|o a IHa b IHb|sg w a IHa|d i n|o a IHa|o a IHa b IHb|o a IHa b IHb c IHc];
  cbn [split_c fst snd]; try apply T.
destruct o; try apply T. destruct b; try apply T.
destruct (split_c a) as [b' d] eqn:Hs. cbn [fst snd] in *.
rewrite U_SAlu, U_SLit. cbn [zalu_raw]. rewrite IHa. unfold zcanon, M64.
rewrite Zplus_mod_idemp_l, Zplus_mod_idemp_r. f_equal. lia.
Qed.
Lemma same_base_sound : forall G pl s off, facts_ok E G -> same_base G pl s off = true -> off + U E pl <= U E s.
Proof.
intros G pl s off HG H. unfold same_base in H.
pose proof (split_c_sound pl) as Hp. pose proof (split_c_sound s) as Hs.
destruct (split_c pl) as [b1 c1]. destruct (split_c s) as [b2 c2]. cbn [fst snd] in *.
apply andb_prop in H as [H H3]. apply andb_prop in H as [H1 H2]. apply sv_eqb_eq in H1. subst b2.
apply Z.leb_le in H2. pose proof (rng6_sound G b1 HG) as Hr.
destruct (rng6 G b1) as [[l h]|]; [|discriminate]. cbn in Hr.
apply andb_prop in H3 as [H3 H4]. apply Z.leb_le in H3. apply Z.ltb_lt in H4.
rewrite Hp, Hs. unfold M64. rewrite !Z.mod_small by lia. lia.
Qed.

(* ---------- an address inside a ghost block ---------- *)
Lemma gsz_In : forall gs n s, gsz gs n = Some s -> In (n, s) gs.
Proof.
intros gs n s H. unfold gsz in H. destruct (find _ gs) as [[m s']|] eqn:Hf; [|discriminate]. injection H as ->.
pose proof (find_some _ _ Hf) as [Hin He]. cbn in He. apply Nat.eqb_eq in He. subst. exact Hin.
Qed.
Lemma lin_pick6_sound : forall gs l n s r, lin_pick6 gs l = Some (n, s, r) ->
  gsz gs n = Some s /\ lin_denot E l = bv_unsigned (ew E n) + lin_denot E r.
Proof.
intros gs l. induction l as [|[m c] l IH]; intros n s r H; cbn [lin_pick6] in H; [discriminate|].
destruct (c =? 1) eqn:Hc; destruct (gsz gs m) as [s0|] eqn:Hb.
- injection H as <- <- <-. apply Z.eqb_eq in Hc. subst c. split; [exact Hb|]. cbn. lia.
- destruct (lin_pick6 gs l) as [[[m' s'] r']|] eqn:Hp; [|discriminate]. injection H as <- <- <-.
  destruct (IH _ _ _ eq_refl) as [H1 H2]. split; [exact H1|]. cbn. rewrite H2. lia.
- destruct (lin_pick6 gs l) as [[[m' s'] r']|] eqn:Hp; [|discriminate]. injection H as <- <- <-.
  destruct (IH _ _ _ eq_refl) as [H1 H2]. split; [exact H1|]. cbn. rewrite H2. lia.
- destruct (lin_pick6 gs l) as [[[m' s'] r']|] eqn:Hp; [|discriminate]. injection H as <- <- <-.
  destruct (IH _ _ _ eq_refl) as [H1 H2]. split; [exact H1|]. cbn. rewrite H2. lia.
Qed.

Definition ba_ok (G : facts) (gs : list (nat * sv)) (v : sv) (ba : blk_addr) : Prop :=
gsz gs (ba_n ba) = Some (ba_s ba) /\ exists o, ba_lo ba <= o <= ba_hi ba /\
  U E v = (bv_unsigned (ew E (ba_n ba)) + o) mod M64 /\ (ba_lin ba = true -> o = lin_denot E (ba_r ba) + ba_c ba).

Theorem addr_blk6_sound : forall G gs v ba, facts_ok E G -> addr_blk6 G gs v = Some ba -> ba_ok G gs v ba.
Proof.
intros G gs v. induction v as [z|n z|op v1 IHv1 v2 IHv2|op v1 IHv1 v2 IHv2|op v1 IHv1 v2 IHv2|op v1 IHv1 v2 IHv2|sg w v IHv|d i n|op v IHv|op v1 IHv1 v2 IHv2|op v1 IHv1 v2 IHv2 v3 IHv3]; intros ba HG H; cbn [addr_blk6] in H;
(destruct (addr_lin G gs _) as [ba0|] eqn:Hl;
 [ injection H as <-; unfold addr_lin in Hl;
   destruct (lin_nf _) as [[l c]|] eqn:Hn; [|discriminate];
   destruct (lin_pick6 gs l) as [[[n0 s0] r]|] eqn:Hp; [|discriminate];
   destruct (lin_itv G r) as [[lo hi]|] eqn:Hi; [|discriminate]; injection Hl as <-;
   destruct (lin_pick6_sound gs l n0 s0 r Hp) as [Hg Hd];
   pose proof (lin_itv_sound E G r lo hi (proj1 HG) Hi);
   split; [exact Hg|]; exists (lin_denot E r + c); cbn [ba_lo ba_hi ba_n ba_lin ba_r ba_c];
   split; [lia|]; split; [rewrite (lin_nf_sound E _ l c Hn), Hd; f_equal; lia | reflexivity]
 | ]); try discriminate.
destruct op; try discriminate.
destruct (addr_blk6 G gs v1) as [b1|] eqn:H1.
- destruct (rng6 G v2) as [[l h]|] eqn:Hr.
  + injection H as <-. destruct (IHv1 b1 HG eq_refl) as (Hg & o & Ho & HU & _).
    pose proof (rng6_sound G v2 HG) as Hr2. rewrite Hr in Hr2. cbn in Hr2.
    split; [exact Hg|]. exists (o + U E v2). cbn [ba_lo ba_hi ba_n ba_lin ba_s]. split; [lia|]. split; [|discriminate].
    rewrite U_SAlu. cbn [zalu_raw]. rewrite HU. unfold zcanon, M64. rewrite Zplus_mod_idemp_l. f_equal. lia.
  + destruct (addr_blk6 G gs v2) as [b2|] eqn:H2; [|discriminate].
    destruct (rng6 G v1) as [[l h]|] eqn:Hr1; [|discriminate]. injection H as <-.
    destruct (IHv2 b2 HG eq_refl) as (Hg & o & Ho & HU & _).
    pose proof (rng6_sound G v1 HG) as Hr2. rewrite Hr1 in Hr2. cbn in Hr2.
    split; [exact Hg|]. exists (o + U E v1). cbn [ba_lo ba_hi ba_n ba_lin ba_s]. split; [lia|]. split; [|discriminate].
    rewrite U_SAlu. cbn [zalu_raw]. rewrite HU. unfold zcanon, M64. rewrite Zplus_mod_idemp_r. f_equal. lia.
- destruct (addr_blk6 G gs v2) as [b2|] eqn:H2; [|discriminate].
  destruct (rng6 G v1) as [[l h]|] eqn:Hr1; [|discriminate]. injection H as <-.
  destruct (IHv2 b2 HG eq_refl) as (Hg & o & Ho & HU & _).
  pose proof (rng6_sound G v1 HG) as Hr2. rewrite Hr1 in Hr2. cbn in Hr2.
  split; [exact Hg|]. exists (o + U E v1). cbn [ba_lo ba_hi ba_n ba_lin ba_s]. split; [lia|]. split; [|discriminate].
  rewrite U_SAlu. cbn [zalu_raw]. rewrite HU. unfold zcanon, M64. rewrite Zplus_mod_idemp_r. f_equal. lia.
Qed.

(* the write [o, o + pl) fits: 0 <= o and o + pl <= the size's value *)
Theorem fits_sound : forall G gs v ba pl o, facts_ok E G -> ba_ok G gs v ba ->
  ba_lo ba <= o <= ba_hi ba -> (ba_lin ba = true -> o = lin_denot E (ba_r ba) + ba_c ba) ->
  fits G ba pl = true -> 0 <= o /\ o + U E pl <= U E (ba_s ba).
Proof.
intros G gs v ba pl o HG _ Ho Hlin H. unfold fits in H. apply andb_prop in H as [H0 H]. apply Z.leb_le in H0.
split; [lia|].
apply orb_prop in H as [H|H]; [apply orb_prop in H as [H|H]|].
- pose proof (same_base_sound G pl (ba_s ba) (ba_hi ba) HG H). lia.
- pose proof (rng6_sound G pl HG) as Hr. destruct (rng6 G pl) as [[l h]|]; [|discriminate].
  apply Z.leb_le in H. cbn in Hr. pose proof (lo_of_le G (ba_s ba) HG). lia.
- apply andb_prop in H as [Hb H]. specialize (Hlin Hb).
  destruct (lin_exact G pl) as [[lp cp]|] eqn:Hp; [|discriminate].
  destruct (lin_exact G (ba_s ba)) as [ls|] eqn:Hs; [|discriminate]. destruct ls as [ls cs].
  pose proof (le_check_sound G _ _ 0 HG H) as Hle. cbn [fst snd] in Hle.
  rewrite lin_merge_denot in Hle.
  rewrite (lin_exact_sound G pl lp cp HG Hp), (lin_exact_sound G _ ls cs HG Hs). lia.
Qed.
End e.

Print Assumptions rng6_sound.
Print Assumptions addr_blk6_sound.
Print Assumptions fits_sound.
Lemma lo_of_nonneg : forall G v, 0 <= lo_of G v.
Proof. intros G v. unfold lo_of. destruct (rng6 G v) as [[l h]|]; lia. Qed.

End NativeWorldImage.
