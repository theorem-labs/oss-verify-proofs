(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The store log carried into the knowledge by EngineF.v's [carryF] is YK0d.v's [carryG]
   ([carryF_eq]), entry for entry.

   WHY: both walks leave of each entry what the stores leave of it one after the other ([SL]);
   the tables of StoreTab.v only skip stores that do not change the entry. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab ApartSel StoreTab LogIdx EngineF.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
(* ==== carryF = carryG ==== *)
Section CarryEq.
Variable bc : bctx.
(* the reference: the entries that the stores [sfs], oldest first, leave of the entries [l] *)
Definition SL (sfs : list stf) (l : list kentry) : list kentry := chain_slow bc (map (slowsx bc) sfs) l.
Definition G1 (sf : stf) (K : kentry) : list kentry := g1cB bc (slowsx bc sf) K.
Fixpoint SPS (sfs : list stf) : list kentry := match sfs with [] => [] | sf :: newer => SPS newer ++ SL newer [sfK sf]
end.
Lemma SL_cons : forall sf r K, SL (sf :: r) [K] = SL r (G1 sf K).
Proof. intros. unfold SL, G1. cbn [map chain_slow flat_map]. rewrite app_nil_r. reflexivity. Qed.
Lemma SL_flat : forall sfs l, SL sfs l = flat_map (fun K => SL sfs [K]) l.
Proof. intros. apply chain_slow_flat. Qed.
Lemma SL_app : forall sfs l1 l2, SL sfs (l1 ++ l2) = SL sfs l1 ++ SL sfs l2.
Proof. intros. rewrite (SL_flat sfs (l1 ++ l2)), flat_map_app', <- !SL_flat. reflexivity. Qed.
Lemma SL_nil : forall sfs, SL sfs [] = [].
Proof. intros. rewrite SL_flat. reflexivity. Qed.
Lemma SL_skip : forall sf r K, G1 sf K = [K] -> SL (sf :: r) [K] = SL r [K].
Proof. intros sf r K H. rewrite SL_cons, H. reflexivity. Qed.
(* what one store leaves of an entry *)
Definition STOK (t : ntab) (sf : stf) : Prop :=
sf_n sf = Z.of_nat (sf_w sf) /\ sf_m sf = zlit64 (Z.of_nat (sf_w sf)) /\ sf_br sf = base_rangeB bc (a_base (sf_a sf))
/\ In (a_base (sf_a sf), sf_bid sf) (nt_bucket t (bkey (a_base (sf_a sf)))).
Definition P1 (sf : stf) (K : kentry) (same : bool) (br2 : option (Z * Z)) : pk_res :=
prune1pcK bc (sf_sp bc sf) (sf_a sf) (sf_w sf) (sf_v sf) K same br2.
Lemma P1_G1 : forall sf K kb, kbase K = Some kb ->
pk_list K (P1 sf K (expr_eqb kb (a_base (sf_a sf))) (base_rangeB bc kb)) = G1 sf K.
Proof.
intros sf K kb H. unfold P1. rewrite prune1pcK_B by (rewrite H; reflexivity). unfold G1, g1cB, slowsx, obrB.
cbn [sx_sp sx_a sx_w sx_v]. rewrite H. reflexivity.
Qed.
Lemma P1_G1_none : forall sf K, kbase K = None -> pk_list K (P1 sf K false None) = G1 sf K.
Proof.
intros sf K H. unfold P1. rewrite prune1pcK_B by (rewrite H; exact I). unfold G1, g1cB, slowsx, obrB.
cbn [sx_sp sx_a sx_w sx_v]. rewrite H. reflexivity.
Qed.
Lemma P1_same_sp : forall sp sf K kb br2, kbase K = Some kb ->
prune1pcK bc sp (sf_a sf) (sf_w sf) (sf_v sf) K true br2 = P1 sf K true br2.
Proof.
intros sp sf K kb br2 H.
unfold P1. destruct K; try discriminate H; repeat match goal with x : saddr |- _ => destruct x end; reflexivity.
Qed.
Lemma ktrim_keep : forall mk kb kk l0 k w, 0 < l0 < two64 -> k + Z.of_nat w <= kk \/ kk + l0 <= k ->
ktrim mk kb kk l0 k w = [mk (SA kb kk) (ELit l0)].
Proof.
intros mk kb kk l0 k w Hl H. unfold ktrim. change (2 ^ 64) with two64. rewrite (Z.mod_small l0 two64) by lia. cbv zeta.
destruct H as [H|H].
- replace (kk <? Z.min k (kk + l0)) with false by (symmetry; apply Z.ltb_ge; lia).
rewrite (Z.max_l kk (k + Z.of_nat w)) by lia. replace (kk <? kk + l0) with true by (symmetry; apply Z.ltb_lt; lia).
cbn [app]. replace (kk + l0 - kk) with l0 by lia. reflexivity.
- rewrite (Z.min_r k (kk + l0)) by lia. replace (kk <? kk + l0) with true by (symmetry; apply Z.ltb_lt; lia).
replace (Z.max kk (k + Z.of_nat w) <? kk + l0) with false by (symmetry; apply Z.ltb_ge; lia).
cbn [app]. replace (kk + l0 - kk) with l0 by lia. reflexivity.
Qed.
Lemma sapart_ok : forall t sf lo hi, STOK t sf -> sapart sf lo hi = true ->
a_off (sf_a sf) + Z.of_nat (sf_w sf) <= lo \/ hi <= a_off (sf_a sf).
Proof.
intros t sf lo hi (HN & _) H. unfold sapart in H. cbv zeta in H. rewrite HN in H.
destruct (Z.leb_spec (a_off (sf_a sf) + Z.of_nat (sf_w sf)) lo); [left; assumption|]. right. apply Z.leb_le. exact H.
Qed.
(* a store at the entry's base that does not meet it *)
Lemma P1_same_apart : forall sf K kb kk m br2, kbase K = Some kb -> kdescr K = Some (kb, kk, Some m) -> knorm K = true
->
(a_off (sf_a sf) + Z.of_nat (sf_w sf) <= kk \/ kk + m <= a_off (sf_a sf)) -> pk_list K (P1 sf K true br2) = [K].
Proof.
intros sf K kb kk m br2 HB HD HK H.
destruct K as [[b k] w' v|[b k] len|[b k] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[b k] len fc|[b k] len];
cbn [kbase kdescr] in HB, HD; try discriminate.
- injection HD as _ <- <-. unfold P1, prune1pcK. cbn [knorm] in HK. apply Nat.leb_le in HK.
rewrite zlit64_id in H by (unfold two64; lia).
replace ((k + Z.of_nat w' <=? a_off (sf_a sf)) || (a_off (sf_a sf) + Z.of_nat (sf_w sf) <=? k))%bool with true;
[reflexivity|].
symmetry. apply orb_true_iff. destruct H; [right|left]; apply Z.leb_le; lia.
- destruct len as [z| | | | | | |]; try discriminate. injection HD as _ <- <-. cbn [knorm] in HK.
destruct (Z.ltb_spec 0 z); [|discriminate]. apply Z.ltb_lt in HK. rewrite zlit64_id in H by lia.
unfold P1, prune1pcK. cbn [pk_list]. apply (ktrim_keep KZero); lia.
- destruct len as [z| | | | | | |]; try discriminate. injection HD as _ <- <-. rewrite zlit64_mod in H.
unfold P1, prune1pcK. cbv zeta. change (2 ^ 64) with two64.
replace ((k + z mod two64 <=? a_off (sf_a sf)) || (a_off (sf_a sf) + Z.of_nat (sf_w sf) <=? k))%bool with true;
[reflexivity|].
symmetry. apply orb_true_iff. destruct H; [right|left]; apply Z.leb_le; lia.
- destruct len as [z| | | | | | |]; try discriminate. injection HD as _ <- <-. cbn [knorm] in HK.
destruct (Z.ltb_spec 0 z); [|discriminate]. apply Z.ltb_lt in HK. rewrite zlit64_id in H by lia.
unfold P1, prune1pcK. cbn [pk_list]. apply (ktrim_keep (fun a n => KFill a n fc)); lia.
- destruct len as [z| | | | | | |]; try discriminate. injection HD as _ <- <-. cbn [knorm] in HK.
destruct (Z.ltb_spec 0 z); [|discriminate]. apply Z.ltb_lt in HK. rewrite zlit64_id in H by lia.
unfold P1, prune1pcK. cbn [pk_list]. apply (ktrim_keep KUnk); lia.
Qed.
(* a store at another base that a table says is apart *)
Lemma P1_diff_apart : forall sf K kb kk m, kbase K = Some kb -> kdescr K = Some (kb, kk, Some m) ->
APART3 bc (a_base (sf_a sf)) (a_off (sf_a sf)) (zlit64 (Z.of_nat (sf_w sf))) kb kk m -> P1 sf K false
(base_rangeB bc kb) = PKeep.
Proof.
intros sf K kb kk m HB HD H.
destruct K as [[b k] w' v|[b k] len|[b k] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[b k] len fc|[b k] len];
cbn [kbase kdescr] in HB, HD; try discriminate; injection HB as ->;
[| destruct len as [z| | | | | | |]; try discriminate ..]; injection HD as <- <-;
apply APART3_pc in H; unfold P1, prune1pcK, sf_sp; change (elen w') with (ELit (Z.of_nat w')) || idtac; rewrite H;
reflexivity.
Qed.
(* ---- a chain over the stores ---- *)
Definition KOK (K : kentry) (i : kinf) (kb : expr) (bid : positive) (br2 : option (Z * Z)) (sfs : list stf) : Prop :=
kbase K = Some kb /\ kdescr K = Some (kb, ki_k i, ki_m i) /\ (ki_nm i = true -> knorm K = true) /\ br2 = base_rangeB bc
kb
/\ (forall sf, In sf sfs -> Pos.eqb bid (sf_bid sf) = expr_eqb kb (a_base (sf_a sf))).
Definition ROWOK (r : row) (kb : expr) (sf : stf) : Prop :=
forall k2 n2, 0 <= n2 -> rfast r sf k2 n2 = true ->
APART3 bc (a_base (sf_a sf)) (a_off (sf_a sf)) (zlit64 (Z.of_nat (sf_w sf))) kb k2 n2.
Definition AOK (r : arow) (K : kentry) (kb : expr) (sf : stf) : Prop :=
match r with
| ARow r => ROWOK r kb sf
| AXRow x => xfast x sf = true -> P1 sf K false (base_rangeB bc kb) = PKeep
| ANo => True
end.
Lemma kdescr_len : forall K kb kk m, kdescr K = Some (kb, kk, Some m) -> 0 <= m.
Proof.
intros K kb kk m H. unfold kdescr in H.
repeat match type of H with context [match ?x with _ => _ end] => destruct x; try discriminate H end; injection H as _ _
<-; apply zlit64_bound.
Qed.
Lemma prune1f_ok : forall t sf K i kb bid br2 r sfs, STOK t sf -> In sf sfs -> KOK K i kb bid br2 sfs -> AOK r K kb sf
->
pk_list K (prune1f bc sf K i (Pos.eqb bid (sf_bid sf)) br2 r) = G1 sf K.
Proof.
intros t sf K i kb bid br2 r sfs HS HI (HB & HD & HN & Hbr & HE) HA. rewrite (HE _ HI).
rewrite <- (P1_G1 _ _ _ HB), <- Hbr.
unfold prune1f. destruct (expr_eqb kb (a_base (sf_a sf))) eqn:ES.
- match goal with |- pk_list K (if ?x then _ else _) = _ => destruct x eqn:EC end;
[|rewrite (P1_same_sp _ _ _ _ _ HB); reflexivity].
destruct (ki_nm i); [|discriminate]. destruct (ki_m i) as [m|]; [|discriminate].
symmetry. eapply P1_same_apart; [exact HB|exact HD|exact (HN eq_refl)|]. exact (sapart_ok _ _ _ _ HS EC).
- destruct (afast r sf i) eqn:EA; [|reflexivity]. unfold afast in EA. destruct r as [r|x|]; [| |discriminate].
+ destruct (ki_m i) as [m|] eqn:EM; [|discriminate]. cbn [AOK] in HA.
rewrite Hbr, (P1_diff_apart _ _ _ _ _ HB HD); [reflexivity|]. apply HA; [exact (kdescr_len _ _ _ _ HD)|exact EA].
+ destruct (ki_m i); [discriminate|]. cbn [AOK] in HA. rewrite Hbr, (HA EA). reflexivity.
Qed.
Lemma KOK_tl : forall K i kb bid br2 sf sfs, KOK K i kb bid br2 (sf :: sfs) -> KOK K i kb bid br2 sfs.
Proof. intros K i kb bid br2 sf sfs (A & B & C & D & E). repeat (split; [assumption|]). intros s Hs. apply E. right.
exact Hs. Qed.
Lemma AOK_piece : forall r K K' kb sf, AOK r K kb sf -> AOK (is_arow r) K' kb sf.
Proof. intros [r|x|] K K' kb sf H; [exact H|exact I|exact I]. Qed.
Lemma chain_pieces : forall (F : kentry -> list kentry) rest kb l,
(forall K', kbase K' = Some kb -> F K' = SL rest [K']) ->
flat_map (fun K' => match kbase K' with
| Some kb' => if expr_eqb kb' kb then F K' else chain_slow bc (map (slowsx bc) rest) [K']
| None => chain_slow bc (map (slowsx bc) rest) [K']
end) l = SL rest l.
Proof.
intros F rest kb l H. rewrite (SL_flat rest l). apply flat_map_ext. intros K'.
destruct (kbase K') as [kb'|] eqn:HB; [|reflexivity]. destruct (expr_eqb kb' kb) eqn:EQ; [|reflexivity].
apply p_expr_eqb_eq in EQ. subst kb'. apply H. exact HB.
Qed.
Lemma kpos_KOK : forall K' K i kb bid br2 sfs, KOK K i kb bid br2 sfs -> kbase K' = Some kb -> KOK K' (kpos K') kb bid
br2 sfs.
Proof.
intros K' K i kb bid br2 sfs (_ & _ & _ & D & E) HB. split; [exact HB|]. unfold kpos.
destruct (kdescr K') as [[[b k] m]|] eqn:HD.
- destruct (kdescr_kbase _ _ _ _ HD) as [HB'|(lo & hi & -> & _ & _)]; [|discriminate]. rewrite HB in HB'.
injection HB' as ->.
cbn [ki_k ki_m ki_nm]. split; [reflexivity|]. split; [exact (fun h => h)|]. split; assumption.
- rewrite (kdescr_None_kbase _ HD) in HB. discriminate.
Qed.
Lemma chainF_ok : forall t sfs K i kb bid br2 r, Forall (STOK t) sfs -> KOK K i kb bid br2 sfs ->
(forall sf, In sf sfs -> AOK r K kb sf) ->
chainF bc sfs K i kb bid br2 r = SL sfs [K].
Proof.
intros t sfs. induction sfs as [|sf rest IH]; intros K i kb bid br2 r HS HK HA; [reflexivity|].
apply Forall_cons_iff in HS as [H1 HS]. cbn [chainF].
pose proof (prune1f_ok t sf K i kb bid br2 r (sf :: rest) H1 (or_introl eq_refl) HK (HA sf (or_introl eq_refl))) as HP.
rewrite SL_cons, <- HP. destruct (prune1f bc sf K i (Pos.eqb bid (sf_bid sf)) br2 r) as [|l]; cbn [pk_list].
- apply IH; [exact HS|exact (KOK_tl _ _ _ _ _ _ _ HK)|]. intros s Hs. apply HA. right. exact Hs.
- apply (chain_pieces (fun K' => chainF bc rest K' (kpos K') kb bid br2 (is_arow r))). intros K' HB'.
apply IH; [exact HS|exact (kpos_KOK _ _ _ _ _ _ _ (KOK_tl _ _ _ _ _ _ _ HK) HB')|].
intros s Hs. apply (AOK_piece _ K). apply HA. right. exact Hs.
Qed.
(* [fl]: the stores of [sfs] that are not skipped, each with the stores after it *)
Inductive FLR (P : stf -> Prop) : list (stf * list stf) -> list stf -> Prop :=
| FLR_nil : FLR P [] []
| FLR_skip : forall fl sf sfs, P sf -> FLR P fl sfs -> FLR P fl (sf :: sfs)
| FLR_keep : forall fl sf sfs, FLR P fl sfs -> FLR P ((sf, sfs) :: fl) (sf :: sfs).
Lemma FLR_impl : forall (P Q : stf -> Prop) fl sfs, FLR P fl sfs -> (forall sf, In sf sfs -> P sf -> Q sf) -> FLR Q fl
sfs.
Proof.
intros P Q fl sfs H. induction H as [|fl sf sfs Hp H IH|fl sf sfs H IH]; intros HI.
- constructor.
- apply FLR_skip; [apply HI; [left; reflexivity|exact Hp]|]. apply IH. intros s Hs. apply HI. right. exact Hs.
- apply FLR_keep. apply IH. intros s Hs. apply HI. right. exact Hs.
Qed.
Lemma chainFF_ok : forall t K i kb bid br2 r fl sfs, FLR (fun sf => G1 sf K = [K]) fl sfs ->
Forall (STOK t) sfs -> KOK K i kb bid br2 sfs -> (forall sf, In sf sfs -> AOK r K kb sf) ->
chainFF bc fl K i kb bid br2 r = SL sfs [K].
Proof.
intros t K i kb bid br2 r fl sfs H. induction H as [|fl sf rest Hp H IH|fl sf rest H IH]; intros HS HK HA;
[reflexivity| |];
apply Forall_cons_iff in HS as [H1 HS].
- rewrite (SL_skip _ _ _ Hp). apply IH; [exact HS|exact (KOK_tl _ _ _ _ _ _ _ HK)|]. intros s Hs. apply HA. right.
exact Hs.
- cbn [chainFF].
pose proof (prune1f_ok t sf K i kb bid br2 r (sf :: rest) H1 (or_introl eq_refl) HK (HA sf (or_introl eq_refl))) as HP.
rewrite SL_cons, <- HP. destruct (prune1f bc sf K i (Pos.eqb bid (sf_bid sf)) br2 r) as [|l]; cbn [pk_list].
+ apply IH; [exact HS|exact (KOK_tl _ _ _ _ _ _ _ HK)|]. intros s Hs. apply HA. right. exact Hs.
+ apply (chain_pieces (fun K' => chainF bc rest K' (kpos K') kb bid br2 (is_arow r))). intros K' HB'.
apply (chainF_ok t); [exact HS|exact (kpos_KOK _ _ _ _ _ _ _ (KOK_tl _ _ _ _ _ _ _ HK) HB')|].
intros s Hs. apply (AOK_piece _ K). apply HA. right. exact Hs.
Qed.
Lemma P1_img0 : forall sf lo hi same br2, a_base (sf_a sf) = ELit 0 ->
P1 sf (KImg lo hi) same br2 = PRepl ((if Z.ltb lo (Z.min (a_off (sf_a sf)) hi) then
[KImg lo (Z.min (a_off (sf_a sf)) hi)] else [])
++ (if Z.ltb (Z.max lo (a_off (sf_a sf) + Z.of_nat (sf_w sf))) hi then
[KImg (Z.max lo (a_off (sf_a sf) + Z.of_nat (sf_w sf))) hi] else [])).
Proof. intros sf lo hi same br2 H. unfold P1, prune1pcK. rewrite H. reflexivity. Qed.
Lemma P1_img : forall sf lo hi same br2, is_lit0 (a_base (sf_a sf)) = false ->
P1 sf (KImg lo hi) same br2 = (if Z.ltb (hi - lo) (2 ^ 64) then
(if ranges_apart_pB bc (sf_sp bc sf) (a_base (sf_a sf)) (a_off (sf_a sf)) (elen (sf_w sf)) (ELit 0) lo (ELit (hi - lo))
then PKeep else PRepl [])
else PRepl []).
Proof.
intros sf lo hi same br2 H. unfold P1, prune1pcK. destruct (a_base (sf_a sf)) as [z| | | | | | |]; try reflexivity.
destruct z; [discriminate|reflexivity..].
Qed.
Lemma chainI_ok : forall t sfs lo hi r, Forall (STOK t) sfs -> (forall sf, In sf sfs -> ROWOK r (ELit 0) sf) ->
chainI bc sfs lo hi r = SL sfs [KImg lo hi].
Proof.
intros t sfs. induction sfs as [|sf rest IH]; intros lo hi r HS HA; [reflexivity|].
apply Forall_cons_iff in HS as [H1 HS]. assert (HA' : forall s, In s rest -> ROWOK r (ELit 0) s) by
(intros s Hs; apply HA; right; exact Hs).
cbn [chainI]. rewrite SL_cons, <- (P1_G1_none sf (KImg lo hi) eq_refl). destruct (is_lit0 (a_base (sf_a sf))) eqn:E0.
- rewrite (P1_img0 _ _ _ _ _ (is_lit0_true _ E0)). cbn [pk_list]. rewrite SL_app. destruct H1 as (HN & _). rewrite HN.
f_equal.
+ destruct (Z.ltb lo _); [apply IH; assumption|rewrite SL_nil; reflexivity].
+ destruct (Z.ltb _ hi); [apply IH; assumption|rewrite SL_nil; reflexivity].
- destruct (if hi - lo <? 2 ^ 64 then rfast r sf lo (zlit64 (hi - lo)) else false) eqn:EF; [|reflexivity].
rewrite (P1_img _ _ _ _ _ E0). destruct (hi - lo <? 2 ^ 64); [|discriminate].
assert (AP := HA sf (or_introl eq_refl) lo (zlit64 (hi - lo)) (proj1 (zlit64_bound _)) EF).
apply APART3_p in AP. unfold sf_sp. rewrite AP. cbn [pk_list]. apply IH; assumption.
Qed.
Lemma P1_img0_apart : forall t sf lo hi same br2, STOK t sf -> a_base (sf_a sf) = ELit 0 -> lo < hi -> sapart sf lo hi =
true ->
pk_list (KImg lo hi) (P1 sf (KImg lo hi) same br2) = [KImg lo hi].
Proof.
intros t sf lo hi same br2 HS H0 HL HA. rewrite (P1_img0 _ _ _ _ _ H0). cbn [pk_list].
destruct (sapart_ok _ _ _ _ HS HA) as [H|H].
- replace (lo <? Z.min (a_off (sf_a sf)) hi) with false by (symmetry; apply Z.ltb_ge; lia). rewrite Z.max_l by lia.
replace (lo <? hi) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
- rewrite Z.min_r by lia. replace (lo <? hi) with true by (symmetry; apply Z.ltb_lt; lia).
replace (Z.max lo (a_off (sf_a sf) + Z.of_nat (sf_w sf)) <? hi) with false by (symmetry; apply Z.ltb_ge; lia).
reflexivity.
Qed.
Lemma P1_img_apart : forall sf lo hi same br2, is_lit0 (a_base (sf_a sf)) = false -> hi - lo < 2 ^ 64 ->
APART3 bc (a_base (sf_a sf)) (a_off (sf_a sf)) (zlit64 (Z.of_nat (sf_w sf))) (ELit 0) lo (zlit64 (hi - lo)) ->
P1 sf (KImg lo hi) same br2 = PKeep.
Proof.
intros sf lo hi same br2 H0 HL AP. rewrite (P1_img _ _ _ _ _ H0).
replace (hi - lo <? 2 ^ 64) with true by (symmetry; apply Z.ltb_lt; exact HL).
apply APART3_p in AP. unfold sf_sp. rewrite AP. reflexivity.
Qed.
Lemma chainIF_ok : forall t fl sfs lo hi r, FLR (fun sf => G1 sf (KImg lo hi) = [KImg lo hi]) fl sfs ->
Forall (STOK t) sfs -> (forall sf, In sf sfs -> ROWOK r (ELit 0) sf) -> chainIF bc fl lo hi r = SL sfs [KImg lo hi].
Proof.
intros t fl sfs lo hi r H. induction H as [|fl sf rest Hp H IH|fl sf rest H IH]; intros HS HA; [reflexivity| |];
apply Forall_cons_iff in HS as [H1 HS]; assert (HA' : forall s, In s rest -> ROWOK r (ELit 0) s) by
(intros s Hs; apply HA; right; exact Hs).
- rewrite (SL_skip _ _ _ Hp). apply IH; assumption.
- cbn [chainIF]. cbv zeta. rewrite SL_cons, <- (P1_G1_none sf (KImg lo hi) eq_refl).
destruct (is_lit0 (a_base (sf_a sf))) eqn:E0.
+ pose proof (is_lit0_true _ E0) as E0'. match goal with |- (if ?x then _ else _) = _ => destruct x eqn:EA end.
{ destruct (Z.ltb_spec lo hi) as [HL|]; [|discriminate]. rewrite (P1_img0_apart _ _ _ _ _ _ H1 E0' HL EA). apply IH;
assumption. }
rewrite (P1_img0 _ _ _ _ _ E0'). cbn [pk_list]. rewrite SL_app. destruct H1 as (HN & _). rewrite HN. f_equal.
* match goal with |- context [if ?x then chainI _ _ _ _ _ else _] => destruct x end;
[apply (chainI_ok t); assumption|rewrite SL_nil; reflexivity].
* match goal with |- context [if ?x then chainI _ _ _ _ _ else _] => destruct x end;
[apply (chainI_ok t); assumption|rewrite SL_nil; reflexivity].
+ destruct (if hi - lo <? 2 ^ 64 then rfast r sf lo (zlit64 (hi - lo)) else false) eqn:EF; [|reflexivity].
destruct (Z.ltb_spec (hi - lo) (2 ^ 64)) as [HL|]; [|discriminate].
rewrite (P1_img_apart _ _ _ _ _ E0 HL (HA sf (or_introl eq_refl) lo (zlit64 (hi - lo)) (proj1 (zlit64_bound _)) EF)).
apply IH; assumption.
Qed.
(* ---- the tables ---- *)
Definition SBOK (t : ntab) (s : sbase) : Prop :=
In (sb_b s, sb_id s) (nt_bucket t (bkey (sb_b s))) /\ sb_br s = base_rangeB bc (sb_b s)
/\ FIOK bc (cls bc (sb_b s) (base_rangeB bc (sb_b s))) (sb_fs s) /\ FSOK bc (clsx bc (sb_b s) (base_rangeB bc (sb_b s)))
(sb_fsx s).
Lemma mk_sbases_ok : forall t d sfs acc, DOK (bc_fk bc) d -> Forall (STOK t) sfs -> Forall (SBOK t) acc -> Forall
(SBOK t) (mk_sbases bc d sfs acc).
Proof.
intros t d sfs. induction sfs as [|sf rest IH]; intros acc HD HS HA; [exact HA|].
apply Forall_cons_iff in HS as [(_ & _ & Hbr & HIn) HS]. cbn [mk_sbases].
destruct (existsb _ acc); [apply IH; assumption|].
apply IH; [exact HD|exact HS|]. constructor; [|exact HA]. unfold SBOK. cbn [sb_b sb_id sb_br sb_fs sb_fsx]. rewrite Hbr.
split; [exact HIn|]. split; [reflexivity|]. split; [apply mk_fidx_ok|]; apply mk_fsides_ok; exact HD.
Qed.
Lemma nt_id_base : forall t b1 b2 id, NTI bc t -> In (b1, id) (nt_bucket t (bkey b1)) -> In (b2, id)
(nt_bucket t (bkey b2)) -> b1 = b2.
Proof. intros t b1 b2 id HT H1 H2. apply p_expr_eqb_eq. rewrite <- (nt_same_eq _ _ _ _ _ _ HT H1 H2).
apply Pos.eqb_refl. Qed.
Lemma tab_get : forall (A : Type) (f : sbase -> A) sbs id x,
pt_get (fold_right (fun s t => pt_set (sb_id s) (f s) t) PTLeaf sbs) id = Some x -> exists s, In s sbs /\ sb_id s = id
/\ x = f s.
Proof.
intros A f sbs id x. induction sbs as [|s r IH]; cbn [fold_right]; [rewrite pt_get_leaf; discriminate|].
destruct (Pos.eq_dec id (sb_id s)) as [->|NE].
- rewrite pt_gss. intros H. injection H as <-. exists s. split; [left; reflexivity|]. split; reflexivity.
- rewrite pt_gso by exact NE. intros H. destruct (IH H) as (s' & H1 & H2). exists s'. split; [right; exact H1|exact H2].
Qed.
Lemma mk_row_ok : forall t d sbs kb sf, NTI bc t -> Forall (SBOK t) sbs -> STOK t sf -> ROWOK
(mk_row bc d sbs kb (base_rangeB bc kb)) kb sf.
Proof.
intros t d sbs kb sf HT HS (HN & HM & Hbr & HIn) k2 n2 Hn H. unfold rfast in H.
destruct (pt_get _ (sf_bid sf)) as [pd|] eqn:E; [|discriminate]. unfold mk_row in E. cbv zeta in E.
set (l1 := bkt d (dkey kb)) in E. set (l2 := bkt d xH) in E.
apply (tab_get _ (fun s => mk_pdescI bc (sb_fs s) (sb_b s) (sb_k s) (sb_br s) (mk_ctab bc kb (base_rangeB bc kb) l1)
(mk_ctab bc kb (base_rangeB bc kb) l2) kb (dkey kb) (base_rangeB bc kb))) in E as (s & Hs & Hid & ->).
apply (proj1 (Forall_forall _ _) HS) in Hs as (SIn & Sbr & Sfs & _). rewrite Hid in SIn.
rewrite (nt_id_base _ _ _ _ HT HIn SIn). rewrite Sbr in H. rewrite HM in H.
exact (mk_pdescI_ok _ _ _ (sb_k s) l1 l2 _ (dkey kb) Sfs _ _ _ _ (proj1 (zlit64_bound _)) Hn H).
Qed.
Lemma row_at_ok : forall t d sbs kb bid sf, NTI bc t -> Forall (SBOK t) sbs -> STOK t sf -> In (kb, bid)
(nt_bucket t (bkey kb)) ->
ROWOK (row_at (pt_map (fun bi => mk_row bc d sbs (bi_base bi) (bi_br bi)) (nt_info t)) bid) kb sf.
Proof.
intros t d sbs kb bid sf HT HS HF HIn. unfold row_at. rewrite pt_get_map. destruct HT as [HA HB].
destruct (HA _ _ _ HIn) as (_ & HI & _). rewrite HI. cbn [bi_base bi_br].
apply (mk_row_ok t); [split; assumption|exact HS|exact HF].
Qed.
Lemma mk_xrow_ok : forall t sbs K kb kk len sf, NTI bc t -> Forall (SBOK t) sbs -> STOK t sf -> is_lit_b len = false ->
(K = KZero (SA kb kk) len \/ K = KUnk (SA kb kk) len \/ (exists c, K = KFill (SA kb kk) len c) \/
(exists bk, K = KBlob (SA kb kk) len bk)) ->
AOK (AXRow (mk_xrow bc sbs kb kk len (base_rangeB bc kb))) K kb sf.
Proof.
intros t sbs K kb kk len sf HT HS (HN & HM & Hbr & HIn) HL HK H. unfold xfast in H.
destruct (pt_get _ (sf_bid sf)) as [l|] eqn:E; [|discriminate]. unfold mk_xrow in E.
apply (tab_get _ (fun s => mk_xivs bc (sb_fsx s) (sb_br s) kb kk len (base_rangeB bc kb))) in E as (s & Hs & Hid & ->).
apply (proj1 (Forall_forall _ _) HS) in Hs as (SIn & Sbr & _ & Sfs). rewrite Hid in SIn.
pose proof (nt_id_base _ _ _ _ HT HIn SIn) as EB. rewrite Sbr in H. rewrite <- EB in *. rewrite HN in H.
destruct (Z.ltb_spec (Z.of_nat (sf_w sf)) two63z) as [HW|]; [|discriminate]. cbv zeta in H.
pose proof (mk_xivs_ok _ _ _ _ _ _ _ _ Sfs HL HW H) as AP.
unfold P1, prune1pcK, sf_sp. destruct HK as [->|[->|[(c & ->)|(bk & ->)]]]; rewrite AP; reflexivity.
Qed.
Lemma entry_apart : forall t sf K kb kk m bid lo hi, STOK t sf -> NTI bc t -> In (kb, bid) (nt_bucket t (bkey kb)) ->
kdescr K = Some (kb, kk, Some m) -> kbase K = Some kb -> knorm K = true -> lo <= kk -> kk + m <= hi ->
bid = sf_bid sf -> sapart sf lo hi = true -> G1 sf K = [K].
Proof.
intros t sf K kb kk m bid lo hi HS HT HIn HD HB HN Hlo Hhi -> HA. pose proof HS as (_ & _ & _ & SIn).
rewrite <- (P1_G1 _ _ _ HB). rewrite (nt_id_base _ _ _ _ HT HIn SIn), p_expr_eqb_refl.
eapply P1_same_apart; [exact HB|exact HD|exact HN|].
pose proof (sapart_ok _ _ _ _ HS HA). lia.
Qed.
Lemma entry_table : forall t sf K kb kk m bid r, STOK t sf -> NTI bc t -> In (kb, bid) (nt_bucket t (bkey kb)) ->
kdescr K = Some (kb, kk, Some m) -> kbase K = Some kb -> Pos.eqb bid (sf_bid sf) = false ->
ROWOK r kb sf -> rfast r sf kk m = true -> G1 sf K = [K].
Proof.
intros t sf K kb kk m bid r HS HT HIn HD HB HE HR HA. pose proof HS as (_ & _ & _ & SIn).
rewrite <- (P1_G1 _ _ _ HB). rewrite <- (nt_same_eq _ _ _ _ _ _ HT HIn SIn), HE.
rewrite (P1_diff_apart _ _ _ _ _ HB HD); [reflexivity|]. apply HR; [exact (kdescr_len _ _ _ _ HD)|exact HA].
Qed.
(* ---- groups ---- *)
Lemma mk_flF_FLR : forall r g sfs, FLR (fun sf => gverdict r g sf = true) (mk_flF r g sfs) sfs.
Proof.
intros r g sfs. induction sfs as [|sf rest IH]; [constructor|]. cbn [mk_flF].
destruct (gverdict r g sf) eqn:E; [apply FLR_skip; assumption|apply FLR_keep; exact IH].
Qed.
Lemma gverdict_ok : forall t r g ei m K sf, STOK t sf -> NTI bc t -> EINF bc t K (Some ei) -> kbase K = Some (ei_kb ei)
-> ei_m ei = Some m ->
knorm K = true -> ROWOK r (ei_kb ei) sf -> inb g ei = true -> gverdict r g sf = true -> G1 sf K = [K].
Proof.
intros t r [[b obr] [glo ghi]] ei m K sf HS HT (HD & HIn & _) HB HM HN HR HI HV. rewrite HM in HD.
unfold inb in HI. rewrite HM in HI. apply andb_prop in HI as [HI H4]. apply andb_prop in HI as [HI H3].
apply andb_prop in HI as [H1 _].
apply Pos.eqb_eq in H1. subst b. apply Z.leb_le in H3. apply Z.leb_le in H4.
unfold gverdict in HV. destruct (Pos.eqb (ei_bid ei) (sf_bid sf)) eqn:E.
- apply Pos.eqb_eq in E. exact (entry_apart _ _ _ _ _ _ _ _ _ HS HT HIn HD HB HN H3 H4 E HV).
- apply (entry_table _ _ _ _ _ _ _ r HS HT HIn HD HB E HR). unfold rfast in *.
destruct (pt_get r (sf_bid sf)) as [pd|]; [|discriminate].
exact (fast_part _ _ _ _ _ _ _ H3 H4 HV).
Qed.
Lemma gverdict_img : forall t r g ei lo hi sf, STOK t sf -> NTI bc t -> EINF bc t (KImg lo hi) (Some ei) -> lo < hi ->
ROWOK r (ei_kb ei) sf -> inb g ei = true -> gverdict r g sf = true -> G1 sf (KImg lo hi) = [KImg lo hi].
Proof.
intros t r [[b obr] [glo ghi]] ei lo hi sf HS HT (HD & HIn & _) HL HR HI HV. cbn [kdescr] in HD.
unfold inb in HI. destruct (ei_m ei) as [m|] eqn:HM; [|discriminate].
destruct (Z.ltb_spec (hi - lo) (2 ^ 64)) as [HW|]; [|discriminate]. injection HD as Hkb Hk Hm.
rewrite <- Hkb, <- Hk, <- Hm in *.
apply andb_prop in HI as [HI H4]. apply andb_prop in HI as [HI H3]. apply andb_prop in HI as [H1 _].
apply Pos.eqb_eq in H1. subst b. apply Z.leb_le in H3. apply Z.leb_le in H4. pose proof HS as (_ & _ & _ & SIn).
rewrite <- (P1_G1_none sf (KImg lo hi) eq_refl). unfold gverdict in HV.
destruct (Pos.eqb (ei_bid ei) (sf_bid sf)) eqn:E.
- apply Pos.eqb_eq in E. rewrite E in HIn. pose proof (nt_id_base _ _ _ _ HT HIn SIn) as EB.
apply (P1_img0_apart t); [exact HS|symmetry; exact EB|exact HL|]. unfold sapart in *. cbv zeta in *.
rewrite zlit64_id in H4 by (unfold two64; lia).
destruct (Z.leb_spec (a_off (sf_a sf) + sf_n sf) glo); [replace (a_off (sf_a sf) + sf_n sf <=? lo) with true by
(symmetry; apply Z.leb_le; lia); reflexivity|].
apply Z.leb_le in HV. destruct (a_off (sf_a sf) + sf_n sf <=? lo); [reflexivity|]. apply Z.leb_le. lia.
- rewrite P1_img_apart; [reflexivity| |exact HW|].
+ destruct (is_lit0 (a_base (sf_a sf))) eqn:E0; [|reflexivity]. exfalso.
rewrite (nt_same_eq _ _ _ _ _ _ HT HIn SIn), (is_lit0_true _ E0) in E. discriminate.
+ apply HR; [exact (proj1 (zlit64_bound _))|]. unfold rfast in *.
destruct (pt_get r (sf_bid sf)) as [pd|]; [|discriminate].
exact (fast_part _ _ _ _ _ _ _ H3 H4 HV).
Qed.
(* ---- cells ---- *)
Definition OFFC (c : positive) (sf : stf) : Prop := c <> ckey (a_off (sf_a sf)) /\ c <> ckey
(a_off (sf_a sf) + sf_n sf - 1).
Lemma cell_apart : forall t sf k m, STOK t sf -> wok (sf_n sf) = true -> incell k m = true -> OFFC (ckey k) sf -> sapart
sf k (k + m) = true.
Proof.
intros t sf k m (HN & _) HW HC [H1 H2]. unfold wok in HW. destruct (Z.ltb_spec 0 (sf_n sf)); [|discriminate].
apply Z.leb_le in HW.
unfold incell in HC. destruct (Z.ltb_spec 0 m); [|discriminate]. apply Pos.eqb_eq in HC. apply ckey_inj in HC.
unfold sapart. cbv zeta. set (a := a_off (sf_a sf)) in *. set (n := sf_n sf) in *.
destruct (Z.leb_spec (a + n) k); [reflexivity|]. apply Z.leb_le.
destruct (Z.le_gt_cases (k + m) a) as [|G]; [assumption|exfalso].
assert (D : k / 8 = a / 8 \/ k / 8 = (a + n - 1) / 8).
{ Z.to_euclidean_division_equations. lia. }
destruct D as [D|D]; [apply H1|apply H2]; apply ckey_eq; exact D.
Qed.
(* ---- the stores among themselves ---- *)
Lemma sfK_KOK : forall t sf sfs, NTI bc t -> STOK t sf -> Forall (STOK t) sfs -> KOK (sfK sf) (sfI sf)
(a_base (sf_a sf)) (sf_bid sf) (sf_br sf) sfs.
Proof.
intros t sf sfs HT (HN & HM & Hbr & HIn) HS. unfold KOK, sfK, sfI. cbn [ki_k ki_m ki_nm]. rewrite HM.
destruct (sf_a sf) as [b k] eqn:EA. cbn [a_base a_off kbase kdescr knorm] in *.
split; [reflexivity|]. split; [reflexivity|]. split; [exact (fun h => h)|]. split; [exact Hbr|].
intros s Hs. apply (proj1 (Forall_forall _ _) HS) in Hs as (_ & _ & _ & SIn). exact (nt_same_eq _ _ _ _ _ _ HT HIn SIn).
Qed.
Lemma storesF_ok : forall t rs sfs, NTI bc t -> Forall (STOK t) sfs ->
(forall sf sf', In sf sfs -> In sf' sfs -> ROWOK (row_at rs (sf_bid sf)) (a_base (sf_a sf)) sf') -> storesF bc rs sfs =
SPS sfs.
Proof.
intros t rs sfs HT. induction sfs as [|sf newer IH]; intros HS HR; [reflexivity|].
apply Forall_cons_iff in HS as [H1 HS].
cbn [storesF SPS]. rewrite IH; [|exact HS|intros; apply HR; right; assumption]. f_equal.
apply (chainF_ok t); [exact HS|exact (sfK_KOK _ _ _ HT H1 HS)|]. intros s Hs.
apply HR; [left; reflexivity|right; exact Hs].
Qed.
Lemma storesM_ok : forall t r b sfs, NTI bc t -> Forall (STOK t) sfs ->
(forall sf, In sf sfs -> sf_bid sf = b /\ wok (sf_n sf) = true) ->
(forall sf sf', In sf sfs -> In sf' sfs -> ROWOK r (a_base (sf_a sf)) sf') ->
fst (storesM bc r sfs) = rev (SPS sfs) /\ forall c, FLR (OFFC c) (bkt (snd (storesM bc r sfs)) c) sfs.
Proof.
intros t r b sfs HT. induction sfs as [|sf newer IH]; intros HS HM HR.
{ split; [reflexivity|]. intros c. cbn [storesM snd]. unfold bkt. rewrite pt_get_leaf. constructor. }
apply Forall_cons_iff in HS as [H1 HS].
destruct (IH HS ltac:(intros; apply HM; right; assumption) ltac:(intros; apply HR; right; assumption)) as [IH1 IH2].
clear IH.
cbn [storesM SPS]. destruct (storesM bc r newer) as [rr tc]. cbn [fst snd] in IH1, IH2. cbv zeta. cbn [fst snd].
pose proof (sfK_KOK _ _ _ HT H1 HS) as HK.
assert (HA : forall s, In s newer -> AOK (ARow r) (sfK sf) (a_base (sf_a sf)) s) by
(intros s Hs; apply HR; [left; reflexivity|right; exact Hs]).
split.
- rewrite rev_append_rev, IH1, rev_app_distr. f_equal. f_equal.
destruct (incell (a_off (sf_a sf)) (sf_n sf)) eqn:EC; [|exact (chainF_ok _ _ _ _ _ _ _ _ HS HK HA)].
refine (chainFF_ok t _ _ _ _ _ _ _ _ _ HS HK HA).
eapply FLR_impl; [exact (IH2 _)|]. intros s Hs HO. pose proof (proj1 (Forall_forall _ _) HS s Hs) as HSs.
destruct (HM s (or_intror Hs)) as [Hb Hw]. destruct (HM sf (or_introl eq_refl)) as [Hb0 Hw0].
pose proof (cell_apart _ _ _ _ HSs Hw EC HO) as HA'. destruct HK as (KB & KD & KN & _).
destruct H1 as (HN1 & HM1 & _ & HIn1).
unfold wok in Hw0. destruct (Z.ltb_spec 0 (sf_n sf)); [|discriminate]. apply Z.leb_le in Hw0.
cbn [sfI ki_k ki_m] in KD. rewrite HM1, zlit64_id in KD by (rewrite <- HN1; unfold two64; lia).
eapply (entry_apart t s _ _ _ _ (sf_bid sf)); [exact HSs|exact HT|exact HIn1|exact KD|exact KB| |apply Z.le_refl|
|congruence|exact HA'].
+ apply KN. cbn [sfI ki_nm]. apply Nat.leb_le. lia.
+ rewrite HN1. apply Z.le_refl.
- intros c. rewrite bkt_add.
destruct (Pos.eqb_spec c (ckey (a_off (sf_a sf)))) as [->|N1]; [apply FLR_keep; apply IH2|].
destruct (Pos.eqb_spec c (ckey (a_off (sf_a sf) + sf_n sf - 1))) as [->|N2]; [apply FLR_keep; apply IH2|].
apply FLR_skip; [split; assumption|apply IH2].
Qed.
(* ---- the knowledge entries ---- *)
Section Entries.
Variables (t : ntab) (d : dctx) (sbs : list sbase) (sfs : list stf) (bnds : gtab) (ct : option (positive * cellt)).
Hypothesis HT : NTI bc t.
Hypothesis HB : Forall (SBOK t) sbs.
Hypothesis HS : Forall (STOK t) sfs.
Let rs := pt_map (fun bi => mk_row bc d sbs (bi_base bi) (bi_br bi)) (nt_info t).
Hypothesis HC : match ct with None => True | Some (b0, tc) =>
(forall sf, In sf sfs -> sf_bid sf = b0 /\ wok (sf_n sf) = true) /\ forall c, FLR (OFFC c) (bkt tc c) sfs end.
Lemma einf_KOK : forall K ei, EINF bc t K (Some ei) -> kbase K = Some (ei_kb ei) ->
KOK K (KI (ei_k ei) (ei_m ei) (knorm K)) (ei_kb ei) (ei_bid ei) (ei_br ei) sfs.
Proof.
intros K ei (HD & HIn & Hbr) HK. unfold KOK. cbn [ki_k ki_m ki_nm]. split; [exact HK|]. split; [exact HD|].
split; [exact (fun h => h)|].
split; [exact Hbr|]. intros s Hs. apply (proj1 (Forall_forall _ _) HS) in Hs as (_ & _ & _ & SIn).
exact (nt_same_eq _ _ _ _ _ _ HT HIn SIn).
Qed.
Lemma rs_ok : forall K ei sf, EINF bc t K (Some ei) -> In sf sfs -> ROWOK (row_at rs (ei_bid ei)) (ei_kb ei) sf.
Proof.
intros K ei sf (_ & HIn & _) Hs. apply (row_at_ok t); [exact HT|exact HB| |exact HIn].
exact (proj1 (Forall_forall _ _) HS _ Hs).
Qed.
Lemma entry1_ok : forall K ei m, EINF bc t K (Some ei) -> kbase K = Some (ei_kb ei) -> ei_m ei = Some m ->
entry1 bc sfs rs (mk_glF rs bnds sfs) ct K ei m = SL sfs [K].
Proof.
intros K ei m HE HK HM. pose proof (einf_KOK _ _ HE HK) as KO. rewrite HM in KO.
assert (RO : forall s, In s sfs -> AOK (ARow (row_at rs (ei_bid ei))) K (ei_kb ei) s) by
(intros s Hs; exact (rs_ok _ _ _ HE Hs)).
assert (FULL : chainF bc sfs K (KI (ei_k ei) (Some m) (knorm K)) (ei_kb ei) (ei_bid ei) (ei_br ei)
(ARow (row_at rs (ei_bid ei))) = SL sfs [K])
by exact (chainF_ok _ _ _ _ _ _ _ _ HS KO RO).
unfold entry1. cbv zeta. destruct (knorm K) eqn:HN.
2:{ exact FULL. }
match goal with |- match ?x with _ => _ end = _ => destruct x as [fl|] eqn:EC end.
{ destruct ct as [[b0 tc]|]; [|discriminate]. destruct (Pos.eqb_spec b0 (ei_bid ei)) as [->|]; [|discriminate].
destruct (incell (ei_k ei) m) eqn:EI; [|discriminate]. injection EC as <-. destruct HC as [HC1 HC2].
apply (chainFF_ok t _ _ _ _ _ _ _ sfs); [|exact HS|exact KO|intros; exact I].
eapply FLR_impl; [exact (HC2 _)|]. intros s Hs HO. pose proof (proj1 (Forall_forall _ _) HS s Hs) as HSs.
destruct (HC1 _ Hs) as [Hb Hw]. destruct HE as (HD & HIn & _). rewrite HM in HD.
apply (entry_apart t s K _ _ _ (ei_bid ei) _ _ HSs HT HIn HD HK HN (Z.le_refl _) (Z.le_refl _)); [congruence|].
exact (cell_apart _ _ _ _ HSs Hw EI HO). }
unfold mk_glF. rewrite pt_get_map. match goal with |- context [@pt_get ?A ?b ?x] => destruct (@pt_get A b x) as [g|]
end; [|exact FULL].
destruct (inb g ei) eqn:HI; [|exact FULL].
assert (GR : chainFF bc (mk_flF (row_at rs (fst (fst g))) g sfs) K (KI (ei_k ei) (Some m) true) (ei_kb ei) (ei_bid ei)
(ei_br ei)
(ARow (row_at rs (ei_bid ei))) = SL sfs [K]).
{ apply (chainFF_ok t); [|exact HS|exact KO|exact RO]. eapply FLR_impl; [apply mk_flF_FLR|]. intros s Hs HV. cbv beta in
HV.
assert (EG : fst (fst g) = ei_bid ei).
{ unfold inb in HI. rewrite HM in HI. destruct g as [[b o] [lo hi]]. apply andb_prop in HI as [HI _]. apply andb_prop in
HI as [HI _].
apply andb_prop in HI as [HI _]. apply Pos.eqb_eq in HI. exact HI. }
rewrite EG in HV.
exact (gverdict_ok t _ g ei m K s (proj1 (Forall_forall _ _) HS s Hs) HT HE HK HM HN (rs_ok _ _ _ HE Hs) HI HV). }
destruct (mk_flF (row_at rs (fst (fst g))) g sfs); exact GR.
Qed.
Lemma xr_of_ok : forall K ei sf, EINF bc t K (Some ei) -> kbase K = Some (ei_kb ei) -> In sf sfs -> AOK
(xr_of bc sbs K ei) K (ei_kb ei) sf.
Proof.
intros K ei sf (HD & HIn & Hbr) HK Hs. pose proof (proj1 (Forall_forall _ _) HS sf Hs) as HSs.
destruct K as [[b k] w' v|[b k] len|[b k] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[b k] len fc|[b k] len];
try exact I;
cbn [xr_of kdescr] in *; injection HD as -> -> _; destruct (is_lit_b len) eqn:EL; try exact I; rewrite Hbr;
apply (mk_xrow_ok t); try assumption; [left|right; right; right; exists bk|right; right; left; exists fc|right; left];
reflexivity.
Qed.
Lemma entriesF_ok : forall kn infos, Forall2 (EINF bc t) kn infos -> entriesF bc sbs sfs rs (mk_glF rs bnds sfs) ct kn
infos = SL sfs kn.
Proof.
intros kn infos HF. induction HF as [|K oi rest irest HK HF IH]; [rewrite SL_nil; reflexivity|].
change (K :: rest) with ([K] ++ rest). rewrite SL_app, <- IH. cbn [app entriesF]. destruct oi as [ei|].
- f_equal. pose proof HK as (HD & HIn & Hbr). destruct (kdescr_kbase _ _ _ _ HD) as [HB'|(lo & hi & -> & Hkb & Hk)].
+ assert (E : match K with KImg _ _ => False | _ => True end) by (destruct K; try exact I; discriminate).
transitivity (match ei_m ei with
| Some m => entry1 bc sfs rs (mk_glF rs bnds sfs) ct K ei m
| None => chainF bc sfs K (KI (ei_k ei) None (knorm K)) (ei_kb ei) (ei_bid ei) (ei_br ei) (xr_of bc sbs K ei)
end); [destruct K; try reflexivity; destruct E|]. clear E.
destruct (ei_m ei) as [m|] eqn:HM; [exact (entry1_ok _ _ _ HK HB' HM)|].
pose proof (einf_KOK _ _ HK HB') as KO. rewrite HM in KO. apply (chainF_ok t); [exact HS|exact KO|]. intros s Hs.
exact (xr_of_ok _ _ _ HK HB' Hs).
+ assert (RO : forall s, In s sfs -> ROWOK (row_at rs (ei_bid ei)) (ELit 0) s) by
(intros s Hs; rewrite <- Hkb; exact (rs_ok _ _ _ HK Hs)).
assert (FULL : chainI bc sfs lo hi (row_at rs (ei_bid ei)) = SL sfs [KImg lo hi]) by exact (chainI_ok t _ _ _ _ HS RO).
destruct (Z.ltb_spec lo hi) as [HL|]; [|exact FULL].
unfold mk_glF. rewrite pt_get_map. match goal with |- context [@pt_get ?A ?b ?x] => destruct (@pt_get A b x) as [g|]
end; [|exact FULL].
destruct (inb g ei) eqn:HI; [|exact FULL].
assert (GR : chainIF bc (mk_flF (row_at rs (fst (fst g))) g sfs) lo hi (row_at rs (ei_bid ei)) = SL sfs [KImg lo hi]).
{ apply (chainIF_ok t); [|exact HS|exact RO]. eapply FLR_impl; [apply mk_flF_FLR|]. intros s Hs HV. cbv beta in HV.
assert (EG : fst (fst g) = ei_bid ei).
{ unfold inb in HI. destruct (ei_m ei); [|discriminate]. destruct g as [[b o] [l h]]. apply andb_prop in HI as [HI _].
apply andb_prop in HI as [HI _].
apply andb_prop in HI as [HI _]. apply Pos.eqb_eq in HI. exact HI. }
rewrite EG in HV. exact (gverdict_img t _ g ei lo hi s (proj1 (Forall_forall _ _) HS s Hs) HT HK HL (rs_ok _ _ _ HK Hs)
HI HV). }
destruct (mk_flF (row_at rs (fst (fst g))) g sfs); exact GR.
- cbn [EINF] in HK. change (K :: entriesF bc sbs sfs rs (mk_glF rs bnds sfs) ct rest irest) with
([K] ++ entriesF bc sbs sfs rs (mk_glF rs bnds sfs) ct rest irest).
f_equal. assert (G : forall s, G1 s K = [K]).
{ intros s. rewrite <- (P1_G1_none _ _ (kdescr_None_kbase _ HK)).
destruct K as [[b k] w' v|[b k] len|[b k] len bk|lo hi|e' m'|e' lo' hi'|[eb ek] en|c1 m1 c2 m2|[b k] len fc|[b k] len];
try discriminate; reflexivity. }
clear - G. induction sfs as [|s r IH]; [reflexivity|]. rewrite (SL_skip _ _ _ (G s)). exact IH.
Qed.
End Entries.
(* ---- the old walk (EngineF.v's lemmas about it use no functional extensionality) ---- *)
Lemma STOK_SX : forall t sfs, Forall (STOK t) sfs -> Forall (SX_OK bc t) (map (slowsx bc) sfs).
Proof.
intros t sfs H. apply Forall_forall. intros sx Hx. apply in_map_iff in Hx as (sf & <- & Hs).
destruct (proj1 (Forall_forall _ _) H sf Hs) as (_ & _ & Hb & Hi). split; [exact Hi|]. split; [exact Hb|reflexivity].
Qed.
Lemma stores_part_slow : forall t sfs, NTI bc t -> Forall (STOK t) sfs -> stores_part bc (map (slowsx bc) sfs) = SPS
sfs.
Proof.
intros t sfs HT. induction sfs as [|sf newer IH]; intros HS; [reflexivity|]. inversion_clear HS as [|? ? H1 HN].
cbn [map stores_part SPS]. rewrite (IH HN). f_equal. pose proof (STOK_SX _ _ HN) as HX.
destruct (sfK_KOK t sf newer HT H1 HN) as (KB & _ & _ & Kbr & KE).
apply chainK2_slow; [apply Forall_forall; intros sx Hx; exact
(proj2 (proj2 (proj1 (Forall_forall _ _) HX sx Hx)))|symmetry; exact KB|].
split; [exact Kbr|]. apply Forall_forall. intros sx Hx. apply in_map_iff in Hx as (s & <- & Hs). exact (KE s Hs).
Qed.
(* ---- the store list ---- *)
Lemma stfs_go_snoc : forall l a w v t, stfs_go bc (l ++ [SE a w v]) t =
(let '(sfs, t1) := stfs_go bc l t in let '(q, t2) := intern bc t1 (a_base a) in let '(bid, bi) := q in
(sfs ++ [mk_stf a w v bid (bi_br bi)], t2)).
Proof.
intros l a w v. induction l as [|[a' w' v'] r IH]; intros t; cbn [app stfs_go].
- destruct (intern bc t (a_base a)) as [[bid bi] t2]. reflexivity.
- destruct (intern bc t (a_base a')) as [[bid' bi'] t1]. rewrite IH. destruct (stfs_go bc r t1) as [sfs t2].
destruct (intern bc t2 (a_base a)) as [[bid bi] t3]. reflexivity.
Qed.
Lemma mk_stxs_stfs : forall log t, mk_stxs bc log t = (let '(sfs, t') := mk_stfs bc log t in (map (slowsx bc) sfs, t')).
Proof.
intros log t. unfold mk_stfs. rewrite rev_append_rev, app_nil_r. induction log as [|[a w v] older IH]; [reflexivity|].
cbn [mk_stxs rev]. rewrite IH, stfs_go_snoc. destruct (stfs_go bc (rev older) t) as [sfs t1].
destruct (intern bc t1 (a_base a)) as [[bid bi] t2]. rewrite map_app. reflexivity.
Qed.
Lemma STOK_mono : forall t t' sf, (forall k p, In p (nt_bucket t k) -> In p (nt_bucket t' k)) -> STOK t sf -> STOK t'
sf.
Proof. intros t t' sf Hm (A & B & C & D). split; [exact A|]. split; [exact B|]. split; [exact C|]. apply Hm. exact D.
Qed.
Lemma stfs_go_ok : forall l t sfs t', NTI bc t -> stfs_go bc l t = (sfs, t') ->
NTI bc t' /\ Forall (STOK t') sfs /\ (forall k p, In p (nt_bucket t k) -> In p (nt_bucket t' k)).
Proof.
intros l. induction l as [|[a w v] r IH]; intros t sfs t' HT H; cbn [stfs_go] in H.
- injection H as <- <-. split; [exact HT|]. split; [constructor|]. intros; assumption.
- destruct (intern bc t (a_base a)) as [[bid bi] t1] eqn:EI. destruct (stfs_go bc r t1) as [sfs1 t2] eqn:EG.
injection H as <- <-.
destruct (intern_ok _ _ _ _ _ _ HT EI) as (HT1 & -> & HIn & Hm1). destruct (IH _ _ _ HT1 EG) as (HT2 & HS & Hm2).
split; [exact HT2|]. split; [|intros k p Hp; apply Hm2; apply Hm1; exact Hp].
constructor; [|exact HS]. unfold STOK, mk_stf. cbn [sf_n sf_w sf_m sf_br sf_a sf_bid bi_br].
repeat (split; [reflexivity|]). apply Hm2. exact HIn.
Qed.
Lemma mono_id_ok : forall sfs b, mono_id sfs = Some b -> forall sf, In sf sfs -> sf_bid sf = b /\ wok (sf_n sf) = true.
Proof.
intros sfs b H sf Hs. destruct sfs as [|s0 r]; [discriminate|]. unfold mono_id in H.
destruct (forallb _ (s0 :: r)) eqn:E in H; [|discriminate]. injection H as <-. rewrite forallb_forall in E.
specialize (E sf Hs). cbv beta in E.
destruct (Pos.eqb_spec (sf_bid sf) (sf_bid s0)); [|discriminate]. split; assumption.
Qed.
End CarryEq.
Theorem carryF_eq : forall fk log kn, carryF (mkbc fk) (mk_dctx fk) log kn = carryG (mkbc fk) log kn.
Proof.
intros fk log kn. unfold carryF, carryG. rewrite mk_stxs_stfs.
destruct (mk_stfs (mkbc fk) log nt_empty) as [sfs t0] eqn:E.
destruct (stfs_go_ok _ _ _ _ _ (NTI_empty _) E) as (HT0 & HS0 & _).
destruct (scan_entries (mkbc fk) kn t0 gst_empty) as [[infos t1] gs] eqn:ES.
destruct (scan_entries_ok _ _ _ _ _ _ _ HT0 ES) as (HT1 & Hm & HF).
assert (HS1 : Forall (STOK (mkbc fk) t1) sfs) by (apply Forall_impl with (P := STOK (mkbc fk) t0);
[intros sf; apply STOK_mono; exact Hm|exact HS0]).
rewrite (stores_part_slow _ _ _ HT0 HS0), (entriesG_slow _ _ _ _ _ _ HT1 (STOK_SX _ _ _ HS1) HF).
assert (HB : Forall (SBOK (mkbc fk) t1) (mk_sbases (mkbc fk) (mk_dctx fk) sfs [])) by
(apply mk_sbases_ok; [apply mk_dctx_ok|exact HS1|constructor]).
assert (RO : forall sf sf', In sf sfs -> In sf' sfs -> ROWOK (mkbc fk)
(row_at (pt_map (fun bi => mk_row (mkbc fk) (mk_dctx fk) (mk_sbases (mkbc fk) (mk_dctx fk) sfs []) (bi_base bi)
(bi_br bi))
(nt_info t1)) (sf_bid sf)) (a_base (sf_a sf)) sf').
{ intros sf sf' H H'. apply (proj1 (Forall_forall _ _) HS1) in H as (_ & _ & _ & SIn). apply
(proj1 (Forall_forall _ _) HS1) in H'.
exact (row_at_ok _ _ _ _ _ _ _ HT1 HB H' SIn). }
destruct (mono_id sfs) as [b0|] eqn:EM.
- pose proof (mono_id_ok _ _ EM) as HM.
assert (HM0 : exists s0, In s0 sfs /\ sf_bid s0 = b0).
{ destruct sfs as [|s0 r]; [discriminate|]. exists s0. split; [left; reflexivity|]. exact
(proj1 (HM s0 (or_introl eq_refl))). }
destruct HM0 as (s0 & Hs0 & Hb0).
match goal with |- context [storesM _ ?r _] => assert (HX := storesM_ok (mkbc fk) t1 r b0 sfs HT1 HS1 HM) end.
destruct (storesM (mkbc fk) _ sfs) as [rr ct]. cbn [fst snd] in HX. destruct HX as [H1 H2].
{ intros sf sf' H H'. rewrite <- (proj1 (HM _ H)). exact (RO _ _ H H'). }
rewrite rev_append_rev, H1, rev_involutive. f_equal. apply (entriesF_ok _ t1);
[exact HT1|exact HB|exact HS1|split; assumption|exact HF].
- rewrite (storesF_ok (mkbc fk) t1 _ _ HT1 HS1 RO). f_equal.
apply (entriesF_ok _ t1); [exact HT1|exact HB|exact HS1|exact I|exact HF].
Qed.
Corollary carryKF_eq : forall fk log kn, (carryKF (mkbc fk) (mk_dctx fk) log kn, @nil sidecond, @nil bool) = carryK
(mkbc fk) log kn [].
Proof. intros fk log kn. unfold carryKF, carryK. destruct log; [reflexivity|]. rewrite carryF_eq. reflexivity. Qed.
