(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YO0y.v, with its module paths changed. *)
(* Modified by Trevor Hansen, 2026-11: copied from projects/zlib/checksum_fuzzer/proofs/lib/Reusable/YO0y.v for ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the refused munmap branch keeps the region). *)
(* Modified by Trevor Hansen, 2026-11: made from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0y.v: its malloc_spec adapted to establish REL in the malloc postcondition in the ZERO12V proof. *)
(* Modified by Trevor Hansen, 2026-11: refine the Bal7a/Bal7h/Bal7i structural
   resource proofs with a small-mapping invariant and an independent request
   count. Draft component for the new FFmpeg image, not a decoder certificate. *)
(* Modified by Trevor Hansen, 2026-11: refined the malloc proof with a bound on large mapped regions for ZERO12V, from projects/ffmpeg/ffmpeg_AV_CODEC_ID_ADPCM_IMA_WAV_fuzzer/proofs/lib/Reusable/YO0y.v at 4da4174b41671c832434f65bed076a528b50d017. *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK15 YM06 YM02 YM05 YO0i YO0f YO0g YO0h YO0w YO0s YO11 YO15 YO12 YO0z YO14 YO0u YO0q YO0v YO0t YO0x YO0e.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import YO0d YO05 YO02 YO03 YO0p YO0j YO0m YO0l YO0n YO0k YO0o.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import ResA Bal2 Bal3 Bal6b Bal7a Bal7b Bal7c Bal7d Bal7e Bal7f Bal7g Bal7h Bal7i.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section Budget.
Context {fx : PropExec.FPState} {rc : YM05.RunCeil}.

Definition SMALL_LIMIT : Z := 2 ^ 20.
Definition small_maps (s : astate) : Prop :=
  forall g a, MT s g = Some (MUsed a) -> am_sc a < 48 ->
    am_maplen a * PGSZ <= SMALL_LIMIT.
Definition bigb (rg : region) : bool := rg_live rg && is_map rg && (SMALL_LIMIT <? rg_len rg).
Definition f_bigc (rg : region) : Z := if bigb rg then 1 else 0.
Definition big_count (s : astate) : Z := rsum f_bigc (st_regions s).
Definition lbi (s : astate) : list nat :=
  List.filter (fun k => match region_of s k with Some rg => bigb rg | None => false end)
    (seq 0 (length (st_regions s))).
Definition user_groups (s : astate) : list sptr := map (fun e => fst (snd e)) (ublist s).

Lemma small_maps_init : small_maps init_state.
Proof. intros g a H. discriminate H. Qed.
Lemma small_maps_metas s s' : st_metas s' = st_metas s -> small_maps s -> small_maps s'.
Proof. intros E H g a M C. apply (H g a); [unfold MT in *; rewrite E in M; exact M | exact C]. Qed.
Lemma small_maps_RM K s s' : small_maps s -> RM K s s' ->
  (forall g a, In g K -> MT s' g = Some (MUsed a) -> 48 <= am_sc a) -> small_maps s'.
Proof.
intros HS (HM & _) HX g a HA HC.
destruct (in_dec sptr_eq_dec g K) as [HIN|HOUT]; [pose proof (HX g a HIN HA); lia|].
pose proof (HM g HOUT) as HR. rewrite HA in HR.
destruct (MTrel_used_back _ _ HR) as (a0 & H0 & (EM & EL & EC & _) & _).
pose proof (HS g a0 H0 ltac:(lia)). lia.
Qed.
Lemma small_maps_R1 s s' : small_maps s -> R1 [] s s' -> small_maps s'.
Proof. intros HS [HR _]. eapply small_maps_RM; [exact HS|exact HR|]. intros g a []. Qed.
Lemma small_maps_SmB s s' : small_maps s -> SmB s s' -> small_maps s'.
Proof.
intros HS (_ & _ & _ & _ & HB) g a HA HC.
destruct (HB g a HA) as (a0 & H0 & (EM & EL & EC & _) & _).
pose proof (HS g a0 H0 ltac:(lia)). lia.
Qed.
Lemma free_small_maps p s : WF s -> small_maps s ->
  leaves (fun r => small_maps (snd r)) (free (Some p) s).
Proof.
intros HW HS. eapply leaves_mono; [|exact (Bal7b.L_free p s (proj1 (inv_keys HW)))].
intros [u s'] [HB _]. cbn [snd] in *. exact (small_maps_SmB s s' HS HB).
Qed.

Lemma small_maps_REL c Lb s s' :
  WF s -> WF s' -> MO s -> small_maps s -> Lb <= SMALL_LIMIT ->
  REL [] c Lb s s' -> small_maps s'.
Proof.
intros HW HW' HMO HS HLB (HU & _ & HM & _) g a HA HC.
assert (HUA : usedX [] s' g a) by (apply usedX_nil_MT; exact HA).
destruct (Z_lt_ge_dec 0 (am_maplen a)) as [HMAP|HMAP]; [|unfold SMALL_LIMIT, PGSZ; lia].
pose proof (inv_groups HW' g a HUA) as (_ & _ & _ & _ & GP & _).
destruct (GP HMAP) as (r & rg & EP & ER & EK & EL & ES & _).
destruct (HM r rg ER EL EK) as [(rg0 & ER0 & EK0 & EL0 & EN) | (_ & HSIZE)]; [|lia].
destruct (HMO r rg0 ER0 EK0 EL0) as (g0 & a0 & HU0 & HMP0 & HP0).
destruct (HU g0 a0 HU0) as (a1 & HU1 & (EM & EML & ESC & ELS)).
assert (HMP1 : 0 < am_maplen a1) by lia.
assert (HPR : prid (am_mem a) = prid (am_mem a1)) by (rewrite EP, EM; cbn; symmetry; exact HP0).
pose proof (inv_maps HW' g a g0 a1 HUA HU1 HMAP HMP1 HPR) as ->.
pose proof (usedX_fun _ _ _ _ _ HUA HU1) as <-.
pose proof (HS g0 a0 (proj1 (usedX_MT _ _ _ _ HU0)) ltac:(lia)). lia.
Qed.

Lemma malloc_small_maps s n : WF s -> NR s -> MO s -> small_maps s -> 0 <= n ->
  leaves (fun r => small_maps (snd r)) (malloc n s).
Proof.
intros HI HNR HMO HS HN. apply itok_leaves.
assert (HNRX : NRX [] s) by (intros g HG; exfalso; exact (HNR g HG)).
destruct (Z_le_gt_dec MMAP_THRESHOLD n) as [HLARGE|HSMALL].
2:{ apply (malloc_spec7 SMALL_LIMIT U0 s n).
    - unfold SMALL_LIMIT. lia.
    - intros H; lia.
    - exact HI.
    - exact HNRX.
    - exact HN.
    - intros [p s'] [[HI' HP] HR]. cbn [snd] in *.
      exact (small_maps_REL 130 SMALL_LIMIT s s' HI HI' HMO HS ltac:(lia) HR). }
unfold malloc. destruct (size_overflows n) eqn:EOV.
{ apply itok_ret. exact HS. }
replace (MMAP_THRESHOLD <=? n) with true by (symmetry; apply Z.leb_le; exact HLARGE).
mbinds. apply itok_ask.
{ cbn [req_ok]. unfold size_overflows in EOV. apply Z.leb_gt in EOV. unfold IB, UNIT; lia. }
intros z _. msimp. destruct (z =? 0); cbn [negb].
{ apply itok_ret. exact HS. }
mbinds. eapply new_region_spec; [exact HI | | reflexivity | pose proof (page_round_ge (n + IB + UNIT)); unfold IB, UNIT in *; lia].
intros s1 HI1 ES1. msimp.
set (r := length (st_regions s)).
assert (HR1 : region_of s1 r = Some (mkRegion RkMap (page_round (n + IB + UNIT)) [] true)).
{ rewrite ES1. apply region_of_app_new. }
assert (SM1 : small_maps s1) by (apply (small_maps_metas s s1); [rewrite ES1; reflexivity | exact HS]).
assert (EU1 : forall q a, usedX [] s1 q a <-> usedX [] s q a) by (intros; rewrite ES1; unfold usedX, MTX, MT; cbn; tauto).
assert (NR1 : NRX [] s1) by (intros q HQ; apply HNRX; rewrite ES1 in HQ; unfold MT in *; cbn in HQ; exact HQ).
mbinds. apply (itok_with _ _ _ (presR_step_seq s1)).
eapply step_seq_spec; [exact HI1|]. intros s2 HI2 (EM2 & EA2 & ER2 & EU2 & EC2 & _) RR2. msimp. cbn [fst snd] in *.
assert (SM2 : small_maps s2) by (apply (small_maps_metas s1 s2 EM2 SM1)).
assert (HR2 : region_of s2 r = Some (mkRegion RkMap (page_round (n + IB + UNIT)) [] true)) by (unfold region_of in *; rewrite ER2; exact HR1).
assert (UU2 : forall q a, usedX [] s2 q a <-> usedX [] s q a) by (intros; rewrite <- EU1; unfold usedX, MTX, MT; rewrite EM2; tauto).
assert (FRESH : forall q a, usedX [] s q a -> (prid (am_mem a) < r)%nat).
{ intros q a HU. exact (used_group_prid_lt _ _ _ _ q a HI HU). }
pose proof (page_round_ge (n + IB + UNIT)) as PR1. pose proof (page_round_mod (n + IB + UNIT)) as PR2.
assert (NR2 : NRX [] s2) by exact (NRX_R1 [] [] s1 s2 NR1 RR2 (fun q H => match H with end)).
mbinds. apply (itok_with _ _ _ (RM_alloc_meta s2)).
eapply itok_mono; [|exact (alloc_meta_ext [] None U0 s2 HI2 NR2)].
intros [og s3] HAM HRM. cbn [fst snd omk] in HRM. destruct og as [g|]; cbn [AMX] in HAM.
- destruct HAM as (HI3 & NX & KG & MG & (EA3 & EU3 & ERG3 & LEN3 & EC3) & UU3 & UB3 & HHK). msimp.
  assert (SM3 : small_maps s3).
  { eapply (small_maps_RM [g] s2 s3 SM2 HRM). intros q a [EQ|[]] HU. subst q. destruct MG as [MG|MG]; rewrite MG in HU; discriminate. }
  set (maplen := page_round (n + IB + UNIT) / 4096).
  assert (HML : page_round (n + IB + UNIT) = maplen * PGSZ).
  { subst maplen. rewrite Z.mul_comm. unfold PGSZ. pose proof (Z_div_mod_eq_full (page_round (n + IB + UNIT)) 4096). unfold PGSZ in PR2. lia. }
  mbinds. change (mkAMeta None None (SP r 0) 0 0 0 63 (page_round (n + IB + UNIT) / 4096) 0 [slot_zero]) with (direct_am r maplen).
  eapply install_direct_spec; [exact HI3 | exact NX | apply ERG3; [exact HR2 | reflexivity] | reflexivity | reflexivity | exact HML | | |].
  { unfold MMAP_THRESHOLD, IB, UNIT, PGSZ in *. nia. }
  { intros q a HU HP. apply UU3, UU2 in HU. pose proof (FRESH q a HU). lia. }
  intros s4 ES4 HI4 U4 UB4. msimp.
  assert (SM4 : small_maps s4).
  { eapply (small_maps_RM [g] s3 s4 SM3); [rewrite ES4; exact (proj1 (R1_upd _ _ _))|].
    intros q a [EQ|[]] HU. subst q. rewrite ES4, MT_upd_same in HU. injection HU as <-. cbn. lia. }
  mbinds. apply itok_get. msimp. mbinds. apply itok_put. msimp.
  pose proof (inv_ctx HI4) as (_ & _ & _ & _ & _ & _ & _ & _ & C9 & _).
  set (s5 := set_mmap_counter _ s4).
  assert (HI5 : Inv [] (Some (g, 0)) U0 s5) by (apply Inv_set_mmap_counter; [exact HI4 | apply land32_range; lia]).
  assert (U5 : usedX [] s5 g (direct_am r maplen)) by (unfold usedX, MTX, MT in *; subst s5; cbn; exact U4).
  assert (SM5 : small_maps s5) by (apply (small_maps_metas s4 s5); [reflexivity | exact SM4]).
  assert (HSTR : stride_of (direct_am r maplen) = maplen * 4096 - UNIT).
  { unfold stride_of, direct_am. cbn [am_last am_maplen am_sc Z.eqb andb].
    destruct (maplen =? 0) eqn:E; [apply Z.eqb_eq in E; unfold PGSZ, MMAP_THRESHOLD, UNIT, IB in *; nia | reflexivity]. }
  mbinds. eapply (enframe_spec [] U0 s5 g 0 n _ FUser (direct_am r maplen));
  [exact HI5 | exact U5 | exact HN | rewrite HSTR; unfold PGSZ, UNIT, IB in *; lia | apply land32_range; lia | discriminate | auto | cbn; lia |].
  intros off s6 hdr HOFF HFIT HH ES6 HI6. msimp. apply itok_ret.
  eapply (small_maps_RM [g] s5 s6 SM5); [rewrite ES6; exact (proj1 (R1_upd _ _ _))|].
  intros q a [EQ|[]] HU. subst q. rewrite ES6, MT_upd_same in HU. injection HU as <-. cbn. lia.
- destruct HAM as (HI3 & (EA3 & EU3 & ERG3 & LEN3 & EC3) & UU3 & UB3 & HH3 & HK3). msimp.
  assert (SM3 : small_maps s3) by (eapply small_maps_RM; [exact SM2|exact HRM|intros q a []]).
  mbinds. apply itok_ask.
  { cbn [req_ok]. exists (mkRegion RkMap (page_round (n + IB + UNIT)) [] true). cbn [rg_kind rg_live rg_len].
    split; [apply ERG3; [exact HR2 | reflexivity]|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [unfold IB, UNIT; lia|].
    apply Forall_forall. intros [q a] HU HM. cbn [snd] in *.
    apply (used_metas_iff s3 q a (proj1 (inv_keys HI3))) in HU.
    assert (HU0 : usedX [] s q a) by (apply UU2, UU3; exact HU).
    pose proof (FRESH q a HU0). lia. }
  intros z' _. msimp.
  assert (HR3 : region_of s3 r = Some (mkRegion RkMap (page_round (n + IB + UNIT)) [] true)) by (apply ERG3; [exact HR2 | reflexivity]).
  mbinds. eapply upd_region_kill_spec; [exact HI3 | exact HR3 | reflexivity | |].
  { intros q a HU _. apply UU3, UU2 in HU. pose proof (FRESH q a HU). lia. }
  intros s4 HI4 EM4 HH4. msimp. apply itok_ret. exact (small_maps_metas s3 s4 EM4 SM3).
Qed.

Lemma user_groups_len s : WF s -> length (user_groups s) = length (user_blocks s).
Proof. intros HW. unfold user_groups. rewrite length_map, (user_blocks_ublist s (proj1 (inv_keys HW))), length_map. reflexivity. Qed.

Lemma large_map_user s g a k rg : WF s -> small_maps s -> usedX [] s g a ->
  0 < am_maplen a -> prid (am_mem a) = k -> region_of s k = Some rg ->
  SMALL_LIMIT < rg_len rg -> In g (user_groups s).
Proof.
intros HW HS HU HM HK HR HB.
pose proof (usedX_MT _ _ _ _ HU) as [MG _].
pose proof (inv_groups HW g a HU) as (GM & GML & GSL & GC & GMP & GNS).
assert (SZ : rg_len rg = am_maplen a * PGSZ).
{ destruct (GMP HM) as (r0 & rg0 & EM & ER & EK & EL & ES & _).
  rewrite EM in HK. cbn [prid] in HK. subst r0. rewrite HR in ER. injection ER as <-. exact ES. }
assert (HC : ~ am_sc a < 48) by (intro C; pose proof (HS g a MG C); lia).
destruct GC as [(C63 & HL & HMAP & HAV & HFR & HF) | (CS & _)]; [|lia].
destruct HF as [E | (fr & EFR & EKIND & HSIZE)]; [discriminate E|].
unfold user_groups. apply List.in_map_iff.
exists ((padd (slot_start a 0) (UNIT * fr_off fr), fr_n fr), (g, 0)). split; [reflexivity|].
unfold ublist. apply List.in_flat_map. exists g. split; [exact (MT_Some_In_keys _ _ _ MG)|].
unfold ucontrib. rewrite MG. unfold blocks_of. apply List.in_flat_map. exists 0.
split; [apply in_zseq0; lia|]. unfold slot_block. rewrite EFR, EKIND. left. reflexivity.
Qed.

Lemma rsum_bool_count (p : region -> bool) l :
  rsum (fun rg => if p rg then 1 else 0) l =
  Z.of_nat (length (List.filter (fun k => match nth_error l k with Some rg => p rg | None => false end) (seq 0 (length l)))).
Proof.
induction l as [|r l IH]; [reflexivity|]. rewrite rsum_cons, IH.
cbn [length seq]. rewrite <- seq_shift. cbn [List.filter nth_error]. rewrite filter_map_S.
cbn [nth_error]. destruct (p r); cbn [length]; rewrite ?length_map; lia.
Qed.
Lemma big_count_lbi s : big_count s = Z.of_nat (length (lbi s)).
Proof. unfold big_count, lbi, region_of, f_bigc. apply rsum_bool_count. Qed.
Lemma big_count_users s : WF s -> MO s -> small_maps s -> big_count s <= Z.of_nat (length (user_blocks s)).
Proof.
intros HW HMO HS. rewrite big_count_lbi, <- (user_groups_len s HW).
apply Nat2Z.inj_le. rewrite <- (length_map (xr s) (user_groups s)).
apply NoDup_incl_length; [apply NoDup_filter, seq_NoDup|].
intros k HK. apply List.filter_In in HK as [_ HK].
destruct (region_of s k) as [rg|] eqn:ER; [|discriminate].
unfold bigb in HK. apply andb_true_iff in HK as [HK HLEN].
apply andb_true_iff in HK as [HL HMAP]. apply Z.ltb_lt in HLEN.
assert (KK : rg_kind rg = RkMap) by (unfold is_map in HMAP; destruct (rg_kind rg); congruence).
destruct (HMO k rg ER HL KK) as (g & a & HU & HM & HP).
apply List.in_map_iff. exists g. split.
- unfold xr. rewrite (proj1 (usedX_MT _ _ _ _ HU)). exact HP.
- exact (large_map_user s g a k rg HW HS HU HM HP ER HLEN).
Qed.
Lemma rsum_mul c f l : rsum (fun r => c * f r) l = c * rsum f l.
Proof. induction l as [|r l IH]; rewrite ?rsum_nil, ?rsum_cons, ?IH; lia. Qed.
Lemma map_bytes_split s Lm : RL Lm s ->
  map_bytes s <= Lm * big_count s + SMALL_LIMIT * map_count s.
Proof.
intros HR. unfold map_bytes, big_count, map_count.
rewrite <- !rsum_mul, <- rsum_plus. apply rsum_le. intros rg HIN.
unfold f_mapb, f_mapc, f_bigc, bigb.
destruct (rg_live rg && is_map rg) eqn:HM; cbn [andb]; [|lia].
destruct (SMALL_LIMIT <? rg_len rg) eqn:HB.
- apply andb_true_iff in HM as [HL HK].
  apply In_nth_error in HIN as [k HK0].
  assert (K : rg_kind rg = RkMap) by (unfold is_map in HK; destruct (rg_kind rg); congruence).
  pose proof (HR k rg HK0 HL K). unfold SMALL_LIMIT. lia.
- apply Z.ltb_ge in HB. lia.
Qed.
Definition bnd_small (M : nat) (hmax Lm sb : Z) : rbound :=
  RB (Lm * Z.of_nat M + SMALL_LIMIT * Z.of_nat (M + 48))
     (Z.of_nat (M + 48)) hmax (brkb hmax sb).
Lemma full_256m_room : room (bnd_small 42 8000 (2 ^ 28 + 8192) 6) (2 ^ 28 + 64).
Proof.
unfold room, bnd_small, SMALL_LIMIT, brkb, shcap, page_round, MG_LIVE, MG_SLOTS, MG_REQ,
  MMAX, PGSZ, IB, UNIT, METAS_PER_AREA. cbn; lia.
Qed.
Lemma struct_res_small hmax Lm sb M s :
  0 <= sb -> hmax < 101 * (2 ^ (sb + 1) - 2 - sb) -> 0 <= Lm ->
  WF s -> EMP s -> KB hmax Lm s -> small_maps s ->
  (length (user_blocks s) <= M)%nat -> res_ok s (bnd_small M hmax Lm sb).
Proof.
intros HSB HH HL HW HE (HII & HHM & HHK & HNR & HGF & HMO & HRL) HS HU.
pose proof (map_count_le s HW HMO) as C1.
pose proof (mapped_count s HW HGF) as C2. rewrite (WK_len s HW) in C2.
pose proof (empties_le s HW HE) as C3.
pose proof (big_count_users s HW HMO HS) as BC.
pose proof (map_bytes_split s Lm HRL) as MB.
unfold res_ok, bnd_small. cbn [rb_bytes rb_cnt rb_hand rb_brk].
split; [exact HII|]. split; [unfold SMALL_LIMIT in *; nia|].
split; [lia|]. split; [exact HHM|]. apply brk_bound; assumption.
Qed.

Theorem KB_malloc_small hmax Lm sb M N :
  2 ^ 20 <= Lm -> page_round (N + IB + UNIT) <= Lm -> 0 <= sb ->
  hmax < 101 * (2 ^ (sb + 1) - 2 - sb) ->
  Z.of_nat (64 * (S M + 48) + 130) <= hmax -> room (bnd_small M hmax Lm sb) N ->
  forall A n tr r A', 0 <= n <= N -> WF A -> EMP A -> KB hmax Lm A -> small_maps A ->
  (length (user_blocks A) <= M)%nat -> cpath (malloc n A) tr (r, A') -> WF A' ->
  KB hmax Lm A' /\ small_maps A'.
Proof.
intros HLM HLN HSB HSBH HHMAX HROOM A n tr r A' HN HW HE HK HS HUB HP HW'.
assert (HNR0 : NRX [] A) by (intros q HQ; destruct HK as (_ & _ & _ & HNR & _); exfalso; exact (HNR q HQ)).
assert (LNB : MMAP_THRESHOLD <= n -> page_round (n + IB + UNIT) <= Lm).
{ intros _. pose proof (page_round_mono (n + IB + UNIT) (N + IB + UNIT) ltac:(lia)). lia. }
pose proof (itok_leaves _ _ (malloc_spec7 Lm U0 A n (malloc_post7 Lm U0 A n) HLM LNB HW HNR0 (proj1 HN) (fun r H => H))) as HL.
destruct (leaves_cpath _ _ _ _ HL HP) as [_ HREL]. cbn [snd] in HREL.
pose proof (KB_REL_struct hmax Lm 130 Lm A A' ltac:(lia) HW HK HREL) as (HK' & HNR' & HGF' & HMO' & HRL').
pose proof (struct_res_small hmax Lm sb M A HSB HSBH ltac:(lia) HW HE HK HS HUB) as HRES.
pose proof (malloc_cpath_res A _ n tr r A' HW HRES (room_mono _ _ n N (rb_le_refl _) HN HROOM) HP) as (HII' & _).
pose proof (ub_len_malloc A n tr r A' HW (proj1 HN) HP) as HUB'.
pose proof (EMP_malloc A n tr r A' HE HP) as HE'.
split.
- split; [exact HII'|]. split; [|split; [exact HK' | split; [exact HNR' | split; [exact HGF' | split; [exact HMO' | exact HRL']]]]].
  destruct HREL as (_ & _ & _ & _ & _ & L & HLc & _ & HGROW).
  destruct HGROW as [HLE|HALL]; [destruct HK as (_ & HH & _); lia|].
  pose proof (hand_used_bound A' L HK' (proj1 (inv_keys HW')) (fun q HQ => match HALL q HQ with or_introl F => match F with end | or_intror H => H end)) as HB.
  pose proof (used_bound A' (S M) HW' HE' HGF' ltac:(lia)) as HU. lia.
- pose proof HK as (_ & _ & _ & HNR & _ & HMO & _).
  exact (leaves_cpath _ _ _ _ (malloc_small_maps A n HW HNR HMO HS (proj1 HN)) HP).
Qed.
End Budget.
