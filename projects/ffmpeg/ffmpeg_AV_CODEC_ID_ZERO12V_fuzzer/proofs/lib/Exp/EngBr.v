(* Sign of masked values: a known-bits analysis and a branch pre-pass.

   kb G v is a mask of the bits of v that may be set: every set bit of the 64-bit value of v is set in kb G v
   (kb_sound).  It follows AND (meet), OR/XOR (join), SLL/SRL by a literal, zero extension and sign extension (a
   sign extension from w bits whose bit w-1 is known clear is a zero extension to w-1 bits), and otherwise uses the
   library's unsigned range (sv_urange).  From it: 0 <= v <= kb (unsigned) and, when kb < 2^63, also signed.
   So `x & m` with a literal 0 <= m < 2^63 is non-negative, `(x & m) <u m+1`, and `sext32 (x & 0x...7fffffff)` >= 0.

   decideY intersects these intervals with the library's (sv_ranges), narrows them with the EQ/NE facts on the same
   value (a value known to be <> k loses k at an end of its interval), and decides the condition from them.

   br_pre: at a branch that decide_cond2 leaves open but decideY decides, the decided condition is added to the
   facts.  The branch is then decided by decide_cond2 (cond_assumed) inside the unchanged step.  Only the facts
   change, and the added condition holds, so st_okF is kept. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l.
Import ListNotations.
Open Scope Z_scope.

(* ---------- bit lemmas ---------- *)
Lemma testbit_zcanon : forall x j, 0 <= j -> Z.testbit (zcanon x) j = (j <? 64) && Z.testbit x j.
Proof.
intros x j Hj. unfold zcanon, M64. destruct (j <? 64) eqn:H.
- apply Z.ltb_lt in H. apply Z.mod_pow2_bits_low. exact H.
- apply Z.ltb_ge in H. apply Z.mod_pow2_bits_high. lia.
Qed.
Lemma testbit_U_hi : forall E v j, Z.testbit (U E v) j = true -> 0 <= j < 64.
Proof.
intros E v j H. destruct (Z_lt_le_dec j 0) as [Hn|Hn]; [rewrite Z.testbit_neg_r in H by exact Hn; discriminate|].
split; [exact Hn|]. destruct (Z_lt_le_dec j 64) as [Hl|Hl]; [exact Hl|].
pose proof (U_range E v) as Hr. unfold M64 in Hr.
rewrite <- (Z.mod_small (U E v) (2 ^ 64)) in H by lia. rewrite Z.mod_pow2_bits_high in H by lia. discriminate.
Qed.
Lemma testbit_ones_true : forall n j, 0 <= j < n -> Z.testbit (Z.ones n) j = true.
Proof. intros n j H. apply Z.ones_spec_low. exact H. Qed.
Lemma testbit_ones_false : forall n j, 0 <= n <= j -> Z.testbit (Z.ones n) j = false.
Proof. intros n j H. apply Z.ones_spec_high. exact H. Qed.
Lemma testbit_pos : forall x j, Z.testbit x j = true -> 0 <= j.
Proof. intros x j H. destruct (Z_lt_le_dec j 0) as [Hn|Hn]; [rewrite Z.testbit_neg_r in H by exact Hn; discriminate|exact Hn]. Qed.
Lemma mod_pow2_drop_top : forall y k, 0 <= k -> Z.testbit y k = false -> y mod 2 ^ (k + 1) = y mod 2 ^ k.
Proof.
intros y k Hk Hb. apply Z.bits_inj'. intros i Hi.
destruct (Z_lt_le_dec i k).
- rewrite !Z.mod_pow2_bits_low by lia. reflexivity.
- rewrite (Z.mod_pow2_bits_high y k i) by lia.
  destruct (Z.eq_dec i k) as [->|Hne].
  + rewrite Z.mod_pow2_bits_low by lia. exact Hb.
  + rewrite Z.mod_pow2_bits_high by lia. reflexivity.
Qed.
Lemma swrap_small : forall (w : N) x, 0 < Z.of_N w -> 0 <= x < 2 ^ (Z.of_N w - 1) -> bv_swrap w x = x.
Proof.
intros w x Hw Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
assert (H2 : 2 ^ Z.of_N w = 2 * 2 ^ (Z.of_N w - 1)).
{ rewrite <- Z.pow_succ_r by lia. f_equal. lia. }
rewrite H2. rewrite Z.mul_comm, Z.div_mul by lia.
rewrite Z.mod_small by lia. lia.
Qed.

(* ---------- the known-bits analysis ---------- *)
Definition umask (G : facts) (v : sv) : Z :=
match sv_urange G v with
| Some (_, h) => if 0 <=? h then Z.ones (Z.log2 h + 1) else Z.ones 64
| None => Z.ones 64
end.
Fixpoint kb (G : facts) (v : sv) : Z :=
match v with
| SLit z => zcanon z
| SAlu op a b =>
  match op with
  | ALU_AND => Z.land (kb G a) (kb G b)
  | ALU_OR | ALU_XOR => Z.lor (kb G a) (kb G b)
  | ALU_SLL => match b with SLit s => zcanon (Z.shiftl (kb G a) (Z.land (zcanon s) 63)) | _ => umask G v end
  | ALU_SRL => match b with SLit s => Z.shiftr (kb G a) (Z.land (zcanon s) 63) | _ => umask G v end
  | _ => umask G v
  end
| SExt false w a => Z.land (kb G a) (Z.ones (Z.of_N w))
| SExt true w a =>
  if (0 <? Z.of_N w) && (Z.of_N w <=? 64) && negb (Z.testbit (kb G a) (Z.of_N w - 1))
  then Z.land (kb G a) (Z.ones (Z.of_N w - 1)) else Z.ones 64
| _ => umask G v
end.

Lemma umask_sound : forall E G v j, facts_ok E G -> Z.testbit (U E v) j = true -> Z.testbit (umask G v) j = true.
Proof.
intros E G v j HG H. pose proof (testbit_U_hi E v j H) as Hj.
unfold umask.
assert (Hones : Z.testbit (Z.ones 64) j = true) by (apply testbit_ones_true; lia).
pose proof (proj1 (sv_ranges_sound E G v HG)) as Hu. fold (sv_urange G v) in Hu.
destruct (sv_urange G v) as [[l h]|]; [|exact Hones].
destruct (0 <=? h) eqn:Hh; [|exact Hones]. apply Z.leb_le in Hh. cbn in Hu.
pose proof (U_range E v) as Hr.
apply testbit_ones_true. split; [lia|].
assert (Hle : j <= Z.log2 (U E v)).
{ destruct (Z_le_gt_dec j (Z.log2 (U E v))) as [?|Hgt]; [assumption|].
  rewrite Z.bits_above_log2 in H by lia. discriminate. }
pose proof (Z.log2_le_mono (U E v) h ltac:(lia)). lia.
Qed.

Theorem kb_sound : forall E G v j, facts_ok E G ->
  Z.testbit (U E v) j = true -> Z.testbit (kb G v) j = true.
Proof.
intros E G v. induction v as [z|n z|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|op a IHa b IHb|sg w a IHa|d i n
  |op a IHa|op a IHa b IHb|op a IHa b IHb c IHc]; intros j HG H;
  pose proof (umask_sound E G _ j HG H) as Hum; pose proof (testbit_U_hi E _ j H) as Hj; cbn [kb];
  try exact Hum.
- rewrite U_SLit in H. exact H.
- rewrite U_SAlu, testbit_zcanon in H by lia. apply andb_prop in H as [_ H].
  destruct op; cbn [zalu_raw] in H; try exact Hum.
  + (* SLL *) destruct b; try exact Hum. rewrite U_SLit in H. rewrite testbit_zcanon by lia.
    assert (Hk : 0 <= Z.land (zcanon z) 63) by (apply Z.land_nonneg; right; lia).
    rewrite Z.shiftl_spec in H by lia. rewrite Z.shiftl_spec by lia.
    rewrite (IHa _ HG H). apply andb_true_intro. split; [apply Z.ltb_lt; lia| reflexivity].
  + (* XOR *) rewrite Z.lxor_spec in H. rewrite Z.lor_spec.
    destruct (Z.testbit (U E a) j) eqn:E1; [rewrite (IHa j HG E1); reflexivity|].
    cbn in H. rewrite (IHb j HG H). apply orb_true_r.
  + (* SRL *) destruct b; try exact Hum. rewrite U_SLit in H.
    assert (Hk : 0 <= Z.land (zcanon z) 63) by (apply Z.land_nonneg; right; lia).
    rewrite Z.shiftr_spec in H by lia. rewrite Z.shiftr_spec by lia. apply IHa; assumption.
  + (* OR *) rewrite Z.lor_spec in H |- *.
    apply orb_prop in H as [H|H]; [rewrite (IHa j HG H); reflexivity | rewrite (IHb j HG H); apply orb_true_r].
  + (* AND *) rewrite Z.land_spec in H |- *. apply andb_prop in H as [H1 H2].
    rewrite (IHa j HG H1), (IHb j HG H2). reflexivity.
- rewrite U_SExt in H. pose proof (N2Z.is_nonneg w) as Hw.
  destruct sg.
  + destruct ((0 <? Z.of_N w) && (Z.of_N w <=? 64) && negb (Z.testbit (kb G a) (Z.of_N w - 1))) eqn:Hc;
      [|apply testbit_ones_true; lia].
    apply andb_prop in Hc as [Hc Hbk]. apply andb_prop in Hc as [Hw0 Hw64].
    apply Z.ltb_lt in Hw0. apply Z.leb_le in Hw64. apply negb_true_iff in Hbk.
    assert (Hba : Z.testbit (U E a) (Z.of_N w - 1) = false).
    { destruct (Z.testbit (U E a) (Z.of_N w - 1)) eqn:E1; [|reflexivity].
      rewrite (IHa _ HG E1) in Hbk. discriminate. }
    assert (Hmod : U E a mod 2 ^ Z.of_N w = U E a mod 2 ^ (Z.of_N w - 1)).
    { replace (Z.of_N w) with ((Z.of_N w - 1) + 1) at 1 by lia. apply mod_pow2_drop_top; [lia|exact Hba]. }
    rewrite Hmod in H.
    rewrite swrap_small in H by (try exact Hw0; apply Z.mod_pos_bound; apply Z.pow_pos_nonneg; lia).
    rewrite testbit_zcanon in H by lia. apply andb_prop in H as [_ H].
    rewrite Z.land_spec.
    destruct (Z_lt_le_dec j (Z.of_N w - 1)).
    * rewrite Z.mod_pow2_bits_low in H by lia. rewrite (IHa j HG H), testbit_ones_true by lia. reflexivity.
    * rewrite Z.mod_pow2_bits_high in H by lia. discriminate.
  + rewrite testbit_zcanon in H by lia. apply andb_prop in H as [_ H].
    rewrite Z.land_spec.
    destruct (Z_lt_le_dec j (Z.of_N w)).
    * rewrite Z.mod_pow2_bits_low in H by lia. rewrite (IHa j HG H), testbit_ones_true by lia. reflexivity.
    * rewrite Z.mod_pow2_bits_high in H by lia. discriminate.
Qed.

(* ---------- intervals from the known bits ---------- *)
Lemma kb_land : forall E G v, facts_ok E G -> Z.land (U E v) (kb G v) = U E v.
Proof.
intros E G v HG. apply Z.bits_inj'. intros j Hj. rewrite Z.land_spec.
destruct (Z.testbit (U E v) j) eqn:E1; [rewrite (kb_sound E G v j HG E1)|]; reflexivity.
Qed.
Definition kb_itv_u (G : facts) (v : sv) : itv := let k := kb G v in if 0 <=? k then Some (0, k) else None.
Definition kb_itv_s (G : facts) (v : sv) : itv :=
  let k := kb G v in if (0 <=? k) && (k <? half64) then Some (0, k) else None.
Lemma kb_le : forall E G v, facts_ok E G -> 0 <= kb G v -> 0 <= U E v <= kb G v.
Proof.
intros E G v HG Hk. rewrite <- (kb_land E G v HG). apply Z_land_upper. exact Hk.
Qed.
Lemma kb_itv_u_sound : forall E G v, facts_ok E G -> in_itv (U E v) (kb_itv_u G v).
Proof.
intros E G v HG. unfold kb_itv_u. destruct (0 <=? kb G v) eqn:Hk; [|exact I].
apply Z.leb_le in Hk. exact (kb_le E G v HG Hk).
Qed.
Lemma kb_itv_s_sound : forall E G v, facts_ok E G -> in_itv (bv_swrap 64 (U E v)) (kb_itv_s G v).
Proof.
intros E G v HG. unfold kb_itv_s. destruct ((0 <=? kb G v) && (kb G v <? half64)) eqn:Hk; [|exact I].
apply andb_prop in Hk as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2.
pose proof (kb_le E G v HG H1) as Hb. pose proof (U_range E v).
rewrite swrap64_of_unsigned by lia. destruct (U E v <? half64) eqn:Hl; [cbn; lia|].
apply Z.ltb_ge in Hl. lia.
Qed.
Definition imeet (a b : itv) : itv :=
match a, b with
| Some (l1, h1), Some (l2, h2) => Some (Z.max l1 l2, Z.min h1 h2)
| None, _ => b
| _, None => a
end.
Lemma imeet_sound : forall x a b, in_itv x a -> in_itv x b -> in_itv x (imeet a b).
Proof. intros x [[? ?]|] [[? ?]|]; cbn; intros; try exact I; try assumption. lia. Qed.

(* ---------- narrowing by EQ/NE facts on the same value ---------- *)
Definition knock (i : itv) (x : Z) : itv :=
match i with Some (l, h) => Some (if l =? x then l + 1 else l, if h =? x then h - 1 else h) | None => None end.
Lemma knock_sound : forall y i x, in_itv y i -> y <> x -> in_itv y (knock i x).
Proof.
intros y [[l h]|] x; cbn; intros H Hne; [|exact I].
destruct (l =? x) eqn:E1, (h =? x) eqn:E2; rewrite ?Z.eqb_eq, ?Z.eqb_neq in *; lia.
Qed.
Definition lit_other (v : sv) (ac : acond) : option (bool * Z) :=
match (match ac_c ac with BC_EQ => Some true | BC_NE => Some false | _ => None end) with
| None => None
| Some e =>
  if sv_eqb (ac_a ac) v then match ac_b ac with SLit k => Some (e, k) | _ => None end
  else if sv_eqb (ac_b ac) v then match ac_a ac with SLit k => Some (e, k) | _ => None end
  else None
end.
Lemma lit_other_sound : forall E v ac e k, acond_ok E ac -> lit_other v ac = Some (e, k) ->
  (U E v =? zcanon k) = e.
Proof.
intros E v [c a b] e k Hok H. unfold lit_other in H. cbn [ac_c ac_a ac_b] in H.
unfold acond_ok in Hok. cbn [ac_c ac_a ac_b] in Hok.
assert (HU : forall x y, bv_eqb (sv_denot E x) (sv_denot E y) = (U E x =? U E y)) by reflexivity.
destruct c; try discriminate H; cbn [branch_taken] in Hok; rewrite HU in Hok;
  (destruct (sv_eqb a v) eqn:Ha;
   [ destruct b; try discriminate H; injection H as <- <-; apply sv_eqb_eq in Ha; subst a;
     rewrite U_SLit in Hok
   | destruct (sv_eqb b v) eqn:Hb; [|discriminate H];
     destruct a; try discriminate H; injection H as <- <-; apply sv_eqb_eq in Hb; subst b;
     rewrite U_SLit, Z.eqb_sym in Hok ]);
  try exact Hok; apply negb_true_iff; exact Hok.
Qed.
Fixpoint refine (cs : list acond) (v : sv) (u s : itv) : itv * itv :=
match cs with
| [] => (u, s)
| ac :: r =>
  let '(u', s') := refine r v u s in
  match lit_other v ac with
  | Some (true, k) => (Some (zcanon k, zcanon k), Some (bv_swrap 64 (zcanon k), bv_swrap 64 (zcanon k)))
  | Some (false, k) => (knock u' (zcanon k), knock s' (bv_swrap 64 (zcanon k)))
  | None => (u', s')
  end
end.
Lemma swrap64_inj : forall x y, 0 <= x < M64 -> 0 <= y < M64 -> bv_swrap 64 x = bv_swrap 64 y -> x = y.
Proof.
intros x y Hx Hy H. rewrite !swrap64_of_unsigned in H by assumption.
unfold half64, M64 in *. destruct (x <? 2 ^ 63), (y <? 2 ^ 63); lia.
Qed.
Lemma refine_sound : forall E cs v u s, conds_ok E cs -> in_itv (U E v) u -> in_itv (bv_swrap 64 (U E v)) s ->
  in_itv (U E v) (fst (refine cs v u s)) /\ in_itv (bv_swrap 64 (U E v)) (snd (refine cs v u s)).
Proof.
intros E cs v u s. induction cs as [|ac r IH]; intros Hc Hu Hs; cbn [refine]; [split; assumption|].
destruct Hc as [Hac Hr]. destruct (IH Hr Hu Hs) as [Hu' Hs'].
destruct (refine r v u s) as [u' s']. cbn [fst snd] in *.
destruct (lit_other v ac) as [[[|] k]|] eqn:Hl; [| |split; assumption].
- pose proof (lit_other_sound E v ac true k Hac Hl) as Heq. apply Z.eqb_eq in Heq. rewrite Heq.
  cbn. split; lia.
- pose proof (lit_other_sound E v ac false k Hac Hl) as Hne. apply Z.eqb_neq in Hne. cbn [fst snd].
  split; [apply knock_sound; assumption|].
  apply knock_sound; [assumption|]. intros He. apply Hne. apply swrap64_inj; try exact He.
  + apply U_range.
  + apply zcanon_range.
Qed.
Definition rngY (G : facts) (v : sv) : itv * itv :=
  refine (f_conds G) v (imeet (sv_urange G v) (kb_itv_u G v)) (imeet (sv_srange G v) (kb_itv_s G v)).
Lemma rngY_sound : forall E G v, facts_ok E G ->
  in_itv (U E v) (fst (rngY G v)) /\ in_itv (bv_swrap 64 (U E v)) (snd (rngY G v)).
Proof.
intros E G v HG. unfold rngY. pose proof (sv_ranges_sound E G v HG) as [Hu Hs].
apply refine_sound; [exact (proj1 (proj2 HG))| |].
- apply imeet_sound; [exact Hu | apply kb_itv_u_sound; exact HG].
- apply imeet_sound; [exact Hs | apply kb_itv_s_sound; exact HG].
Qed.

(* ---------- the decision ---------- *)
Definition decideY (G : facts) (c : branch_cond) (a b : sv) : option bool :=
let '(ua, sa) := rngY G a in
let '(ub, sb) := rngY G b in
match c with
| BC_EQ => if itv_disjoint ua ub || itv_disjoint sa sb then Some false else None
| BC_NE => if itv_disjoint ua ub || itv_disjoint sa sb then Some true else None
| BC_LT => itv_lt sa sb
| BC_GE => option_map negb (itv_lt sa sb)
| BC_LTU => itv_lt ua ub
| BC_GEU => option_map negb (itv_lt ua ub)
end.
Theorem decideY_sound : forall E G c a b r, facts_ok E G -> decideY G c a b = Some r ->
  branch_taken c (sv_denot E a) (sv_denot E b) = r.
Proof.
intros E G c a b r HG H. unfold decideY in H.
pose proof (rngY_sound E G a HG) as [Hua Hsa]. pose proof (rngY_sound E G b HG) as [Hub Hsb].
destruct (rngY G a) as [ua sa]. destruct (rngY G b) as [ub sb]. cbn [fst snd] in *.
assert (Hneq : itv_disjoint ua ub || itv_disjoint sa sb = true -> (U E a =? U E b) = false).
{ intros Hd. apply Z.eqb_neq. intros He. apply orb_prop in Hd as [Hd|Hd].
  - exact (itv_disjoint_sound _ _ _ _ Hua Hub Hd He).
  - apply (itv_disjoint_sound _ _ _ _ Hsa Hsb Hd). rewrite He. reflexivity. }
change (bv_eqb (sv_denot E a) (sv_denot E b)) with (U E a =? U E b).
destruct c; cbn [branch_taken].
- change (bv_eqb (sv_denot E a) (sv_denot E b)) with (U E a =? U E b).
  destruct (itv_disjoint ua ub || itv_disjoint sa sb) eqn:Hd; [|discriminate]. injection H as <-.
  apply Hneq. reflexivity.
- change (bv_eqb (sv_denot E a) (sv_denot E b)) with (U E a =? U E b).
  destruct (itv_disjoint ua ub || itv_disjoint sa sb) eqn:Hd; [|discriminate]. injection H as <-.
  rewrite (Hneq eq_refl). reflexivity.
- rewrite bv_lts_signed. exact (itv_lt_sound _ _ _ _ _ Hsa Hsb H).
- destruct (itv_lt sa sb) as [r'|] eqn:Hl; [|discriminate]. cbn in H. injection H as <-.
  rewrite bv_lts_signed. f_equal. exact (itv_lt_sound _ _ _ _ _ Hsa Hsb Hl).
- exact (itv_lt_sound _ _ _ _ _ Hua Hub H).
- destruct (itv_lt ua ub) as [r'|] eqn:Hl; [|discriminate]. cbn in H. injection H as <-.
  f_equal. exact (itv_lt_sound _ _ _ _ _ Hua Hub Hl).
Qed.

(* ---------- the branch pre-pass ---------- *)
Definition add_cond (G : facts) (ac : acond) : facts := mkFacts (f_atoms G) (ac :: f_conds G) (f_alias G).
Lemma add_cond_ok : forall E G ac, facts_ok E G -> acond_ok E ac -> facts_ok E (add_cond G ac).
Proof. intros E G ac (H1 & H2 & H3) Hac. exact (conj H1 (conj (conj Hac H2) H3)). Qed.
Definition decide_add (G : facts) (c : branch_cond) (a b : sv) : facts :=
match decide_cond2 G c a b with
| Some _ => G
| None =>
  match decideY G c a b with
  | Some true => add_cond G (mkAC c a b)
  | Some false => add_cond G (mkAC (neg_bc c) a b)
  | None => G
  end
end.
Lemma decide_add_ok : forall E G c a b, facts_ok E G -> facts_ok E (decide_add G c a b).
Proof.
intros E G c a b HG. unfold decide_add.
destruct (decide_cond2 G c a b); [exact HG|].
destruct (decideY G c a b) as [[|]|] eqn:Hd; [| |exact HG]; apply add_cond_ok; try exact HG;
  unfold acond_ok; cbn [ac_c ac_a ac_b]; pose proof (decideY_sound E G c a b _ HG Hd) as Ht.
- exact Ht.
- rewrite branch_taken_neg, Ht. reflexivity.
Qed.

Section d. Context {fx : FPState}.
Variable segs : list Segment.
Variable tbl : ctable.
Definition br_pre (ss : sstate) : sstate :=
match clookup tbl (ss_pc ss) with
| None => ss
| Some wz =>
  match decode_any (Z_to_bv 32 wz) with
  | Some (Branch c rs1 rs2 _, _) =>
    mkSST (ss_pc ss) (ss_regs ss) (ss_fregs ss) (ss_mem ss) (ss_resv ss)
      (decide_add (ss_facts ss) c (sr_get (ss_regs ss) rs1) (sr_get (ss_regs ss) rs2))
  | _ => ss
  end
end.
Lemma st_okF_br_pre : forall E ss ms, st_okF segs E ss ms -> st_okF segs E (br_pre ss) ms.
Proof.
intros E ss ms HS. unfold br_pre.
destruct (clookup tbl (ss_pc ss)); [|exact HS].
destruct (decode_any _) as [[i isz]|]; [|exact HS]. destruct i; try exact HS.
destruct HS as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
exact (conj A1 (conj A2 (conj A3 (conj A4 (conj A5 (conj A6 (conj A7 (conj A8 (decide_add_ok E _ _ _ _ A9))))))))).
Qed.
Lemma br_pre_mem : forall ss, ss_mem (br_pre ss) = ss_mem ss.
Proof.
intros ss. unfold br_pre. destruct (clookup tbl (ss_pc ss)); [|reflexivity].
destruct (decode_any _) as [[i isz]|]; [|reflexivity]. destruct i; reflexivity.
Qed.
End d.
Print Assumptions st_okF_br_pre.
