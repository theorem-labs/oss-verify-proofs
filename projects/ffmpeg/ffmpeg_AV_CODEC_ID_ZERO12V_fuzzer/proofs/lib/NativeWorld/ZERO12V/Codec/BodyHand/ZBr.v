(* SCRATCH (runs/zero12v-body, rule 9): copy of runs/aura2-walks2-root BodyHand/A2Br.v (= CLJR CljrBr.v, decoder-neutral), namespace changed only (script). *)
(* Decoder-neutral helpers for hand-composed loop proofs over the ExtB engine (route H, as Targa's Y216NestProof):
   - u / zden: the Z value of an engine term (zden extends Targa's Y216NestArith.zden by SMdw and SExt);
   - has_af / has_lf / has_cond: boolean membership tests for range facts, linear facts and path conditions of an
     engine state, with soundness lemmas (the fact holds in every environment that satisfies the state);
   - seg: one engine segment from a cut-point state to the next cut-point states, through a preparation step
     (env_set / set_regB / add_factsB, proved by the caller) and a boolean cover (bcovers_sound).
   Installed from runs/cljr-decode (install.py).  No decoder data. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.ProofKit.Reusable Require Import YK11 YK0h YK0i YP0m YP0e YP09 YP02 YP0l YP0k YP03 YP06.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Reusable Require Import FStep.
From OSSVerify.Proofs.ffmpeg.ffmpeg_AV_CODEC_ID_ZERO12V_fuzzer.lib.Exp Require Import StepX LoopCov LoopX ExtLin ExtMem ExtLoop ExtBDef ExtBSnd ExtBWin ExtBLoop ExtBBridge ExtBFrame.
Import ListNotations.
Open Scope Z_scope.

Definition u (E : env) (n : nat) : Z := bv_unsigned (ew E n).
Lemma u_range : forall E n, 0 <= u E n < 2 ^ 64.
Proof. intros E n. unfold u. pose proof (bv_unsigned_in_range 64 (ew E n)) as H. unfold bv_modulus in H. exact H. Qed.
Definition agree_on (l : list nat) (E E' : env) : Prop := forall n, In n l -> ew E' n = ew E n.
Lemma agree_trans : forall l E1 E2 E3, agree_on l E1 E2 -> agree_on l E2 E3 -> agree_on l E1 E3.
Proof. intros l E1 E2 E3 A B n Hn. rewrite (B n Hn). exact (A n Hn). Qed.
Lemma agree_sub : forall l l' E E', agree_on l E E' -> (forall n, In n l' -> In n l) -> agree_on l' E E'.
Proof. intros l l' E E' H S n Hn. exact (H n (S n Hn)). Qed.
Lemma agree_u : forall l E E' n, agree_on l E E' -> In n l -> u E' n = u E n.
Proof. intros l E E' n H Hn. unfold u. rewrite (H n Hn). reflexivity. Qed.
Lemma env_agree_u : forall k E E' n, env_agree k E E' -> (n < k)%nat -> u E' n = u E n.
Proof. intros k E E' n [H _] Hn. unfold u. rewrite (H n Hn). reflexivity. Qed.
Lemma env_agree_trans_le : forall k1 k2 E1 E2 E3, env_agree k1 E1 E2 -> env_agree k2 E2 E3 -> (k1 <= k2)%nat ->
  env_agree k1 E1 E3.
Proof.
intros k1 k2 E1 E2 E3 [A1 D1] [A2 D2] Hk. split; [|rewrite D2; exact D1].
intros n Hn. rewrite (A2 n ltac:(lia)). exact (A1 n Hn).
Qed.
Lemma env_agree_refl' : forall k E, env_agree k E E.
Proof. intros k E. split; reflexivity. Qed.
Lemma In_forallb : forall (f : nat -> bool) l n, forallb f l = true -> In n l -> f n = true.
Proof. intros f l n H Hn. rewrite forallb_forall in H. exact (H n Hn). Qed.

(* ---------- the Z value of a term ---------- *)
Fixpoint zden (E : env) (v : sv) : Z :=
match v with
| SLit z => zcanon z
| SOff n z => zcanon (u E n + z)
| SAlu op a b => zalu64 op (zden E a) (zden E b)
| SAluw op a b => zalu32 op (zden E a) (zden E b)
| SMd op a b => zmd64 op (zden E a) (zden E b)
| SMdw op a b => zmd32 op (zden E a) (zden E b)
| SExt sg w a => zext_low sg w (zden E a)
| _ => bv_unsigned (sv_denot E v)
end.
Lemma zden_ok : forall E v, sv_denot E v = Z_to_bv 64 (zden E v).
Proof.
intros E v. induction v; cbn [zden sv_denot]; try (rewrite IHv1, IHv2); try rewrite IHv; try (symmetry; apply lit_of_word).
all: first [ apply zalu64_sound | apply zalu32_sound | apply zmd64_sound | apply zmd32_sound | apply zext_low_sound
           | (rewrite Z_to_bv64_canon; reflexivity) | (unfold u; rewrite Z_to_bv64_canon; reflexivity) ].
Qed.
Lemma u_den : forall E v, bv_unsigned (sv_denot E v) = zcanon (zden E v).
Proof. intros E v. rewrite zden_ok. apply unsigned_lit. Qed.
Lemma zc_small : forall z, 0 <= z < 2 ^ 64 -> zcanon z = z.
Proof. intros z H. unfold zcanon, M64. apply Z.mod_small. exact H. Qed.
Lemma zc_u : forall E n, zcanon (u E n) = u E n.
Proof. intros E n. apply zc_small, u_range. Qed.
Lemma zalu_add : forall x y, 0 <= x < 2 ^ 64 -> 0 <= y < 2 ^ 64 -> zalu64 ALU_ADD x y = zcanon (x + y).
Proof. intros x y Hx Hy. unfold zalu64, zalu_raw. rewrite (zc_small x Hx), (zc_small y Hy). reflexivity. Qed.
Lemma inb_ok : forall n l, existsb (Nat.eqb n) l = true -> In n l.
Proof. intros n l H. apply existsb_exists in H as (m & Hm & He). apply Nat.eqb_eq in He. subst. exact Hm. Qed.
Definition subl (l l' : list nat) : bool := forallb (fun n => existsb (Nat.eqb n) l') l.
Lemma subl_ok : forall l l', subl l l' = true -> forall n, In n l -> In n l'.
Proof. intros l l' H n Hn. unfold subl in H. rewrite forallb_forall in H. exact (inb_ok n l' (H n Hn)). Qed.
Lemma u_set_eq : forall E k w, u (env_set E k w) k = bv_unsigned w.
Proof. intros E k w. unfold u, env_set. cbn [ew]. rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma u_set_ne : forall E k w n, n <> k -> u (env_set E k w) n = u E n.
Proof. intros E k w n H. unfold u, env_set. cbn [ew]. apply Nat.eqb_neq in H. rewrite H. reflexivity. Qed.
Lemma den_soff : forall E n c, bv_unsigned (sv_denot E (SOff n c)) = (u E n + c) mod 2 ^ 64.
Proof. intros E n c. cbn [sv_denot]. rewrite unsigned_lit. reflexivity. Qed.
Lemma swrap64_small : forall z, 0 <= z < 2 ^ 63 -> bv_swrap 64 z = z.
Proof.
intros z Hz. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
replace (2 ^ 64 / 2) with (2 ^ 63) by reflexivity. lia.
Qed.
Lemma swrap32_small : forall z, 0 <= z < 2 ^ 31 -> bv_swrap 32 z = z.
Proof.
intros z Hz. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with (2 ^ 32).
replace (2 ^ 32 / 2) with (2 ^ 31) by reflexivity. lia.
Qed.
Lemma sden_soff : forall E n c, 0 <= u E n + c < 2 ^ 63 -> bv_signed (sv_denot E (SOff n c)) = u E n + c.
Proof. intros E n c H. cbn [sv_denot]. rewrite signed_lit. fold (u E n). rewrite zc_small by lia. apply swrap64_small. exact H. Qed.

(* ---------- path conditions ---------- *)
Lemma cond_geu : forall E a b, acond_ok E (mkAC BC_GEU a b) -> bv_unsigned (sv_denot E b) <= bv_unsigned (sv_denot E a).
Proof. intros E a b H. unfold acond_ok in H. cbn [ac_c ac_a ac_b branch_taken] in H. unfold bv_ltu in H. apply negb_true_iff, Z.ltb_ge in H. exact H. Qed.
Lemma cond_lt : forall E a b, acond_ok E (mkAC BC_LT a b) -> bv_signed (sv_denot E a) < bv_signed (sv_denot E b).
Proof. intros E a b H. unfold acond_ok in H. cbn [ac_c ac_a ac_b branch_taken] in H. unfold bv_lts in H. apply Z.ltb_lt in H. exact H. Qed.
Lemma cond_ge : forall E a b, acond_ok E (mkAC BC_GE a b) -> bv_signed (sv_denot E b) <= bv_signed (sv_denot E a).
Proof. intros E a b H. unfold acond_ok in H. cbn [ac_c ac_a ac_b branch_taken] in H. unfold bv_lts in H. apply negb_true_iff, Z.ltb_ge in H. exact H. Qed.

(* ---------- membership tests ---------- *)
Definition afact_eqb (f g : afact) : bool := (af_lo f =? af_lo g) && (af_hi f =? af_hi g) && (af_al2 f =? af_al2 g).
Definition has_af (L : bx) (n : nat) (f : afact) : bool :=
  existsb (fun p => Nat.eqb (fst p) n && afact_eqb (snd p) f) (f_atoms (ss_facts (bss L))).
Definition lin_eqb (a b : lin) : bool := (if list_eq_dec Nat.eq_dec (fst a) (fst b) then true else false) && Z.eqb (snd a) (snd b).
Definition has_lf (L : bx) (a b : lin) : bool := existsb (fun p => lin_eqb (fst p) a && lin_eqb (snd p) b) (xs_le (bxx L)).
Definition has_cond (L : bx) (c : acond) : bool :=
  existsb (fun d => branch_cond_beq (ac_c d) (ac_c c) && sv_eqb (ac_a d) (ac_a c) && sv_eqb (ac_b d) (ac_b c))
    (f_conds (ss_facts (bss L))).

Lemma atoms_ok_In : forall E l n f, atoms_ok E l -> In (n, f) l -> afact_ok E n f.
Proof.
intros E l. induction l as [|[m g] t IH]; intros n f H Hin; [destruct Hin|]. destruct H as [H1 H2].
destruct Hin as [He|Hin]; [inversion He; subst; exact H1 | exact (IH n f H2 Hin)].
Qed.
Lemma afact_eqb_eq : forall f g, afact_eqb f g = true -> f = g.
Proof.
intros [a b c] [d e g] H. unfold afact_eqb in H. cbn [af_lo af_hi af_al2] in H. repeat rewrite andb_true_iff in H.
destruct H as ((H1 & H2) & H3). apply Z.eqb_eq in H1, H2, H3. subst. reflexivity.
Qed.
Lemma lin_eqb_eq : forall a b, lin_eqb a b = true -> a = b.
Proof.
intros [l1 z1] [l2 z2] H. unfold lin_eqb in H. cbn [fst snd] in H.
destruct (list_eq_dec Nat.eq_dec l1 l2) as [->|]; [|discriminate]. cbn in H. apply Z.eqb_eq in H. subst. reflexivity.
Qed.

Section s. Context {fx : FPState}.
Variable segs : list Segment.

Lemma st_facts : forall E L ms, st_okB segs E L ms -> facts_ok E (ss_facts (bss L)).
Proof. intros E L ms [[(_ & _ & _ & _ & _ & _ & _ & _ & H) _] _]. exact H. Qed.
Lemma st_lfacts : forall E L ms, st_okB segs E L ms -> lfacts_ok E (xs_le (bxx L)).
Proof. intros E L ms [[_ (H & _)] _]. exact H. Qed.
Lemma has_af_ok : forall E L ms n f, st_okB segs E L ms -> has_af L n f = true -> afact_ok E n f.
Proof.
intros E L ms n f HS H. unfold has_af in H. apply existsb_exists in H as ([m g] & Hin & He). cbn [fst snd] in He.
apply andb_prop in He as [H1 H2]. apply Nat.eqb_eq in H1. apply afact_eqb_eq in H2. subst.
exact (atoms_ok_In _ _ _ _ (proj1 (st_facts _ _ _ HS)) Hin).
Qed.
Lemma has_af_range : forall E L ms n lo hi al, st_okB segs E L ms -> has_af L n (mkAF lo hi al) = true -> lo <= u E n <= hi.
Proof. intros E L ms n lo hi al HS H. destruct (has_af_ok E L ms n _ HS H) as (R & _). exact R. Qed.
Lemma has_lf_ok : forall E L ms a b, st_okB segs E L ms -> has_lf L a b = true -> lden E a <= lden E b.
Proof.
intros E L ms a b HS H. unfold has_lf in H. apply existsb_exists in H as ([x y] & Hin & He). cbn [fst snd] in He.
apply andb_prop in He as [H1 H2]. apply lin_eqb_eq in H1, H2. subst.
pose proof (st_lfacts _ _ _ HS) as HL. unfold lfacts_ok in HL. rewrite Forall_forall in HL. exact (HL _ Hin).
Qed.
Lemma has_cond_ok : forall E L ms c, st_okB segs E L ms -> has_cond L c = true -> acond_ok E c.
Proof.
intros E L ms [cc a b] HS H. unfold has_cond in H. apply existsb_exists in H as ([dc da db] & Hin & He).
cbn [ac_c ac_a ac_b] in He. repeat rewrite andb_true_iff in He. destruct He as ((H1 & H2) & H3).
apply branch_cond_beq_eq in H1. apply sv_eqb_eq in H2. apply sv_eqb_eq in H3. subst.
destruct (st_facts _ _ _ HS) as (_ & HC & _). exact (conds_ok_In E _ _ HC Hin).
Qed.


(* ExtBBridge.st_okB_agree without the restriction to states with no data words / no-pattern facts *)
Lemma st_okB_agree_w : forall k E E' s ms, st_okB segs E s ms -> env_agree k E E' ->
  ss_atoms_ltF k (bss s) = true -> mem_atoms_lt k (ss_mem (bss s)) = true -> b_atoms_lt k s = true ->
  st_okB segs E' s ms.
Proof.
intros k E E' s ms HS HA Hss Hm Hb.
set (s0 := BX (bx_e s) (bx_d s) [] [] (bx_fl s)).
assert (HS0 : st_okB segs E s0 ms).
{ destruct HS as (H1 & H2 & _ & _). split; [exact H1|]. split; [exact H2|]. split; constructor. }
assert (Hb0 : b_atoms_lt k s0 = true).
{ unfold b_atoms_lt in Hb |- *. apply andb_prop in Hb as [Hb _]. apply andb_prop in Hb as [Hb _].
  change (bx_w s0) with (@nil xword). change (bx_n s0) with (@nil xnt). cbn [forallb]. rewrite !andb_true_r. exact Hb. }
destruct (st_okB_agree segs k E E' s0 ms HS0 HA Hss Hm Hb0 eq_refl eq_refl) as (H1 & H2 & _).
split; [exact H1|]. split; [exact H2|].
destruct HS as (_ & _ & Hw & Hn). pose proof HA as [HA1 HD].
unfold b_atoms_lt in Hb. repeat rewrite andb_true_iff in Hb. destruct Hb as (((_ & _) & Hbw) & Hbn).
rewrite forallb_forall in Hbw, Hbn. rewrite Forall_forall in Hw, Hn.
split; rewrite Forall_forall.
- intros w Hin. pose proof (Hw w Hin) as Hw1. pose proof (Hbw w Hin) as Hb1. repeat rewrite andb_true_iff in Hb1.
  destruct Hb1 as ((Hk & Hs) & Ha). apply Nat.ltb_lt in Hk.
  unfold xword_ok in *. rewrite (HA1 _ Hk), (lden_agree k E E' _ HA Ha), (lden_agree k E E' _ HA Hs).
  unfold data_word in *. rewrite HD. exact Hw1.
- intros x Hin. pose proof (Hn x Hin) as Hn1. pose proof (Hbn x Hin) as Hb1. repeat rewrite andb_true_iff in Hb1.
  destruct Hb1 as ((Hl & Hh) & Hs).
  unfold xnt_ok in *. rewrite (lden_agree k E E' _ HA Hl), (lden_agree k E E' _ HA Hh), (lden_agree k E E' _ HA Hs).
  unfold pat_at. rewrite HD. exact Hn1.
Qed.

(* ---------- one segment: run, prepare, cover ---------- *)
Variable tbl : ctable.
Hypothesis Htbl : table_ok segs tbl.

Lemma seg : forall P stops leaves (Q : bx -> bx) (ps : bx -> list nat) (rn : bx -> ren) (prep : bx -> bx)
  (envf : bx -> env -> env) E ms,
  exploreB segs tbl 200 stops 4 P = Some leaves ->
  st_okB segs E P ms -> bx_fl P = 200%nat -> sk_lt (bx_fl P) (skB P) (xbB P) = true ->
  (forall L E1 ms1, In L leaves -> st_okB segs E1 L ms1 -> env_agree 200 E E1 ->
     st_okB segs (envf L E1) (prep L) ms1 /\ env_agree 400 E1 (envf L E1)) ->
  forallb (fun L => bcovers (ps L) (rn L) (Q L) (prep L) && forallb (fun n => Nat.ltb n 200) (ps L)) leaves = true ->
  exists L ms1 E1, In L leaves /\ msteps segs ms ms1 /\ st_okB segs E1 L ms1 /\ env_agree 200 E E1
    /\ env_agree 400 E1 (envf L E1) /\ st_okB segs (renv (envf L E1) (rn L)) (Q L) ms1
    /\ agree_on (ps L) E (renv (envf L E1) (rn L)) /\ frameS E (skB P) (xbB P) (ms_mem ms) (ms_mem ms1).
Proof.
intros P stops leaves Q ps rn prep envf E ms Hx HS Hfl Hsk Hprep Hc.
destruct (exploreB_frame segs tbl Htbl _ _ _ P _ E ms Hx HS Hsk) as (L & ms1 & E1 & HL & Hm & HS1 & HA1 & _ & _ & _ & Hf).
rewrite Hfl in HA1.
destruct (Hprep L E1 ms1 HL HS1 HA1) as (HS2 & HA2).
rewrite forallb_forall in Hc. pose proof (Hc L HL) as HcL. apply andb_prop in HcL as [Hcov Hlt].
destruct (bcovers_sound segs _ _ _ _ _ ms1 Hcov HS2) as (HS3 & Hp & _).
exists L, ms1, E1. split; [exact HL|]. split; [exact Hm|]. split; [exact HS1|]. split; [exact HA1|].
split; [exact HA2|]. split; [exact HS3|]. split; [|exact Hf].
intros n Hn. rewrite (Hp n Hn). pose proof (In_forallb _ _ _ Hlt Hn) as Hn'. apply Nat.ltb_lt in Hn'.
destruct HA2 as [HA2 _]. destruct HA1 as [HA1 _]. rewrite (HA2 n ltac:(lia)). exact (HA1 n Hn').
Qed.
End s.

Lemma renv_lookup : forall E s n v, ren_lookup s n = Some v -> ew (renv E s) n = sv_denot E v.
Proof. intros E s n v H. unfold renv. cbn [ew]. rewrite H. reflexivity. Qed.
Lemma u_renv : forall E s n v, ren_lookup s n = Some v -> u (renv E s) n = bv_unsigned (sv_denot E v).
Proof. intros E s n v H. unfold u. rewrite (renv_lookup E s n v H). reflexivity. Qed.
