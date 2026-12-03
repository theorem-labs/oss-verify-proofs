(*               (          ): W5BR/A/ZG_drepGs.v from W5AR/A/ZG_drepGs.v, stage md5                                  *)
(** * W5BR.A.ZG_drepGs — the deflate rep AT GIVEN SIZES, for the ASan deflate body twin (mmap-port,           ;   
                    (a); beside W5AR/A/ZG_drepG, whose state-sized rep the init / reset proofs use)

    [DSTxAGs B I segs m L s WS HS LB] is W5AR/A/ZG_drepG's [DSTxAG] with the layout at the given sizes and two more
    fields at the end: the state's geometry ([stg_geo]) and the link of its sizes to the given ones ([stg_sz]).  A
    twin section fixes the sizes once (implicit Context) and every state its walks visit is stated at them, so the
    walks compare layout facts without size lemmas.  The field order is A/ZG_drep's DSTx's (16 fields) then geo, sz,
    so c13's positional destructs need two more names and its constructors two more tactics.  [DREPAGs] /
    [DREPqAGs] / [DSTAGs] / [DSTiAGs] as in A/ZG_drep; [ag_blocksAGs] and the agreement / munch lemmas with the
    sizes implicit (inferred from the rep or the layout), so c13's positional calls keep their arities.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow ZG_dview ZG_drep ZG_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.W5BR.A.ZG_drepG.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

(** The four sized buffers at the GIVEN sizes. *)
Section GroupsGs.
Variables (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state).
Definition dwinGs (WS : Z) : Prop := u8arr segs m (dl_Aw L) (av8 (ds_window s) (2 * WS)).
Definition dprevGs (WS : Z) : Prop := u16arr segs m (dl_Ap L) (av16 (ds_prev s) WS).
Definition dheadGs (HS : Z) : Prop := u16arr segs m (dl_Ah L) (av16 (ds_head s) HS).
Definition dpendGs (LB : Z) : Prop := u8arr segs m (dl_Ab L) (av8 (ds_pending_buf s) (4 * LB)).
End GroupsGs.

Section GroupsGsF.
Variables (segs : list Segment) (m m' : mem) (L : dlay) (s : deflate_state).
Lemma dwinGs_agree : forall {WS}, dwinGs segs m L s WS -> agree_iv (dl_Aw L) (dl_Aw L + 2 * WS) m m' -> 0 <= WS -> dwinGs segs m' L s WS.
Proof. intros WS H AG P. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dwinGs_munch : forall {WS} W, dwinGs segs m L s WS -> munch W m m' -> 0 <= WS ->
  disjoint_from W (dl_Aw L) (2 * WS) -> dwinGs segs m' L s WS.
Proof.
  intros WS W H MU P D. apply dwinGs_agree; [exact H| | exact P]. pose proof (u8arr_bound segs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by lia. apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.
Lemma dprevGs_agree : forall {WS}, dprevGs segs m L s WS -> agree_iv (dl_Ap L) (dl_Ap L + 2 * WS) m m' -> 0 <= WS -> dprevGs segs m' L s WS.
Proof. intros WS H AG P. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dprevGs_munch : forall {WS} W, dprevGs segs m L s WS -> munch W m m' -> 0 <= WS ->
  disjoint_from W (dl_Ap L) (2 * WS) -> dprevGs segs m' L s WS.
Proof.
  intros WS W H MU P D. apply dprevGs_agree; [exact H| | exact P]. pose proof (u16arr_bound segs m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by lia. apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.
Lemma dheadGs_agree : forall {HS}, dheadGs segs m L s HS -> agree_iv (dl_Ah L) (dl_Ah L + 2 * HS) m m' -> 0 <= HS -> dheadGs segs m' L s HS.
Proof. intros HS H AG P. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dheadGs_munch : forall {HS} W, dheadGs segs m L s HS -> munch W m m' -> 0 <= HS ->
  disjoint_from W (dl_Ah L) (2 * HS) -> dheadGs segs m' L s HS.
Proof.
  intros HS W H MU P D. apply dheadGs_agree; [exact H| | exact P]. pose proof (u16arr_bound segs m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by lia. apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.
Lemma dpendGs_agree : forall {LB}, dpendGs segs m L s LB -> agree_iv (dl_Ab L) (dl_Ab L + 4 * LB) m m' -> 0 <= LB -> dpendGs segs m' L s LB.
Proof. intros LB H AG P. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dpendGs_munch : forall {LB} W, dpendGs segs m L s LB -> munch W m m' -> 0 <= LB ->
  disjoint_from W (dl_Ab L) (4 * LB) -> dpendGs segs m' L s LB.
Proof.
  intros LB W H MU P D. apply dpendGs_agree; [exact H| | exact P]. pose proof (u8arr_bound segs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by lia. apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.
End GroupsGsF.

Record DSTxAGs (B : dimg -> list Segment -> mem -> dlay -> deflate_state -> Prop) (I : dimg) (segs : list Segment)
    (m : mem) (L : dlay) (s : deflate_state) (WS HS LB : Z) : Prop := mkDSTAGs {
  stg_A : dsA segs m L s; stg_B : B I segs m L s; stg_C : dsC segs m L s; stg_D : dsD segs m L s;
  stg_lt : dlt segs m L s; stg_dt : ddt segs m L s; stg_bt : dbt segs m L s; stg_blc : dblc segs m L s;
  stg_heap : dheap segs m L s; stg_dep : ddep segs m L s;
  stg_win : dwinGs segs m L s WS; stg_prev : dprevGs segs m L s WS; stg_head : dheadGs segs m L s HS;
  stg_pend : dpendGs segs m L s LB;
  stg_lens : dlensAG s;
  stg_lay : dlay_okAG I L WS HS LB;
  stg_geo : geoAG s;
  stg_sz : dszAG s WS HS LB
}.

Definition DSTAGs := DSTxAGs dsB.
Definition DSTiAGs := DSTxAGs dsBi.
Definition DREPAGs (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) (WS HS LB : Z) : Prop :=
  dzs I segs m L (ds_strm s) /\ DSTAGs I segs m L s WS HS LB.
Definition DREPqAGs (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) (WS HS LB : Z) (z : zstrm) : Prop :=
  dzq I segs m L z /\ DSTAGs I segs m L s WS HS LB.

(** The two reps agree at the state's own sizes. *)
Lemma DSTxAGs_of : forall B I segs m L s, DSTxAG B I segs m L s ->
  DSTxAGs B I segs m L s (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s).
Proof. intros B I segs m L s []. constructor; try assumption. repeat split. Qed.
Lemma DSTxAG_of_s : forall B I segs m L s WS HS LB, DSTxAGs B I segs m L s WS HS LB -> DSTxAG B I segs m L s.
Proof.
  intros B I segs m L s WS HS LB [A0 B0 C0 D0 E F G H J K W P Hd Pd LN LY GE (E1 & E2 & E3)].
  constructor; try assumption; unfold dwinG, dprevG, dheadG, dpendG; [rewrite E1| rewrite E1| rewrite E2| rewrite E3| ];
    try assumption. rewrite E1, E2, E3. exact LY.
Qed.
Lemma DREPAGs_of : forall I segs m L s, DREPAG I segs m L s -> DREPAGs I segs m L s (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s).
Proof. intros I segs m L s [Z D]. split; [exact Z| apply DSTxAGs_of; exact D]. Qed.
Lemma DREPAG_of_s : forall I segs m L s WS HS LB, DREPAGs I segs m L s WS HS LB -> DREPAG I segs m L s.
Proof. intros I segs m L s WS HS LB [Z D]. split; [exact Z| exact (DSTxAG_of_s _ _ _ _ _ _ _ _ _ D)]. Qed.

Section FrameGs.
Variables (I : dimg) (segs : list Segment) (m m' : mem) (L : dlay) (s : deflate_state).
Context {WS HS LB : Z}.

Definition ag_blocksAGs : Prop := forall a, in_dblocksAG L WS HS LB a -> m' (wa a) = m (wa a).

Lemma ag_blocksAGs_iv : forall lo hi, ag_blocksAGs ->
  (forall a, lo <= a < hi -> in_dblocksAG L WS HS LB a) -> agree_iv lo hi m m'.
Proof. intros lo hi AB H a Ha. apply AB, H, Ha. Qed.

Lemma DSTxAGs_agree : forall B,
  (B I segs m L s -> agree_iv (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> B I segs m' L s) ->
  DSTxAGs B I segs m L s WS HS LB -> ag_blocksAGs -> DSTxAGs B I segs m' L s WS HS LB.
Proof.
  intros B HB [A0 B0 C0 D0 E F G H J K W P Hd Pd LN LY GE SZ] AB.
  pose proof (geoAG_ranges _ GE) as (Rw & Rh & Rl). destruct SZ as (E1 & E2 & E3). rewrite E1 in Rw. rewrite E2 in Rh. rewrite E3 in Rl.
  assert (G0 : forall lo hi, dl_As L <= lo -> hi <= dl_As L + 5968 -> agree_iv lo hi m m')
    by (intros lo hi H1 H2; apply ag_blocksAGs_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia).
  constructor.
  - apply (dsA_agree segs m m'); [assumption| apply G0; lia].
  - apply HB; [assumption| apply G0; lia].
  - apply (dsC_agree segs m m'); [assumption| apply G0; lia].
  - apply (dsD_agree segs m m'); [assumption| apply G0; lia].
  - apply (dlt_agree segs m m'); [assumption| apply G0; lia].
  - apply (ddt_agree segs m m'); [assumption| apply G0; lia].
  - apply (dbt_agree segs m m'); [assumption| apply G0; lia].
  - apply (dblc_agree segs m m'); [assumption| apply G0; lia].
  - apply (dheap_agree segs m m'); [assumption| apply G0; lia].
  - apply (ddep_agree segs m m'); [assumption| apply G0; lia].
  - apply (dwinGs_agree segs m m'); [assumption| apply ag_blocksAGs_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - apply (dprevGs_agree segs m m'); [assumption| apply ag_blocksAGs_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - apply (dheadGs_agree segs m m'); [assumption| apply ag_blocksAGs_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - apply (dpendGs_agree segs m m'); [assumption| apply ag_blocksAGs_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - assumption.
  - assumption.
  - assumption.
  - repeat split; assumption.
Qed.
Lemma DSTAGs_agree : DSTAGs I segs m L s WS HS LB -> ag_blocksAGs -> DSTAGs I segs m' L s WS HS LB.
Proof. apply DSTxAGs_agree. intros H AG. apply (dsB_agree I segs m m'); [exact H| exact AG]. Qed.
Lemma DSTiAGs_agree : DSTiAGs I segs m L s WS HS LB -> ag_blocksAGs -> DSTiAGs I segs m' L s WS HS LB.
Proof. apply DSTxAGs_agree. intros H AG. apply (dsBi_agree I segs m m'); [exact H| exact AG]. Qed.
Lemma DREPAGs_agree : DREPAGs I segs m L s WS HS LB -> ag_blocksAGs -> agree_iv (dl_S L) (dl_S L + 112) m m' ->
  DREPAGs I segs m' L s WS HS LB.
Proof. intros [Z D] AB AS. split; [eapply (dzs_agree I segs m m'); eauto| apply DSTAGs_agree; assumption]. Qed.
Lemma DREPqAGs_agree : forall z, DREPqAGs I segs m L s WS HS LB z -> ag_blocksAGs ->
  agree_iv (dl_S L + 48) (dl_S L + 112) m m' -> DREPqAGs I segs m' L s WS HS LB z.
Proof.
  intros z [Z D] AB AS. split; [eapply (dzq_agree I segs m m'); [exact Z|]| apply DSTAGs_agree; assumption].
  eapply agree_iv_sub; [exact AS| lia| lia].
Qed.
End FrameGs.

Lemma ag_blocksAGs_munch : forall {WS HS LB : Z} I W (m m' : mem) L, dlay_okAG I L WS HS LB -> munch W m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Aw L) (2 * WS) -> disjoint_from W (dl_Ap L) (2 * WS) ->
  disjoint_from W (dl_Ah L) (2 * HS) -> disjoint_from W (dl_Ab L) (4 * LB) -> @ag_blocksAGs m m' L WS HS LB.
Proof.
  intros WS HS LB I W m m' L HL MU D0 D1 D2 D3 D4.
  destruct (lag_s _ _ _ _ _ HL) as (s1 & _ & s2 & _). destruct (lag_w _ _ _ _ _ HL) as (w1 & _ & w2 & _).
  destruct (lag_p _ _ _ _ _ HL) as (p1 & _ & p2 & _).
  destruct (lag_h _ _ _ _ _ HL) as (h1 & _ & h2 & _). destruct (lag_b _ _ _ _ _ HL) as (b1 & _ & b2 & _). clear HL.
  intros a Ha. unfold in_dblocksAG in Ha. apply MU. rewrite wa_unsigned by lia.
  destruct Ha as [Ha|[Ha|[Ha|[Ha|Ha]]]].
  - eapply disjoint_outside; [exact D0| lia].
  - eapply disjoint_outside; [exact D1| lia].
  - eapply disjoint_outside; [exact D2| lia].
  - eapply disjoint_outside; [exact D3| lia].
  - eapply disjoint_outside; [exact D4| lia].
Qed.

Lemma ag_blocksAGs_of_pw : forall {WS HS LB : Z} I (P : Z -> Prop) (m m' : mem) L, dlay_okAG I L WS HS LB ->
  (forall a : word, P (bv_unsigned a) -> m' a = m a) -> (forall x, in_dblocksAG L WS HS LB x -> P x) -> @ag_blocksAGs m m' L WS HS LB.
Proof.
  intros WS HS LB I P m m' L HL H HP a Ha.
  destruct (lag_s _ _ _ _ _ HL) as (s1 & _ & s2 & _). destruct (lag_w _ _ _ _ _ HL) as (w1 & _ & w2 & _).
  destruct (lag_p _ _ _ _ _ HL) as (p1 & _ & p2 & _).
  destruct (lag_h _ _ _ _ _ HL) as (h1 & _ & h2 & _). destruct (lag_b _ _ _ _ _ HL) as (b1 & _ & b2 & _).
  apply H. unfold wa. rewrite unsigned_lit by (unfold in_dblocksAG in Ha; lia). apply HP. exact Ha.
Qed.

(** The geometry's size ranges as a class, so a twin section's lemmas take them as an implicit instance and keep
    their positional arities: the caller's own instance, or (Hint Extern) any sized rep in its context. *)
(** r26 (      ): the sizes are powers of two of at least 2^7, so each is a multiple of 128.  The ASan shadow reads
    of the four buffers need it (ZA_kit.shz_rd asks [n mod 8 = 0] of the live chunk (dl_Ab L, 4 * lbG) ...), and
    ranges alone do not give it. *)
Lemma pow2_mod128 : forall k, 7 <= k -> 2 ^ k mod 128 = 0.
Proof.
  intros k Hk. replace k with ((k - 7) + 7) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 7) with 128.
  apply Z_mod_mult.
Qed.
Lemma geoAG_align : forall s, geoAG s ->
  ds_w_size s mod 128 = 0 /\ ds_hash_size s mod 128 = 0 /\ ds_lit_bufsize s mod 128 = 0.
Proof.
  intros s (Wb & Ew & Hb & Eh & El). rewrite Ew, Eh, El.
  split; [apply pow2_mod128; lia|]. split; apply pow2_mod128; lia.
Qed.

Class geoR (ws hs lb : Z) : Prop := mkGeoR {
  geoR_w : 512 <= ws <= 32768; geoR_h : 256 <= hs <= 65536; geoR_l : 128 <= lb <= 32768;
  geoR_wa : ws mod 128 = 0; geoR_ha : hs mod 128 = 0; geoR_la : lb mod 128 = 0 }.

Lemma geoR_of_geo : forall s, geoAG s -> geoR (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s).
Proof.
  intros s G. destruct (geoAG_ranges _ G) as (A & B & C). destruct (geoAG_align _ G) as (D & E & F).
  constructor; assumption.
Qed.
Lemma geoR_of_s : forall B I segs m L s WS HS LB, DSTxAGs B I segs m L s WS HS LB -> geoR WS HS LB.
Proof.
  intros B I segs m L s WS HS LB D. destruct (geoAG_ranges _ (stg_geo _ _ _ _ _ _ _ _ _ D)) as (A & B0 & C).
  destruct (geoAG_align _ (stg_geo _ _ _ _ _ _ _ _ _ D)) as (Dw & Dh & Dl).
  destruct (stg_sz _ _ _ _ _ _ _ _ _ D) as (E1 & E2 & E3). rewrite E1, E2, E3 in *. constructor; assumption.
Qed.
Lemma geoR_of_rep : forall I segs m L s WS HS LB, DREPAGs I segs m L s WS HS LB -> geoR WS HS LB.
Proof. intros I segs m L s WS HS LB [_ D]. exact (geoR_of_s _ _ _ _ _ _ _ _ _ D). Qed.
Lemma geoR_of_repq : forall I segs m L s WS HS LB z, DREPqAGs I segs m L s WS HS LB z -> geoR WS HS LB.
Proof. intros I segs m L s WS HS LB z [_ D]. exact (geoR_of_s _ _ _ _ _ _ _ _ _ D). Qed.

(* r40: after open_DSTAGs the rep is gone; its GEO and SZ pieces still give the instance *)
Lemma geoR_of_gsz : forall s a b c, geoAG s -> dszAG s a b c -> geoR a b c.
Proof. intros s a b c G (E1 & E2 & E3). subst a b c. exact (geoR_of_geo s G). Qed.

Ltac geoR_find :=
  match goal with
  | G : geoAG ?s, Z : dszAG ?s ?a ?b ?c |- geoR ?a ?b ?c => exact (geoR_of_gsz s a b c G Z)
  | H : DSTxAGs _ _ _ _ _ _ ?a ?b ?c |- geoR ?a ?b ?c => exact (geoR_of_s _ _ _ _ _ _ _ _ _ H)
  | H : DSTAGs _ _ _ _ _ ?a ?b ?c |- geoR ?a ?b ?c => exact (geoR_of_s _ _ _ _ _ _ _ _ _ H)
  | H : DSTiAGs _ _ _ _ _ ?a ?b ?c |- geoR ?a ?b ?c => exact (geoR_of_s _ _ _ _ _ _ _ _ _ H)
  | H : DREPAGs _ _ _ _ _ ?a ?b ?c |- geoR ?a ?b ?c => exact (geoR_of_rep _ _ _ _ _ _ _ _ H)
  | H : DREPqAGs _ _ _ _ _ ?a ?b ?c _ |- geoR ?a ?b ?c => exact (geoR_of_repq _ _ _ _ _ _ _ _ _ H)
  | H : geoAG ?s |- geoR (ds_w_size ?s) (ds_hash_size ?s) (ds_lit_bufsize ?s) => exact (geoR_of_geo s H)
  end.
#[export] Hint Extern 3 (geoR _ _ _) => geoR_find : typeclass_instances.

(** A state's sizes are the given ones, as a class (so twin lemmas about a section state take it implicitly):
    found from the caller's own instance, or (Hint Extern) any sized rep of that state in its context. *)
Class szR (s : deflate_state) (ws hs lb : Z) : Prop := mkSzR {
  szR_w : ds_w_size s = ws; szR_h : ds_hash_size s = hs; szR_l : ds_lit_bufsize s = lb }.
Lemma szR_of_s : forall B I segs m L s WS HS LB, DSTxAGs B I segs m L s WS HS LB -> szR s WS HS LB.
Proof. intros B I segs m L s WS HS LB D. destruct (stg_sz _ _ _ _ _ _ _ _ _ D) as (E1 & E2 & E3). constructor; assumption. Qed.
Ltac szR_find :=
  match goal with
  | H : DSTxAGs _ _ _ _ _ ?s ?a ?b ?c |- szR ?s ?a ?b ?c => exact (szR_of_s _ _ _ _ _ _ _ _ _ H)
  | H : DSTAGs _ _ _ _ ?s ?a ?b ?c |- szR ?s ?a ?b ?c => exact (szR_of_s _ _ _ _ _ _ _ _ _ H)
  | H : DSTiAGs _ _ _ _ ?s ?a ?b ?c |- szR ?s ?a ?b ?c => exact (szR_of_s _ _ _ _ _ _ _ _ _ H)
  | H : DREPAGs _ _ _ _ ?s ?a ?b ?c |- szR ?s ?a ?b ?c => exact (szR_of_s _ _ _ _ _ _ _ _ _ (proj2 H))
  | H : DREPqAGs _ _ _ _ ?s ?a ?b ?c _ |- szR ?s ?a ?b ?c => exact (szR_of_s _ _ _ _ _ _ _ _ _ (proj2 H))
  | H : dszAG ?s ?a ?b ?c |- szR ?s ?a ?b ?c => exact (mkSzR _ _ _ _ (proj1 H) (proj1 (proj2 H)) (proj2 (proj2 H)))
  | |- szR ?s (ds_w_size ?s) (ds_hash_size ?s) (ds_lit_bufsize ?s) => exact (mkSzR _ _ _ _ eq_refl eq_refl eq_refl)
  end.
#[export] Hint Extern 3 (szR _ _ _ _) => szR_find : typeclass_instances.

(** For lia: the size ranges of every size instance, and the size links of every sized rep, in the context. *)
Ltac geo_facts :=
  repeat match goal with
  | G : geoR ?a ?b ?c |- _ =>
      lazymatch goal with
      | _ : 512 <= a <= 32768 |- _ => fail
      | _ => let x := fresh "GFw" in let y := fresh "GFh" in let z := fresh "GFl" in pose proof G as [x y z ?GFq ?GFq ?GFq]
      end
  | H : DSTxAGs _ _ _ _ _ ?s ?a ?b ?c |- _ =>
      lazymatch goal with
      | _ : ds_w_size s = a, _ : ds_hash_size s = b, _ : ds_lit_bufsize s = c |- _ => fail
      | _ => let x := fresh "GFz" in let y := fresh "GFz" in let z := fresh "GFz" in
             destruct (stg_sz _ _ _ _ _ _ _ _ _ H) as (x & y & z);
             pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ H) as [?GFq ?GFq ?GFq ?GFq ?GFq ?GFq]
      end
  | H : DSTAGs _ _ _ _ ?s ?a ?b ?c |- _ =>
      lazymatch goal with
      | _ : ds_w_size s = a, _ : ds_hash_size s = b, _ : ds_lit_bufsize s = c |- _ => fail
      | _ => let x := fresh "GFz" in let y := fresh "GFz" in let z := fresh "GFz" in
             destruct (stg_sz _ _ _ _ _ _ _ _ _ H) as (x & y & z);
             pose proof (geoR_of_s _ _ _ _ _ _ _ _ _ H) as [?GFq ?GFq ?GFq ?GFq ?GFq ?GFq]
      end
  | H : DREPAGs _ _ _ _ ?s ?a ?b ?c |- _ =>
      lazymatch goal with
      | _ : ds_w_size s = a, _ : ds_hash_size s = b, _ : ds_lit_bufsize s = c |- _ => fail
      | _ => let x := fresh "GFz" in let y := fresh "GFz" in let z := fresh "GFz" in
             destruct (stg_sz _ _ _ _ _ _ _ _ _ (proj2 H)) as (x & y & z);
             pose proof (geoR_of_rep _ _ _ _ _ _ _ _ H) as [?GFq ?GFq ?GFq ?GFq ?GFq ?GFq]
      end
  | S : szR ?s ?a ?b ?c |- _ =>
      lazymatch goal with
      | _ : ds_w_size s = a, _ : ds_hash_size s = b, _ : ds_lit_bufsize s = c |- _ => fail
      | _ => pose proof S as [?GFq ?GFq ?GFq]
      end
  | S : dszAG ?s ?a ?b ?c |- _ =>
      lazymatch goal with
      | _ : ds_w_size s = a, _ : ds_hash_size s = b, _ : ds_lit_bufsize s = c |- _ => fail
      | _ => let x := fresh "GFz" in let y := fresh "GFz" in let z := fresh "GFz" in pose proof S as (x & y & z)
      end
  | H : geoAG ?s |- _ =>
      lazymatch goal with
      | _ : 512 <= ds_w_size s <= 32768 |- _ => fail
      | _ => pose proof (geoAG_ranges _ H) as (?GFq & ?GFq & ?GFq); pose proof (geoAG_align _ H) as (?GFq & ?GFq & ?GFq)
      end
  end.

(** A/ZG_dkit's [tr_groupsA], then the four buffers at the given sizes; and the openers.
    (r51: the size and disjointness side goals try geo_facts too: with the sizes' ranges only in a geoR instance,
    slia failed and `repeat match` dropped the buffer silently, leaving it at the old memory.) *)
Ltac szside := first [slia | geo_facts; lia].
(* r52: c13's transports proved a buffer's disjointness from the state block with the layout's separations in reach;
   the sized side goals get them from any dlay_okAG in the context (lag_* are its fields) *)
Ltac lay_sepsAG :=
  match goal with
  | H : dlay_okAG _ _ _ _ _ |- _ =>
      let a := fresh "SEPa" in let b := fresh "SEPa" in let c := fresh "SEPa" in let d := fresh "SEPa" in
      let e := fresh "SEPa" in let f := fresh "SEPa" in let g := fresh "SEPa" in let h := fresh "SEPa" in
      let i := fresh "SEPa" in let j := fresh "SEPa" in
      pose proof (lag_sw _ _ _ _ _ H) as a; pose proof (lag_sp _ _ _ _ _ H) as b; pose proof (lag_sh _ _ _ _ _ H) as c;
      pose proof (lag_sb _ _ _ _ _ H) as d; pose proof (lag_wp _ _ _ _ _ H) as e; pose proof (lag_wh _ _ _ _ _ H) as f;
      pose proof (lag_wb _ _ _ _ _ H) as g; pose proof (lag_ph _ _ _ _ _ H) as h; pose proof (lag_pb _ _ _ _ _ H) as i;
      pose proof (lag_hb _ _ _ _ _ H) as j;
      unfold apart in a, b, c, d, e, f, g, h, i, j
  end.
Ltac djside := cbn [disjoint_from];
  first [slia | geo_facts; slia | geo_facts; lia | lay_sepsAG; geo_facts; lia].
Ltac tr_groupsAGs MUf :=
  tr_groupsA MUf;
  lazymatch type of MUf with
  | munch ?W ?ma ?mb =>
      repeat match goal with
      | H : dwinGs ?sg ma ?L ?s ?z |- _ => apply (@dwinGs_munch sg ma mb L s z W) in H; [ | exact MUf | szside | djside ]
      | H : dprevGs ?sg ma ?L ?s ?z |- _ => apply (@dprevGs_munch sg ma mb L s z W) in H; [ | exact MUf | szside | djside ]
      | H : dheadGs ?sg ma ?L ?s ?z |- _ => apply (@dheadGs_munch sg ma mb L s z W) in H; [ | exact MUf | szside | djside ]
      | H : dpendGs ?sg ma ?L ?s ?z |- _ => apply (@dpendGs_munch sg ma mb L s z W) in H; [ | exact MUf | szside | djside ]
      end
  end.
Ltac open_DSTAGs ST :=
  let HA := fresh "GA" in let HB := fresh "GB" in let HC := fresh "GC" in let HD := fresh "GD" in
  let Hlt := fresh "Glt" in let Hdt := fresh "Gdt" in let Hbt := fresh "Gbt" in let Hblc := fresh "Gblc" in
  let Hheap := fresh "Gheap" in let Hdep := fresh "Gdep" in
  let Hwin := fresh "Gwin" in let Hprev := fresh "Gprev" in let Hhead := fresh "Ghead" in let Hpend := fresh "Gpend" in
  let Hlens := fresh "LENS" in let Hlay := fresh "LAY" in let Hgeo := fresh "GEO" in let Hsz := fresh "SZ" in
  destruct ST as [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo Hsz];
  let Ew := fresh "GSZw" in let Eh := fresh "GSZh" in let El := fresh "GSZl" in pose proof Hsz as (Ew & Eh & El); geo_facts.
Ltac open_winGs H := unfold dwinGs in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LW" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_pendGs H := unfold dpendGs in H;
  lazymatch type of H with u8arr _ _ _ (av8 ?a ?n) => let LW := fresh "LPB" in pose proof (av8_zlength a n ltac:(lia)) as LW end.
Ltac open_u16Gs H := unfold dprevGs, dheadGs, u16arr in H;
  lazymatch type of H with u8arr _ _ _ (u16s (av16 ?a ?n)) => let LW := fresh "L16" in pose proof (av16_zlength a n ltac:(lia)) as LW end.
(** ZA_trkit's [mv_group] for one sized buffer: an Ltac constr argument is elaborated before the application, so the
    munch lemma's implicit size would take W's place; its 0 <= size premise is the third goal. *)
Ltac mv_groupGs H MUx :=
  lazymatch type of MUx with
  | munch ?W ?ma ?mb =>
      lazymatch type of H with
      | dwinGs ?sg ma ?L ?s ?z => apply (@dwinGs_munch sg ma mb L s z W) in H
      | dprevGs ?sg ma ?L ?s ?z => apply (@dprevGs_munch sg ma mb L s z W) in H
      | dheadGs ?sg ma ?L ?s ?z => apply (@dheadGs_munch sg ma mb L s z W) in H
      | dpendGs ?sg ma ?L ?s ?z => apply (@dpendGs_munch sg ma mb L s z W) in H
      end;
      [ | exact MUx | first [slia | geo_facts; lia] | cbn [disjoint_from]; first [slia | geo_facts; slia] ]
  end.

Lemma DSTAGs_set_strm : forall B I segs (m : mem) L s c WS HS LB, (B I segs m L s -> B I segs m L (set_strm s c)) ->
  DSTxAGs B I segs m L s WS HS LB -> DSTxAGs B I segs m L (set_strm s c) WS HS LB.
Proof.
  intros B I segs m L s c WS HS LB HB [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay Hgeo Hsz].
  constructor; [exact HA| exact (HB HB0)| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay| exact Hgeo| exact Hsz].
  destruct Hlens as [L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13].
  constructor; [exact L1| exact L2| exact L3| exact L4| exact L5| exact L6| exact L7| exact L8| exact L9| exact L10| exact L11| exact L12| exact L13].
Qed.
