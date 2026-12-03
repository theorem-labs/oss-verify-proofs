(*               (          ): W5BR/A/ZG_drepG.v from W5AR/A/ZG_drepG.v, stage md5                                  *)
(** * W5BR.A.ZG_drepG — the ASan deflate rep at every deflateInit2 geometry (mmap-port,           ; the ASan carry's
      deflate gap classes 1 + 2, road (B); NON-breaking, beside A/ZG_drep, whose names keep the old sizes)

    A/ZG_drep generalized the way W5R/P/Z_drepG generalizes P/Z_drep: the four buffer sizes are the state's own
    fields (window [2 * w_size] bytes, prev [w_size] and head [hash_size] u16 entries, pending_buf [4 * lit_bufsize]
    bytes); [geoAG] is deflateInit2's geometry (windowBits 9..15, memLevel 1..9); [dlay_okAG] / [dlay_belowAG] /
    [dchunksAG] / [in_dblocksAG] take the sizes as arguments; [DSTxAG] / [DSTAG] / [DREPAG] / [DREPqAG] are
    A/ZG_drep's DSTx / DST / DREP / DREPq with the state's sizes.  [dlay_okA_G] / [DSTx_AG] show that A/ZG_drep's rep
    is the instance at w_size = hash_size = 32768, lit_bufsize = 16384.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Tac Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.P Require Import Z_kit Z_dview Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.A Require Import Shadow ZG_dview ZG_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Z Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Lib Require Import Fcsr0.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* The geometry and the layout at given sizes                                *)
(* ------------------------------------------------------------------------- *)

(** deflateInit2's geometry on a state. *)
Definition geoAG (s : deflate_state) : Prop :=
  9 <= ds_w_bits s <= 15 /\ ds_w_size s = 2 ^ ds_w_bits s
  /\ 8 <= ds_hash_bits s <= 16 /\ ds_hash_size s = 2 ^ ds_hash_bits s
  /\ ds_lit_bufsize s = 2 ^ (ds_hash_bits s - 1).

Lemma geoAG_ranges : forall s, geoAG s ->
  512 <= ds_w_size s <= 32768 /\ 256 <= ds_hash_size s <= 65536 /\ 128 <= ds_lit_bufsize s <= 32768.
Proof.
  intros s (Wb & Ew & Hb & Eh & El). rewrite Ew, Eh, El.
  assert (P : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b) by (intros a b Hab; apply Z.pow_le_mono_r; lia).
  split; [split; [apply (P 9) | apply (P _ 15)] | split; [split; [apply (P 8) | apply (P _ 16)]
          | split; [apply (P 7) | apply (P _ 15)]]]; lia.
Qed.

Record dlay_okAG (I : dimg) (L : dlay) (WS HS LB : Z) : Prop := mkDLokAG {
  lag_s : 0 < dl_As L /\ dl_As L mod 16 = 0 /\ dl_As L + DS_SIZE <= 2^47 /\ (dl_As L + DS_SIZE <= 0x10000 \/ di_top I <= dl_As L);
  lag_w : 0 < dl_Aw L /\ dl_Aw L mod 16 = 0 /\ dl_Aw L + 2 * WS <= 2^47 /\ (dl_Aw L + 2 * WS <= 0x10000 \/ di_top I <= dl_Aw L);
  lag_p : 0 < dl_Ap L /\ dl_Ap L mod 16 = 0 /\ dl_Ap L + 2 * WS <= 2^47 /\ (dl_Ap L + 2 * WS <= 0x10000 \/ di_top I <= dl_Ap L);
  lag_h : 0 < dl_Ah L /\ dl_Ah L mod 16 = 0 /\ dl_Ah L + 2 * HS <= 2^47 /\ (dl_Ah L + 2 * HS <= 0x10000 \/ di_top I <= dl_Ah L);
  lag_b : 0 < dl_Ab L /\ dl_Ab L mod 16 = 0 /\ dl_Ab L + 4 * LB <= 2^47 /\ (dl_Ab L + 4 * LB <= 0x10000 \/ di_top I <= dl_Ab L);

  lag_S : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 <= 2^47 /\ di_top I <= dl_S L;

  lag_sw : apart (dl_As L) DS_SIZE (dl_Aw L) (2 * WS);
  lag_sp : apart (dl_As L) DS_SIZE (dl_Ap L) (2 * WS);
  lag_sh : apart (dl_As L) DS_SIZE (dl_Ah L) (2 * HS);
  lag_sb : apart (dl_As L) DS_SIZE (dl_Ab L) (4 * LB);
  lag_wp : apart (dl_Aw L) (2 * WS) (dl_Ap L) (2 * WS);
  lag_wh : apart (dl_Aw L) (2 * WS) (dl_Ah L) (2 * HS);
  lag_wb : apart (dl_Aw L) (2 * WS) (dl_Ab L) (4 * LB);
  lag_ph : apart (dl_Ap L) (2 * WS) (dl_Ah L) (2 * HS);
  lag_pb : apart (dl_Ap L) (2 * WS) (dl_Ab L) (4 * LB);
  lag_hb : apart (dl_Ah L) (2 * HS) (dl_Ab L) (4 * LB);
  lag_Ss : apart (dl_S L) 112 (dl_As L) DS_SIZE;
  lag_Sw : apart (dl_S L) 112 (dl_Aw L) (2 * WS);
  lag_Sp : apart (dl_S L) 112 (dl_Ap L) (2 * WS);
  lag_Sh : apart (dl_S L) 112 (dl_Ah L) (2 * HS);
  lag_Sb : apart (dl_S L) 112 (dl_Ab L) (4 * LB);

  lag_zs : sh_apart (dl_S L) (dl_As L) DS_SIZE;
  lag_zw : sh_apart (dl_S L) (dl_Aw L) (2 * WS);
  lag_zp : sh_apart (dl_S L) (dl_Ap L) (2 * WS);
  lag_zh : sh_apart (dl_S L) (dl_Ah L) (2 * HS);
  lag_zb : sh_apart (dl_S L) (dl_Ab L) (4 * LB);
  lag_zS : sh_apart (dl_S L) (dl_S L) 112
}.

Definition dlay_belowAG (L : dlay) (WS HS LB : Z) (lo hi : Z) : Prop :=
  0x10000 <= lo /\ dl_As L + DS_SIZE <= lo /\ dl_Aw L + 2 * WS <= lo /\ dl_Ap L + 2 * WS <= lo /\ dl_Ah L + 2 * HS <= lo
  /\ dl_Ab L + 4 * LB <= lo /\ dl_S L + 112 <= lo /\ lo <= hi.

Definition dchunksAG (L : dlay) (WS HS LB : Z) : list (Z * Z) :=
  [(dl_Ab L, 4 * LB); (dl_Ah L, 2 * HS); (dl_Ap L, 2 * WS); (dl_Aw L, 2 * WS); (dl_As L, 5968)].

Definition in_dblocksAG (L : dlay) (WS HS LB : Z) (a : Z) : Prop :=
  dl_As L <= a < dl_As L + DS_SIZE \/ dl_Aw L <= a < dl_Aw L + 2 * WS \/ dl_Ap L <= a < dl_Ap L + 2 * WS
  \/ dl_Ah L <= a < dl_Ah L + 2 * HS \/ dl_Ab L <= a < dl_Ab L + 4 * LB.

(** A/ZG_drep's layout facts are the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma dlay_okA_G : forall I L, dlay_okA I L <-> dlay_okAG I L 32768 32768 16384.
Proof. intros I L. split; intros []; constructor; assumption. Qed.
Lemma dlay_below_AG : forall L lo hi, dlay_below L lo hi <-> dlay_belowAG L 32768 32768 16384 lo hi.
Proof. intros L lo hi. unfold dlay_below, dlay_belowAG. lia. Qed.
Lemma dchunks_AG : forall L, dchunks L = dchunksAG L 32768 32768 16384.
Proof. reflexivity. Qed.
Lemma in_dblocks_AG : forall L a, in_dblocks L a <-> in_dblocksAG L 32768 32768 16384 a.
Proof. intros L a. unfold in_dblocks, in_dblocksAG. lia. Qed.

(* ------------------------------------------------------------------------- *)
(* The four buffers at the state's sizes, and the rep                        *)
(* ------------------------------------------------------------------------- *)

Section GroupsG.
Variables (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state).
Definition dwinG : Prop := u8arr segs m (dl_Aw L) (av8 (ds_window s) (2 * ds_w_size s)).
Definition dprevG : Prop := u16arr segs m (dl_Ap L) (av16 (ds_prev s) (ds_w_size s)).
Definition dheadG : Prop := u16arr segs m (dl_Ah L) (av16 (ds_head s) (ds_hash_size s)).
Definition dpendG : Prop := u8arr segs m (dl_Ab L) (av8 (ds_pending_buf s) (4 * ds_lit_bufsize s)).
End GroupsG.

Record dlensAG (s : deflate_state) : Prop := mkDLensAG {
  lnag_ltf : arr_len (ds_dyn_ltree_fc s) = 573; lnag_ltd : arr_len (ds_dyn_ltree_dl s) = 573;
  lnag_dtf : arr_len (ds_dyn_dtree_fc s) = 61;  lnag_dtd : arr_len (ds_dyn_dtree_dl s) = 61;
  lnag_btf : arr_len (ds_bl_tree_fc s) = 39;    lnag_btd : arr_len (ds_bl_tree_dl s) = 39;
  lnag_blc : arr_len (ds_bl_count s) = 16;      lnag_heap : arr_len (ds_heap s) = 573;
  lnag_dep : arr_len (ds_depth s) = 573;
  lnag_win : arr_len (ds_window s) = 2 * ds_w_size s;    lnag_prev : arr_len (ds_prev s) = ds_w_size s;
  lnag_head : arr_len (ds_head s) = ds_hash_size s;      lnag_pend : arr_len (ds_pending_buf s) = 4 * ds_lit_bufsize s
}.

Record DSTxAG (B : dimg -> list Segment -> mem -> dlay -> deflate_state -> Prop) (I : dimg) (segs : list Segment)
    (m : mem) (L : dlay) (s : deflate_state) : Prop := mkDSTAG {
  stag_A : dsA segs m L s; stag_B : B I segs m L s; stag_C : dsC segs m L s; stag_D : dsD segs m L s;
  stag_lt : dlt segs m L s; stag_dt : ddt segs m L s; stag_bt : dbt segs m L s; stag_blc : dblc segs m L s;
  stag_heap : dheap segs m L s; stag_dep : ddep segs m L s;
  stag_win : dwinG segs m L s; stag_prev : dprevG segs m L s; stag_head : dheadG segs m L s; stag_pend : dpendG segs m L s;
  stag_lens : dlensAG s;
  stag_lay : dlay_okAG I L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s);
  stag_geo : geoAG s
}.

(** The state has a walk context's geometry. *)
Definition dszAG (X : deflate_state) (WS HS LB : Z) : Prop :=
  ds_w_size X = WS /\ ds_hash_size X = HS /\ ds_lit_bufsize X = LB.

Definition DSTAG := DSTxAG dsB.
Definition DSTiAG := DSTxAG dsBi.
Definition DREPAG (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) : Prop :=
  dzs I segs m L (ds_strm s) /\ DSTAG I segs m L s.
Definition DREPqAG (I : dimg) (segs : list Segment) (m : mem) (L : dlay) (s : deflate_state) (z : zstrm) : Prop :=
  dzq I segs m L z /\ DSTAG I segs m L s.

(** A/ZG_drep's rep is the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma DSTx_AG : forall B I segs m L s, DSTx B I segs m L s -> ds_w_size s = 32768 -> ds_hash_size s = 32768 ->
  ds_lit_bufsize s = 16384 -> geoAG s -> DSTxAG B I segs m L s.
Proof.
  intros B I segs m L s [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay] Ew Eh El G.
  destruct Hlens as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
  constructor; try assumption.
  - unfold dwinG. rewrite Ew. exact Hwin.
  - unfold dprevG. rewrite Ew. exact Hprev.
  - unfold dheadG. rewrite Eh. exact Hhead.
  - unfold dpendG. rewrite El. exact Hpend.
  - constructor; try assumption; [rewrite Ew | rewrite Ew | rewrite Eh | rewrite El]; assumption.
  - rewrite Ew, Eh, El. apply dlay_okA_G. exact Hlay.
Qed.

(* ------------------------------------------------------------------------- *)
(* Frames                                                                    *)
(* ------------------------------------------------------------------------- *)

Section FrameG.
Variables (I : dimg) (segs : list Segment) (m m' : mem) (L : dlay) (s : deflate_state).

Lemma dwinG_agree : dwinG segs m L s -> agree_iv (dl_Aw L) (dl_Aw L + 2 * ds_w_size s) m m' -> 0 <= ds_w_size s ->
  dwinG segs m' L s.
Proof. intros H AG P. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dwinG_munch : forall W, dwinG segs m L s -> munch W m m' -> 0 <= ds_w_size s ->
  disjoint_from W (dl_Aw L) (2 * ds_w_size s) -> dwinG segs m' L s.
Proof.
  intros W H MU P D. apply dwinG_agree; [exact H| | exact P]. pose proof (u8arr_bound segs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dprevG_agree : dprevG segs m L s -> agree_iv (dl_Ap L) (dl_Ap L + 2 * ds_w_size s) m m' -> 0 <= ds_w_size s ->
  dprevG segs m' L s.
Proof. intros H AG P. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dprevG_munch : forall W, dprevG segs m L s -> munch W m m' -> 0 <= ds_w_size s ->
  disjoint_from W (dl_Ap L) (2 * ds_w_size s) -> dprevG segs m' L s.
Proof.
  intros W H MU P D. apply dprevG_agree; [exact H| | exact P]. pose proof (u16arr_bound segs m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dheadG_agree : dheadG segs m L s -> agree_iv (dl_Ah L) (dl_Ah L + 2 * ds_hash_size s) m m' ->
  0 <= ds_hash_size s -> dheadG segs m' L s.
Proof. intros H AG P. apply (u16arr_agree segs m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dheadG_munch : forall W, dheadG segs m L s -> munch W m m' -> 0 <= ds_hash_size s ->
  disjoint_from W (dl_Ah L) (2 * ds_hash_size s) -> dheadG segs m' L s.
Proof.
  intros W H MU P D. apply dheadG_agree; [exact H| | exact P]. pose proof (u16arr_bound segs m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Lemma dpendG_agree : dpendG segs m L s -> agree_iv (dl_Ab L) (dl_Ab L + 4 * ds_lit_bufsize s) m m' ->
  0 <= ds_lit_bufsize s -> dpendG segs m' L s.
Proof. intros H AG P. apply (u8arr_agree segs m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dpendG_munch : forall W, dpendG segs m L s -> munch W m m' -> 0 <= ds_lit_bufsize s ->
  disjoint_from W (dl_Ab L) (4 * ds_lit_bufsize s) -> dpendG segs m' L s.
Proof.
  intros W H MU P D. apply dpendG_agree; [exact H| | exact P]. pose proof (u8arr_bound segs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_iv_of_munch W); [exact MU| lia| lia| exact D].
Qed.

Definition ag_blocksAG : Prop :=
  forall a, in_dblocksAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) a -> m' (wa a) = m (wa a).

Lemma ag_blocksAG_iv : forall lo hi, ag_blocksAG ->
  (forall a, lo <= a < hi -> in_dblocksAG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) a) -> agree_iv lo hi m m'.
Proof. intros lo hi AB H a Ha. apply AB, H, Ha. Qed.

Lemma DSTxAG_agree : forall B,
  (B I segs m L s -> agree_iv (dl_As L + 2904) (dl_As L + 2904 + 72) m m' -> B I segs m' L s) ->
  DSTxAG B I segs m L s -> ag_blocksAG -> DSTxAG B I segs m' L s.
Proof.
  intros B HB [] AB.
  pose proof (geoAG_ranges _ stag_geo0) as (Rw & Rh & Rl).
  assert (G : forall lo hi, dl_As L <= lo -> hi <= dl_As L + 5968 -> agree_iv lo hi m m')
    by (intros lo hi H1 H2; apply ag_blocksAG_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia).
  constructor.
  - apply (dsA_agree segs m m'); [assumption| apply G; lia].
  - apply HB; [assumption| apply G; lia].
  - apply (dsC_agree segs m m'); [assumption| apply G; lia].
  - apply (dsD_agree segs m m'); [assumption| apply G; lia].
  - apply (dlt_agree segs m m'); [assumption| apply G; lia].
  - apply (ddt_agree segs m m'); [assumption| apply G; lia].
  - apply (dbt_agree segs m m'); [assumption| apply G; lia].
  - apply (dblc_agree segs m m'); [assumption| apply G; lia].
  - apply (dheap_agree segs m m'); [assumption| apply G; lia].
  - apply (ddep_agree segs m m'); [assumption| apply G; lia].
  - apply dwinG_agree; [assumption| apply ag_blocksAG_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - apply dprevG_agree; [assumption| apply ag_blocksAG_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - apply dheadG_agree; [assumption| apply ag_blocksAG_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - apply dpendG_agree; [assumption| apply ag_blocksAG_iv; [exact AB|]; intros a Ha; unfold in_dblocksAG; lia| lia].
  - assumption.
  - assumption.
  - assumption.
Qed.
Lemma DSTAG_agree : DSTAG I segs m L s -> ag_blocksAG -> DSTAG I segs m' L s.
Proof. apply DSTxAG_agree. intros H AG. apply (dsB_agree I segs m m'); [exact H| exact AG]. Qed.
Lemma DSTiAG_agree : DSTiAG I segs m L s -> ag_blocksAG -> DSTiAG I segs m' L s.
Proof. apply DSTxAG_agree. intros H AG. apply (dsBi_agree I segs m m'); [exact H| exact AG]. Qed.

Lemma DREPAG_agree : DREPAG I segs m L s -> ag_blocksAG -> agree_iv (dl_S L) (dl_S L + 112) m m' ->
  DREPAG I segs m' L s.
Proof. intros [Z D] AB AS. split; [eapply (dzs_agree I segs m m'); eauto| apply DSTAG_agree; assumption]. Qed.

Lemma DREPqAG_agree : forall z, DREPqAG I segs m L s z -> ag_blocksAG ->
  agree_iv (dl_S L + 48) (dl_S L + 112) m m' -> DREPqAG I segs m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply (dzq_agree I segs m m'); [exact Z|]| apply DSTAG_agree; assumption].
  eapply agree_iv_sub; [exact AS| lia| lia].
Qed.
End FrameG.

Lemma in_dchunksAG : forall L WS HS LB a, in_dblocksAG L WS HS LB a ->
  exists p n, In (p, n) (dchunksAG L WS HS LB) /\ p <= a < p + n.
Proof.
  intros L WS HS LB a H. unfold in_dblocksAG in H. unfold dchunksAG.
  destruct H as [H|[H|[H|[H|H]]]].
  - exists (dl_As L), 5968. split; [do 4 right; left; reflexivity| exact H].
  - exists (dl_Aw L), (2 * WS). split; [do 3 right; left; reflexivity| exact H].
  - exists (dl_Ap L), (2 * WS). split; [do 2 right; left; reflexivity| exact H].
  - exists (dl_Ah L), (2 * HS). split; [right; left; reflexivity| exact H].
  - exists (dl_Ab L), (4 * LB). split; [left; reflexivity| exact H].
Qed.

Lemma ag_blocksAG_munch : forall I W (m m' : mem) L s,
  dlay_okAG I L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) -> munch W m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Aw L) (2 * ds_w_size s)
  -> disjoint_from W (dl_Ap L) (2 * ds_w_size s) -> disjoint_from W (dl_Ah L) (2 * ds_hash_size s)
  -> disjoint_from W (dl_Ab L) (4 * ds_lit_bufsize s) -> ag_blocksAG m m' L s.
Proof.
  intros I W m m' L s HL MU D0 D1 D2 D3 D4.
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
