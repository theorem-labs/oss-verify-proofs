(** * W5R.P.Z_drepG — the deflate rep at every deflateInit2 geometry (mmap-port,           ; geometry pin sample,
      layer (i);           s3: NON-breaking, beside Z_drep, whose names keep the old sizes)

    The four buffer sizes are the state's own fields: the window is [2 * w_size] bytes, prev [w_size] and head
    [hash_size] u16 entries, pending_buf [4 * lit_bufsize] bytes (zlib's LIT_BUFS = 4).  [geoG] is deflateInit2's
    geometry: windowBits 9..15 (8 is raised to 9), memLevel 1..9, so w_size = 2^w_bits, hash_size = 2^hash_bits,
    lit_bufsize = 2^(hash_bits - 1).  The layout's blocks take the sizes as arguments ([dlay_okG]); [DSTxG] /
    [DSTG] / [DREPG] are Z_drep's DSTx / DST / DREP with the state's sizes.  [dlay_ok_G] / [DST_G] show that Z_drep's
    rep is the instance at w_size = hash_size = 32768, lit_bufsize = 16384.  NEW. *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Lib.Tac asan_agrees.Lib.Image asan_agrees.Lib.Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P.Z_kit.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_agrees.ZL2W.RtImage.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.W5R.P.Z_drep.
Local Notation psegs := RtImage.rt_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* The geometry and the layout at given sizes                                *)
(* ------------------------------------------------------------------------- *)

(** deflateInit2's geometry on a state. *)
Definition geoG (s : deflate_state) : Prop :=
  9 <= ds_w_bits s <= 15 /\ ds_w_size s = 2 ^ ds_w_bits s
  /\ 8 <= ds_hash_bits s <= 16 /\ ds_hash_size s = 2 ^ ds_hash_bits s
  /\ ds_lit_bufsize s = 2 ^ (ds_hash_bits s - 1).

Lemma geoG_ranges : forall s, geoG s ->
  512 <= ds_w_size s <= 32768 /\ 256 <= ds_hash_size s <= 65536 /\ 128 <= ds_lit_bufsize s <= 32768.
Proof.
  intros s (Wb & Ew & Hb & Eh & El). rewrite Ew, Eh, El.
  assert (P : forall a b, 0 <= a <= b -> 2 ^ a <= 2 ^ b) by (intros a b Hab; apply Z.pow_le_mono_r; lia).
  split; [split; [apply (P 9) | apply (P _ 15)] | split; [split; [apply (P 8) | apply (P _ 16)]
          | split; [apply (P 7) | apply (P _ 15)]]]; lia.
Qed.

Definition dfootG (L : dlay) (WS HS LB : Z) : list ivl :=
  [(dl_S L, dl_S L + 112); (dl_As L, dl_As L + DS_SIZE); (dl_Aw L, dl_Aw L + 2 * WS); (dl_Ap L, dl_Ap L + 2 * WS);
   (dl_Ah L, dl_Ah L + 2 * HS); (dl_Ab L, dl_Ab L + 4 * LB)].

Record dlay_okG (L : dlay) (WS HS LB : Z) : Prop := mkDLokG {
  lgo_s : blk_ok (dl_As L) DS_SIZE;
  lgo_w : blk_ok (dl_Aw L) (2 * WS);
  lgo_p : blk_ok (dl_Ap L) (2 * WS);
  lgo_h : blk_ok (dl_Ah L) (2 * HS);
  lgo_b : blk_ok (dl_Ab L) (4 * LB);
  lgo_S : 0 < dl_S L /\ dl_S L mod 8 = 0 /\ dl_S L + 112 < 2^63;
  lgo_sw : apart (dl_As L) DS_SIZE (dl_Aw L) (2 * WS);
  lgo_sp : apart (dl_As L) DS_SIZE (dl_Ap L) (2 * WS);
  lgo_sh : apart (dl_As L) DS_SIZE (dl_Ah L) (2 * HS);
  lgo_sb : apart (dl_As L) DS_SIZE (dl_Ab L) (4 * LB);
  lgo_wp : apart (dl_Aw L) (2 * WS) (dl_Ap L) (2 * WS);
  lgo_wh : apart (dl_Aw L) (2 * WS) (dl_Ah L) (2 * HS);
  lgo_wb : apart (dl_Aw L) (2 * WS) (dl_Ab L) (4 * LB);
  lgo_ph : apart (dl_Ap L) (2 * WS) (dl_Ah L) (2 * HS);
  lgo_pb : apart (dl_Ap L) (2 * WS) (dl_Ab L) (4 * LB);
  lgo_hb : apart (dl_Ah L) (2 * HS) (dl_Ab L) (4 * LB);
  lgo_Ss : apart (dl_S L) 112 (dl_As L) DS_SIZE;
  lgo_Sw : apart (dl_S L) 112 (dl_Aw L) (2 * WS);
  lgo_Sp : apart (dl_S L) 112 (dl_Ap L) (2 * WS);
  lgo_Sh : apart (dl_S L) 112 (dl_Ah L) (2 * HS);
  lgo_Sb : apart (dl_S L) 112 (dl_Ab L) (4 * LB)
}.

Definition dlay_belowG (L : dlay) (WS HS LB : Z) (lo hi : Z) : Prop :=
  (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= lo /\ dl_As L + DS_SIZE <= lo /\ dl_Aw L + 2 * WS <= lo /\ dl_Ap L + 2 * WS <= lo /\ dl_Ah L + 2 * HS <= lo
  /\ dl_Ab L + 4 * LB <= lo /\ hi <= dl_S L.

Record dio_sepG (L : dlay) (WS HS LB : Z) (nin nout lo : Z) : Prop := mkDioG {
  iog_ni : 0 < dl_NI L /\ 0 <= nin /\ dl_NI L + nin <= lo;
  iog_no : 0 < dl_NO L /\ 0 <= nout /\ dl_NO L + nout <= lo;
  iog_img : dl_NO L + nout <= 0x10000 \/ (symaddr (((Symbols.Plain.Sec.s_bss + Symbols.Plain.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z) <= dl_NO L;
  iog_io : apart (dl_NI L) nin (dl_NO L) nout;
  iog_is : apart (dl_NI L) nin (dl_As L) DS_SIZE;  iog_iw : apart (dl_NI L) nin (dl_Aw L) (2 * WS);
  iog_ip : apart (dl_NI L) nin (dl_Ap L) (2 * WS);  iog_ih : apart (dl_NI L) nin (dl_Ah L) (2 * HS);
  iog_ib : apart (dl_NI L) nin (dl_Ab L) (4 * LB);
  iog_os : apart (dl_NO L) nout (dl_As L) DS_SIZE;  iog_ow : apart (dl_NO L) nout (dl_Aw L) (2 * WS);
  iog_op : apart (dl_NO L) nout (dl_Ap L) (2 * WS);  iog_oh : apart (dl_NO L) nout (dl_Ah L) (2 * HS);
  iog_ob : apart (dl_NO L) nout (dl_Ab L) (4 * LB)
}.

(** Z_drep's layout facts are the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma dlay_ok_G : forall L, dlay_ok L <-> dlay_okG L 32768 32768 16384.
Proof. intros L. split; intros []; constructor; assumption. Qed.
Lemma dlay_below_G : forall L lo hi, dlay_below L lo hi <-> dlay_belowG L 32768 32768 16384 lo hi.
Proof. intros L lo hi. unfold dlay_below, dlay_belowG. lia. Qed.
Lemma dio_sep_G : forall L nin nout lo, dio_sep L nin nout lo <-> dio_sepG L 32768 32768 16384 nin nout lo.
Proof. intros L nin nout lo. split; intros []; constructor; assumption. Qed.

(* ------------------------------------------------------------------------- *)
(* The four buffers at the state's sizes, and the rep                        *)
(* ------------------------------------------------------------------------- *)

Section GroupsG.
Variables (m : mem) (L : dlay) (s : deflate_state).
Definition dwinG : Prop := u8arr psegs m (dl_Aw L) (av8 (ds_window s) (2 * ds_w_size s)).
Definition dprevG : Prop := u16arr psegs m (dl_Ap L) (av16 (ds_prev s) (ds_w_size s)).
Definition dheadG : Prop := u16arr psegs m (dl_Ah L) (av16 (ds_head s) (ds_hash_size s)).
Definition dpendG : Prop := u8arr psegs m (dl_Ab L) (av8 (ds_pending_buf s) (4 * ds_lit_bufsize s)).
End GroupsG.

Record dlensG (s : deflate_state) : Prop := mkDLensG {
  lng_ltf : arr_len (ds_dyn_ltree_fc s) = 573; lng_ltd : arr_len (ds_dyn_ltree_dl s) = 573;
  lng_dtf : arr_len (ds_dyn_dtree_fc s) = 61;  lng_dtd : arr_len (ds_dyn_dtree_dl s) = 61;
  lng_btf : arr_len (ds_bl_tree_fc s) = 39;    lng_btd : arr_len (ds_bl_tree_dl s) = 39;
  lng_blc : arr_len (ds_bl_count s) = 16;      lng_heap : arr_len (ds_heap s) = 573;
  lng_dep : arr_len (ds_depth s) = 573;
  lng_win : arr_len (ds_window s) = 2 * ds_w_size s;    lng_prev : arr_len (ds_prev s) = ds_w_size s;
  lng_head : arr_len (ds_head s) = ds_hash_size s;      lng_pend : arr_len (ds_pending_buf s) = 4 * ds_lit_bufsize s
}.

Record DSTxG (B : mem -> dlay -> deflate_state -> Prop) (m : mem) (L : dlay) (s : deflate_state) : Prop := mkDSTG {
  stg_A : dsA m L s; stg_B : B m L s; stg_C : dsC m L s; stg_D : dsD m L s;
  stg_lt : dlt m L s; stg_dt : ddt m L s; stg_bt : dbt m L s; stg_blc : dblc m L s; stg_heap : dheap m L s;
  stg_dep : ddep m L s;
  stg_win : dwinG m L s; stg_prev : dprevG m L s; stg_head : dheadG m L s; stg_pend : dpendG m L s;
  stg_lens : dlensG s;
  stg_lay : dlay_okG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s);
  stg_geo : geoG s
}.
(** The state has a walk context's geometry. *)
Definition dszG (X : deflate_state) (WS HS LB : Z) : Prop :=
  ds_w_size X = WS /\ ds_hash_size X = HS /\ ds_lit_bufsize X = LB.

Definition DSTG := DSTxG dsB.
Definition DSTiG := DSTxG dsBi.
Definition DREPG (m : mem) (L : dlay) (s : deflate_state) : Prop := dzs m L (ds_strm s) /\ DSTG m L s.
Definition DREPqG (m : mem) (L : dlay) (s : deflate_state) (z : zstrm) : Prop := dzq m L z /\ DSTG m L s.

(** Z_drep's rep is the instance at the 32768 / 32768 / 16384 geometry. *)
Lemma DSTx_G : forall B m L s, DSTx B m L s -> ds_w_size s = 32768 -> ds_hash_size s = 32768 ->
  ds_lit_bufsize s = 16384 -> geoG s -> DSTxG B m L s.
Proof.
  intros B m L s [HA HB HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay] Ew Eh El G.
  destruct Hlens as [l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13].
  constructor; try assumption.
  - unfold dwinG. rewrite Ew. exact Hwin.
  - unfold dprevG. rewrite Ew. exact Hprev.
  - unfold dheadG. rewrite Eh. exact Hhead.
  - unfold dpendG. rewrite El. exact Hpend.
  - constructor; try assumption; [rewrite Ew | rewrite Ew | rewrite Eh | rewrite El]; assumption.
  - rewrite Ew, Eh, El. apply dlay_ok_G. exact Hlay.
Qed.

(* ------------------------------------------------------------------------- *)
(* Frames                                                                    *)
(* ------------------------------------------------------------------------- *)

Section FrameG.
Variables (m m' : mem) (L : dlay) (s : deflate_state).

Lemma dwinG_agree : dwinG m L s -> agree_on (dl_Aw L) (dl_Aw L + 2 * ds_w_size s) m m' -> 0 <= ds_w_size s ->
  dwinG m' L s.
Proof. intros H AG P. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dwinG_munch : forall W, dwinG m L s -> munch W m m' -> wmono psegs m m' -> 0 <= ds_w_size s ->
  disjoint_from W (dl_Aw L) (2 * ds_w_size s) -> dwinG m' L s.
Proof.
  intros W H MU WM P D. apply dwinG_agree; [exact H| | exact P]. pose proof (u8arr_bound psegs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dprevG_agree : dprevG m L s -> agree_on (dl_Ap L) (dl_Ap L + 2 * ds_w_size s) m m' -> 0 <= ds_w_size s ->
  dprevG m' L s.
Proof. intros H AG P. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dprevG_munch : forall W, dprevG m L s -> munch W m m' -> wmono psegs m m' -> 0 <= ds_w_size s ->
  disjoint_from W (dl_Ap L) (2 * ds_w_size s) -> dprevG m' L s.
Proof.
  intros W H MU WM P D. apply dprevG_agree; [exact H| | exact P]. pose proof (u16arr_bound m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dheadG_agree : dheadG m L s -> agree_on (dl_Ah L) (dl_Ah L + 2 * ds_hash_size s) m m' -> 0 <= ds_hash_size s ->
  dheadG m' L s.
Proof. intros H AG P. apply (u16arr_agree m); [exact H|]. rewrite av16_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dheadG_munch : forall W, dheadG m L s -> munch W m m' -> wmono psegs m m' -> 0 <= ds_hash_size s ->
  disjoint_from W (dl_Ah L) (2 * ds_hash_size s) -> dheadG m' L s.
Proof.
  intros W H MU WM P D. apply dheadG_agree; [exact H| | exact P]. pose proof (u16arr_bound m _ _ H) as B.
  rewrite av16_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Lemma dpendG_agree : dpendG m L s -> agree_on (dl_Ab L) (dl_Ab L + 4 * ds_lit_bufsize s) m m' ->
  0 <= ds_lit_bufsize s -> dpendG m' L s.
Proof. intros H AG P. apply (u8arr_agree m); [exact H|]. rewrite av8_length, Z2Nat.id by lia. exact AG. Qed.
Lemma dpendG_munch : forall W, dpendG m L s -> munch W m m' -> wmono psegs m m' -> 0 <= ds_lit_bufsize s ->
  disjoint_from W (dl_Ab L) (4 * ds_lit_bufsize s) -> dpendG m' L s.
Proof.
  intros W H MU WM P D. apply dpendG_agree; [exact H| | exact P]. pose proof (u8arr_bound psegs m _ _ H) as B.
  rewrite av8_length, Z2Nat.id in B by lia.
  apply (agree_on_of_munch W); [exact MU| exact WM| lia| lia| exact D].
Qed.

Definition ag_blocksG : Prop :=
  agree_on (dl_As L) (dl_As L + DS_SIZE) m m' /\ agree_on (dl_Aw L) (dl_Aw L + 2 * ds_w_size s) m m'
  /\ agree_on (dl_Ap L) (dl_Ap L + 2 * ds_w_size s) m m'
  /\ agree_on (dl_Ah L) (dl_Ah L + 2 * ds_hash_size s) m m' /\ agree_on (dl_Ab L) (dl_Ab L + 4 * ds_lit_bufsize s) m m'.

Lemma DSTxG_agree : forall B, (forall lo hi, B m L s -> dl_As L <= lo -> hi <= dl_As L + DS_SIZE ->
    (agree_on (dl_As L) (dl_As L + DS_SIZE) m m' -> B m' L s)) ->
  DSTxG B m L s -> ag_blocksG -> DSTxG B m' L s.
Proof.
  intros B HB [] (A0 & A1 & A2 & A3 & A4).
  pose proof (geoG_ranges _ stg_geo0) as (Rw & Rh & Rl).
  assert (G : forall lo hi, dl_As L <= lo -> hi <= dl_As L + 5968 -> agree_on lo hi m m')
    by (intros lo hi H1 H2; eapply agree_on_sub; [exact A0| lia| lia]).
  constructor.
  - apply (dsA_agree m m'); [assumption| apply G; lia].
  - apply (HB (dl_As L) (dl_As L + 5968)); [assumption| lia| lia| exact A0].
  - apply (dsC_agree m m'); [assumption| apply G; lia].
  - apply (dsD_agree m m'); [assumption| apply G; lia].
  - apply (dlt_agree m m'); [assumption| apply G; lia].
  - apply (ddt_agree m m'); [assumption| apply G; lia].
  - apply (dbt_agree m m'); [assumption| apply G; lia].
  - apply (dblc_agree m m'); [assumption| apply G; lia].
  - apply (dheap_agree m m'); [assumption| apply G; lia].
  - apply (ddep_agree m m'); [assumption| apply G; lia].
  - apply dwinG_agree; [assumption | assumption | lia].
  - apply dprevG_agree; [assumption | assumption | lia].
  - apply dheadG_agree; [assumption | assumption | lia].
  - apply dpendG_agree; [assumption | assumption | lia].
  - assumption.
  - assumption.
  - assumption.
Qed.
Lemma DSTG_agree : DSTG m L s -> ag_blocksG -> DSTG m' L s.
Proof.
  apply DSTxG_agree. intros lo hi H _ _ AG. apply (dsB_agree m m'); [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.
Lemma DSTiG_agree : DSTiG m L s -> ag_blocksG -> DSTiG m' L s.
Proof.
  apply DSTxG_agree. intros lo hi H _ _ AG. apply (dsBi_agree m m'); [exact H|]. eapply agree_on_sub; [exact AG| lia| lia].
Qed.

Lemma DREPG_agree : DREPG m L s -> ag_blocksG -> agree_on (dl_S L) (dl_S L + 112) m m' -> DREPG m' L s.
Proof. intros [Z D] AB AS. split; [eapply dzs_agree; eauto| apply DSTG_agree; assumption]. Qed.

Lemma DREPqG_agree : forall z, DREPqG m L s z -> ag_blocksG -> agree_on (dl_S L + 48) (dl_S L + 112) m m' ->
  DREPqG m' L s z.
Proof.
  intros z [Z D] AB AS. split; [eapply dzq_agree; [exact Z|]| apply DSTG_agree; assumption].
  eapply agree_on_sub; [exact AS| lia| lia].
Qed.
End FrameG.

Lemma ag_blocksG_munch : forall W m m' L s, dlay_okG L (ds_w_size s) (ds_hash_size s) (ds_lit_bufsize s) ->
  0 <= ds_w_size s -> 0 <= ds_hash_size s -> 0 <= ds_lit_bufsize s ->
  munch W m m' -> wmono psegs m m' ->
  disjoint_from W (dl_As L) DS_SIZE -> disjoint_from W (dl_Aw L) (2 * ds_w_size s)
  -> disjoint_from W (dl_Ap L) (2 * ds_w_size s) -> disjoint_from W (dl_Ah L) (2 * ds_hash_size s)
  -> disjoint_from W (dl_Ab L) (4 * ds_lit_bufsize s) -> ag_blocksG m m' L s.
Proof.
  intros W m m' L s HL P1 P2 P3 MU WM D0 D1 D2 D3 D4.
  destruct (lgo_s _ _ _ _ HL) as (s1 & _ & s2 & _). destruct (lgo_w _ _ _ _ HL) as (w1 & _ & w2 & _).
  destruct (lgo_p _ _ _ _ HL) as (p1 & _ & p2 & _).
  destruct (lgo_h _ _ _ _ HL) as (h1 & _ & h2 & _). destruct (lgo_b _ _ _ _ HL) as (b1 & _ & b2 & _). clear HL.
  unfold ag_blocksG in *.
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D0]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D1]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D2]|].
  split; [apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D3]
         | apply (agree_on_of_munch W); [exact MU|exact WM|lia|lia|exact D4]].
Qed.
