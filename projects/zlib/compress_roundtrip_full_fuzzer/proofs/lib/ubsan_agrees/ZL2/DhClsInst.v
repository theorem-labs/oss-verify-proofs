(** * ZL2.DhClsInst —        DH: DhCls's class step at the four classes.

    OWNER: mmap-port (          ; DH's 1.3.1 composition). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [cls_step] instantiated with J2's states and keeps, g-residue's D4d step theorems and D4c marker calls, and the
    DhInit* first calls:
    - SF0 (levels 1-9, default / filtered / fixed): [m1_init] / [m2_open] / [m2_inv], D4dSF0, D4cCall / D4cJ1, DhInitS;
    - H and R (Huffman-only, RLE):        's kit at M2FaceHR's arguments, D4dHR, D4cHR, DhInitX;
    - L0 (level 0): [m2_init0] / [m2_open0] / [m2_inv0], D4dL0, D4cL0, DhInit0. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.SwInv plain_halts.SwPend plain_halts.DfArm plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2Open ubsan_agrees.J2M2.M2Done ubsan_agrees.J2M2.M2KitHR ubsan_agrees.J2M2.M2KitHRK plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkR
  ubsan_agrees.J2M2.M2FaceHR ubsan_agrees.J2M2.M2L0Session ubsan_agrees.J2M2.M2L0Keep ubsan_agrees.J2M2.M2L0Mark.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require M2HRCallH.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.RtLoop ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4dHC ubsan_agrees.ZL2.D4dInitLoop ubsan_agrees.ZL2.D4dInit ubsan_agrees.ZL2.D4dKeep ubsan_agrees.ZL2.D4dCall2
  ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dExit ubsan_agrees.ZL2.D4dSF0 ubsan_agrees.ZL2.D4dHR ubsan_agrees.ZL2.D4dL0 ubsan_agrees.ZL2.D4dInitCls ubsan_agrees.ZL2.D4cMark ubsan_agrees.ZL2.D4cCall ubsan_agrees.ZL2.D4cJ1 ubsan_agrees.ZL2.D4cHR ubsan_agrees.ZL2.D4cL0 ubsan_agrees.ZL2.DhTrace ubsan_agrees.ZL2.DhCls ubsan_agrees.ZL2.DhInitS ubsan_agrees.ZL2.DhInitX
  ubsan_agrees.ZL2.DhInit0.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. SF0 *)

Section SF0.
Variable wbits : Z.
Hypothesis Hw : m1_wb_ok wbits.

Let AuxS (s : DSt) : Prop := RtParamsMl.ml_ok s /\ GS (d_cfg s).

Lemma sf0_keepc : forall t fed extra ao fl c t1, m2_inv wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  m2_flush fl -> deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros t fed extra ao fl c t1 Hi Hex Hao Hfl Hd.
  exact (m2_keep_ok wbits t fed (RtCall extra ao fl) c t1 Hi (conj Hex (conj Hao Hfl)) Hd).
Qed.

Lemma sf0_busy : forall t fed, m2_inv wbits t fed -> d_status t = BUSY_STATE -> m2_open wbits t fed.
Proof.
  intros t fed (_ & [Hi | [Ho | [Hc | [Hf | Hd]]]]) Bu.
  - exfalso. destruct Hi as (S & _). rewrite Bu in S. destruct (15 <? wbits); discriminate S.
  - exact Ho.
  - exfalso. destruct Hc as (hdr & its & evf & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hf as (_ & _ & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hd as (S & _). rewrite Bu in S. discriminate S.
Qed.

Lemma sf0_fed : forall t fed, m2_open wbits t fed -> zs_done (d_strm t) ++ zs_in (d_strm t) = fed.
Proof.
  intros t fed Ho. destruct (m2_open_w_of _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw2).
  destruct Hw2 as (_ & _ & _ & _ & _ & _ & _ & _ & Hfed & _). exact Hfed.
Qed.

Lemma sf0_initI : forall t fed, m1_init wbits t fed -> AuxS t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  InvI (J_SF0 wbits) t.
Proof.
  intros t fed Ho (Hm & Hg) TOk.
  split; [|exact (sf0_lksI wbits t fed Ho Hm Hg TOk)].
  split; [exists fed; split; [exact Hw | left; exact Ho]|]. split; [exact Hm | exact Hg].
Qed.

Lemma sf0_openI : forall fl t fed, m2_open wbits t fed -> AuxS t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Inv0C (J_SF0 wbits) fl t.
Proof.
  intros fl t fed Ho' (Hm & Hg) TOk _.
  destruct (m2_open_w_of _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  split; [split; [|exact (sf0_lks wbits fl t fed hdr its slid Ins toks Ho Hm Hg TOk)]|].
  - split; [exists fed; split; [exact Hw | right; left; exact Ho']|]. split; [exact Hm | exact Hg].
  - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D.
Qed.

Lemma sf0_initEnds : forall fl R, 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m1_init wbits t fed -> AuxS t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra -> (extra <> [] \/ fl = Z_FINISH) ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_SF0 wbits) fl) fl s' x.
Proof.
  intros fl R HR Hfl Hm8 t fed extra Ho (Hm & Hg) TOk _ Hex Hpc.
  exact (sf0_init_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho Hm Hg TOk Hex Hpc).
Qed.

Lemma sf0_openEnds : forall fl R, 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m2_open wbits t fed -> AuxS t -> zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) ->
  zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_SF0 wbits) fl) fl s' x.
Proof.
  intros fl R HR Hfl Hm8 t fed extra Ho' (Hm & Hg) TOk Hin Hex.
  destruct (m2_open_w_of _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  exact (sf0_step_ends wbits fl R Hw HR Hfl Hm8 t fed hdr its slid Ins toks extra Ho Hm Hg TOk Hin Hex).
Qed.

Lemma sf0_mFull : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) = 0 ->
  d_lastflush t1 = -1.
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hd Hz.
  destruct (m2_open_w_of _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  exact (marker_call_full wbits t fed hdr its slid Ins toks extra R fl c t1 Ho Hex HR Hmk Hd Hz).
Qed.

Lemma sf0_mBreak : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK fl) ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) <> 0 ->
  FPt wbits t1 (fed ++ extra).
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hnd Hd Hb.
  destruct (m2_open_w_of _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  exact (marker_call_j1e1 wbits t fed hdr its slid Ins toks extra R fl c t1 Ho Hex HR Hmk Hnd Hd Hb).
Qed.

Definition step_sf0 :=
  cls_step wbits (J_SF0 wbits) AuxS (m1_init wbits) (m2_open wbits) (m2_inv wbits)
    (fun fl R HR Hfl => jk_sf0 wbits fl R HR Hfl) (jv_sf0 wbits) (fun s Hj => proj2 Hj)
    sf0_keepc (fun t fed Hi => conj Hw (or_introl Hi)) (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    sf0_busy sf0_fed sf0_initI sf0_openI sf0_initEnds sf0_openEnds
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hd => marker_call_open wbits t fed extra R fl c t1 Ho Hex HR Hmk Hd)
    sf0_mFull sf0_mBreak
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark_s wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

Definition step14_sf0 :=
  cls_step14 wbits (J_SF0 wbits) AuxS (m1_init wbits) (m2_open wbits) (m2_inv wbits)
    (fun fl R HR Hfl => jk_sf0 wbits fl R HR Hfl) (jv_sf0 wbits) (fun s Hj => proj2 Hj)
    sf0_keepc (fun t fed Hi => conj Hw (or_introl Hi)) (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    sf0_busy sf0_fed sf0_initI sf0_openI sf0_initEnds sf0_openEnds
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hd => marker_call_open wbits t fed extra R fl c t1 Ho Hex HR Hmk Hd)
    sf0_mFull sf0_mBreak
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark_s wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

End SF0.

(** ** 2. H (Huffman-only) *)

Ltac kit_h := first [ exact dispatch_h | exact hst_facts | exact hst_brk | exact hst_mk | exact hst_ncr | exact hst_lf
  | exact hst_fp | exact hst_bw | exact M2HRWalkH.hst_win | exact hst_rki
  | exact (fun g wrap slid Ins toks s f Hg Hlv HS Hf =>
             M2HRCallH.huff_loop_p g (dg_w_bits g) (dg_hash_bits g) wrap slid Ins toks s f Hg HS Hf) ].
Ltac kit_r := first [ exact dispatch_r | exact rst_facts | exact rst_brk | exact rst_mk | exact rst_ncr | exact rst_lf
  | exact rst_fp | exact rst_bw | exact M2HRWalkR.rst_win | exact rst_rki
  | exact (fun g wrap slid Ins toks s f Hg Hlv HS Hf =>
             rle_loop_p g (dg_w_bits g) (dg_hash_bits g) wrap slid Ins toks s f Hg Hlv HS Hf) ].

Section HR.
Variable CSt : DeflGeom -> Z -> Z -> (Z -> Prop) -> list Tok -> DSt -> Prop.
Variable X : Z.
Variable wbits : Z.
Hypothesis Hw : m1_wb_ok wbits.
Hypothesis Hkp : M2_keep_x CSt X.

Lemma x_keepc : forall t fed extra ao fl c t1, m2_inv_x CSt X wbits t fed -> Forall (fun b => 0 <= b < 256) extra ->
  0 < ao -> m2_flush fl -> deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv_x CSt X wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof using CSt X wbits Hkp.
  intros t fed extra ao fl c t1 Hi Hex Hao Hfl Hd.
  exact (Hkp wbits t fed (RtCall extra ao fl) c t1 Hi (conj Hex (conj Hao Hfl)) Hd).
Qed.

Lemma x_busy : forall t fed, m2_inv_x CSt X wbits t fed -> d_status t = BUSY_STATE -> m2_open_x CSt X wbits t fed.
Proof.
  intros t fed (_ & [Hi | [Ho | [Hc | [Hf | Hd]]]]) Bu.
  - exfalso. destruct Hi as (S & _). rewrite Bu in S. destruct (15 <? wbits); discriminate S.
  - exact Ho.
  - exfalso. destruct Hc as (hdr & its & evf & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hf as (_ & _ & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hd as (S & _). rewrite Bu in S. discriminate S.
Qed.

Lemma x_fed : forall t fed, m2_open_x CSt X wbits t fed -> zs_done (d_strm t) ++ zs_in (d_strm t) = fed.
Proof.
  intros t fed Ho. destruct (w_of_opn CSt X _ _ _ Ho) as (hdr & its & slid & Ins & toks & Hw2).
  destruct Hw2 as (_ & _ & _ & _ & _ & _ & _ & _ & Hfed & _). exact Hfed.
Qed.

End HR.

Section H.
Variable wbits : Z.
Hypothesis Hw : m1_wb_ok wbits.
Let CS := HSt.
Let XX := Z_HUFFMAN_ONLY.

Lemma h_initI : forall t fed, m1_init_k Z_HUFFMAN_ONLY wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> InvI (J_X HSt Z_HUFFMAN_ONLY wbits) t.
Proof.
  intros t fed Ho Hg TOk.
  split; [|exact (x_lksI Z_HUFFMAN_ONLY wbits t fed Ho Hg TOk)].
  split; [exists fed; split; [exact Hw | left; exact Ho] | exact Hg].
Qed.

Lemma h_openI : forall fl t fed, m2_open_x HSt Z_HUFFMAN_ONLY wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Inv0C (J_X HSt Z_HUFFMAN_ONLY wbits) fl t.
Proof.
  intros fl t fed Ho' Hg TOk _.
  destruct (w_of_opn HSt Z_HUFFMAN_ONLY _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  split; [split; [|eapply (x_lks HSt Z_HUFFMAN_ONLY); first [kit_h | exact Ho | exact Hg | exact TOk]]|].
  - split; [exists fed; split; [exact Hw | right; left; exact Ho'] | exact Hg].
  - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D.
Qed.

Lemma h_openEnds : forall fl R, 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m2_open_x HSt Z_HUFFMAN_ONLY wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_X HSt Z_HUFFMAN_ONLY wbits) fl) fl s' x.
Proof.
  intros fl R HR Hfl Hm8 t fed extra Ho' Hg TOk Hin Hex.
  destruct (w_of_opn HSt Z_HUFFMAN_ONLY _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  exact (h_step_ends wbits fl R Hw HR Hfl Hm8 t fed hdr its slid Ins toks extra Ho Hg TOk Hin Hex).
Qed.

Lemma h_mOpen : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open_x HSt Z_HUFFMAN_ONLY wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 ->
  m2_open_x HSt Z_HUFFMAN_ONLY wbits t1 (fed ++ extra).
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hd.
  destruct (w_of_opn HSt Z_HUFFMAN_ONLY _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  eapply (marker_call_open_x HSt Z_HUFFMAN_ONLY dh_loop); first [kit_h | exact Ho | exact Hex | exact HR | exact Hmk | exact Hd].
Qed.

Lemma h_mFull : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open_x HSt Z_HUFFMAN_ONLY wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) = 0 ->
  d_lastflush t1 = -1.
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hd Hz.
  destruct (w_of_opn HSt Z_HUFFMAN_ONLY _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  eapply (marker_call_full_x HSt Z_HUFFMAN_ONLY dh_loop);
    first [kit_h | exact Ho | exact Hex | exact HR | exact Hmk | exact Hd | exact Hz].
Qed.

Lemma h_mBreak : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open_x HSt Z_HUFFMAN_ONLY wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK fl) ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) <> 0 ->
  FPt wbits t1 (fed ++ extra).
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hnd Hd Hb.
  destruct (w_of_opn HSt Z_HUFFMAN_ONLY _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  assert (XB : XBreak HSt Z_HUFFMAN_ONLY wbits t1 (fed ++ extra) fl).
  { eapply (marker_call_break_x HSt Z_HUFFMAN_ONLY dh_loop);
      first [kit_h | exact Ho | exact Hex | exact HR | exact Hmk | exact Hnd | exact Hd | exact Hb]. }
  exact (proj1 (proj2 XB)).
Qed.

Definition step_h :=
  cls_step wbits (J_X HSt Z_HUFFMAN_ONLY wbits) (fun s => GS (d_cfg s)) (m1_init_k Z_HUFFMAN_ONLY wbits)
    (m2_open_x HSt Z_HUFFMAN_ONLY wbits) (m2_inv_x HSt Z_HUFFMAN_ONLY wbits)
    (fun fl R HR Hfl => jk_x HSt Z_HUFFMAN_ONLY m2_keep_h wbits fl R HR Hfl) (jv_x HSt Z_HUFFMAN_ONLY hst_facts wbits)
    (fun s Hj => proj2 Hj)
    (x_keepc HSt Z_HUFFMAN_ONLY wbits m2_keep_h) (fun t fed Hi => conj Hw (or_introl Hi))
    (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    (x_busy HSt Z_HUFFMAN_ONLY wbits) (x_fed HSt Z_HUFFMAN_ONLY wbits) h_initI h_openI
    (fun fl R HR Hfl Hm8 t fed extra Ho Hg TOk _ Hex Hpc =>
       h_init_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho Hg TOk Hex Hpc)
    h_openEnds h_mOpen h_mFull h_mBreak
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark_h wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

Definition step14_h :=
  cls_step14 wbits (J_X HSt Z_HUFFMAN_ONLY wbits) (fun s => GS (d_cfg s)) (m1_init_k Z_HUFFMAN_ONLY wbits)
    (m2_open_x HSt Z_HUFFMAN_ONLY wbits) (m2_inv_x HSt Z_HUFFMAN_ONLY wbits)
    (fun fl R HR Hfl => jk_x HSt Z_HUFFMAN_ONLY m2_keep_h wbits fl R HR Hfl) (jv_x HSt Z_HUFFMAN_ONLY hst_facts wbits)
    (fun s Hj => proj2 Hj)
    (x_keepc HSt Z_HUFFMAN_ONLY wbits m2_keep_h) (fun t fed Hi => conj Hw (or_introl Hi))
    (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    (x_busy HSt Z_HUFFMAN_ONLY wbits) (x_fed HSt Z_HUFFMAN_ONLY wbits) h_initI h_openI
    (fun fl R HR Hfl Hm8 t fed extra Ho Hg TOk _ Hex Hpc =>
       h_init_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho Hg TOk Hex Hpc)
    h_openEnds h_mOpen h_mFull h_mBreak
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark_h wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

End H.

(** ** 3. R (RLE) *)

Section R.
Variable wbits : Z.
Hypothesis Hw : m1_wb_ok wbits.

Lemma r_initI : forall t fed, m1_init_k Z_RLE wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> InvI (J_X RSt Z_RLE wbits) t.
Proof.
  intros t fed Ho Hg TOk.
  split; [|exact (x_lksI Z_RLE wbits t fed Ho Hg TOk)].
  split; [exists fed; split; [exact Hw | left; exact Ho] | exact Hg].
Qed.

Lemma r_openI : forall fl t fed, m2_open_x RSt Z_RLE wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Inv0C (J_X RSt Z_RLE wbits) fl t.
Proof.
  intros fl t fed Ho' Hg TOk _.
  destruct (w_of_opn RSt Z_RLE _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  split; [split; [|eapply (x_lks RSt Z_RLE); first [kit_r | exact Ho | exact Hg | exact TOk]]|].
  - split; [exists fed; split; [exact Hw | right; left; exact Ho'] | exact Hg].
  - destruct Ho as (_ & St & _). rewrite St. intros D; discriminate D.
Qed.

Lemma r_openEnds : forall fl R, 1 <= R -> 0 <= fl <= 5 -> mbits fl < 8 * R ->
  forall t fed extra, m2_open_x RSt Z_RLE wbits t fed -> GS (d_cfg t) ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Forall (fun b => 0 <= b < 256) extra ->
  exists fuel x s' o, rt_dstep fuel t (zs_in (d_strm t) ++ extra) fl R 0 = ROk (x, s', o)
    /\ StepOut (InvC (J_X RSt Z_RLE wbits) fl) fl s' x.
Proof.
  intros fl R HR Hfl Hm8 t fed extra Ho' Hg TOk Hin Hex.
  destruct (w_of_opn RSt Z_RLE _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  exact (r_step_ends wbits fl R Hw HR Hfl Hm8 t fed hdr its slid Ins toks extra Ho Hg TOk Hin Hex).
Qed.

Lemma r_mOpen : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open_x RSt Z_RLE wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 ->
  m2_open_x RSt Z_RLE wbits t1 (fed ++ extra).
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hd.
  destruct (w_of_opn RSt Z_RLE _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  eapply (marker_call_open_x RSt Z_RLE dr_loop); first [kit_r | exact Ho | exact Hex | exact HR | exact Hmk | exact Hd].
Qed.

Lemma r_mFull : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open_x RSt Z_RLE wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) = 0 ->
  d_lastflush t1 = -1.
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hd Hz.
  destruct (w_of_opn RSt Z_RLE _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  eapply (marker_call_full_x RSt Z_RLE dr_loop);
    first [kit_r | exact Ho | exact Hex | exact HR | exact Hmk | exact Hd | exact Hz].
Qed.

Lemma r_mBreak : forall fl R t fed extra c t1, is_mark fl -> 0 < R -> m2_open_x RSt Z_RLE wbits t fed ->
  Forall (fun b => 0 <= b < 256) extra ->
  (zs_in (d_strm t) ++ extra <> [] \/ RANK (d_lastflush t) < RANK fl) ->
  deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) R) = DfRet c t1 -> zs_availout (d_strm t1) <> 0 ->
  FPt wbits t1 (fed ++ extra).
Proof.
  intros fl R t fed extra c t1 Hmk HR Ho' Hex Hnd Hd Hb.
  destruct (w_of_opn RSt Z_RLE _ _ _ Ho') as (hdr & its & slid & Ins & toks & Ho).
  assert (XB : XBreak RSt Z_RLE wbits t1 (fed ++ extra) fl).
  { eapply (marker_call_break_x RSt Z_RLE dr_loop);
      first [kit_r | exact Ho | exact Hex | exact HR | exact Hmk | exact Hnd | exact Hd | exact Hb]. }
  exact (proj1 (proj2 XB)).
Qed.

Definition step_r :=
  cls_step wbits (J_X RSt Z_RLE wbits) (fun s => GS (d_cfg s)) (m1_init_k Z_RLE wbits)
    (m2_open_x RSt Z_RLE wbits) (m2_inv_x RSt Z_RLE wbits)
    (fun fl R HR Hfl => jk_x RSt Z_RLE m2_keep_r wbits fl R HR Hfl) (jv_x RSt Z_RLE rst_facts wbits)
    (fun s Hj => proj2 Hj)
    (x_keepc RSt Z_RLE wbits m2_keep_r) (fun t fed Hi => conj Hw (or_introl Hi))
    (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    (x_busy RSt Z_RLE wbits) (x_fed RSt Z_RLE wbits) r_initI r_openI
    (fun fl R HR Hfl Hm8 t fed extra Ho Hg TOk _ Hex Hpc =>
       r_init_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho Hg TOk Hex Hpc)
    r_openEnds r_mOpen r_mFull r_mBreak
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark_r wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

Definition step14_r :=
  cls_step14 wbits (J_X RSt Z_RLE wbits) (fun s => GS (d_cfg s)) (m1_init_k Z_RLE wbits)
    (m2_open_x RSt Z_RLE wbits) (m2_inv_x RSt Z_RLE wbits)
    (fun fl R HR Hfl => jk_x RSt Z_RLE m2_keep_r wbits fl R HR Hfl) (jv_x RSt Z_RLE rst_facts wbits)
    (fun s Hj => proj2 Hj)
    (x_keepc RSt Z_RLE wbits m2_keep_r) (fun t fed Hi => conj Hw (or_introl Hi))
    (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    (x_busy RSt Z_RLE wbits) (x_fed RSt Z_RLE wbits) r_initI r_openI
    (fun fl R HR Hfl Hm8 t fed extra Ho Hg TOk _ Hex Hpc =>
       r_init_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho Hg TOk Hex Hpc)
    r_openEnds r_mOpen r_mFull r_mBreak
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark_r wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

End R.

(** ** 4. L0 (level 0) *)

Section L0.
Variable wbits : Z.
Hypothesis Hw : m1_wb_ok wbits.

Lemma l0_keepc : forall t fed extra ao fl c t1, m2_inv0 wbits t fed -> Forall (fun b => 0 <= b < 256) extra -> 0 < ao ->
  m2_flush fl -> deflate fl (next_call_rt t (zs_in (d_strm t) ++ extra) ao) = DfRet c t1 ->
  m2_inv0 wbits t1 (fed ++ extra) /\ (c = Z_STREAM_END -> m1_ended wbits t1 (fed ++ extra)).
Proof.
  intros t fed extra ao fl c t1 Hi Hex Hao Hfl Hd.
  exact (m2_keep0 m2_l0_marker wbits t fed (RtCall extra ao fl) c t1 Hi (conj Hex (conj Hao Hfl)) Hd).
Qed.

Lemma l0_busy : forall t fed, m2_inv0 wbits t fed -> d_status t = BUSY_STATE -> m2_open0 wbits t fed.
Proof.
  intros t fed (_ & [Hi | [Ho | [Hc | [Hf | Hd]]]]) Bu.
  - exfalso. destruct Hi as ((S & _) & _). rewrite Bu in S. destruct (15 <? wbits); discriminate S.
  - exact Ho.
  - exfalso. destruct Hc as (hdr & its & fin & b0 & o0 & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hf as (_ & _ & _ & S & _). rewrite Bu in S. discriminate S.
  - exfalso. destruct Hd as (S & _). rewrite Bu in S. discriminate S.
Qed.

Lemma l0_fed : forall t fed, m2_open0 wbits t fed -> zs_done (d_strm t) ++ zs_in (d_strm t) = fed.
Proof.
  intros t fed (hdr & its & slid & Ins & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hfed & _). exact Hfed.
Qed.

Lemma l0_initI : forall t fed, m2_init0 wbits t fed -> True ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> InvI (J_L0 wbits) t.
Proof.
  intros t fed Ho _ TOk. destruct (l0_lksI wbits t fed Ho TOk) as (Gs & Lk).
  split; [|exact Lk]. split; [exists fed; split; [exact Hw | left; exact Ho] | exact Gs].
Qed.

Lemma l0_openI : forall fl t fed, m2_open0 wbits t fed -> True ->
  zs_totalout (d_strm t) = zlen (zs_out (d_strm t)) -> zs_in (d_strm t) = [] -> Inv0C (J_L0 wbits) fl t.
Proof.
  intros fl t fed Ho _ TOk _. destruct (l0_lks wbits fl t fed Ho TOk) as (Gs & Lk).
  split; [split; [|exact Lk]|].
  - split; [exists fed; split; [exact Hw | right; left; exact Ho] | exact Gs].
  - destruct Ho as (_ & _ & _ & _ & _ & St & _). rewrite St. intros D; discriminate D.
Qed.

Definition step_l0 :=
  cls_step wbits (J_L0 wbits) (fun _ => True) (m2_init0 wbits) (m2_open0 wbits) (m2_inv0 wbits)
    (fun fl R HR Hfl => jk_l0 wbits fl R HR Hfl) (jv_l0 wbits) (fun _ _ => I)
    l0_keepc (fun t fed Hi => conj Hw (or_introl Hi)) (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    l0_busy l0_fed l0_initI l0_openI
    (fun fl R HR Hfl Hm8 t fed extra Ho _ TOk _ Hex Hpc => l0_init_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho TOk Hex Hpc)
    (fun fl R HR Hfl Hm8 t fed extra Ho _ TOk Hin Hex => l0_step_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho TOk Hin Hex)
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hd => marker_call_open0 wbits t fed extra R fl c t1 Hw Ho Hex HR Hmk Hd)
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hd Hz =>
       marker_call_full0 wbits t fed extra R fl c t1 Hw Ho Hex HR Hmk Hd Hz)
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hnd Hd Hb =>
       proj1 (proj2 (marker_call_break0 wbits t fed extra R fl c t1 Hw Ho Hex HR Hmk Hnd Hd Hb)))
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark0 wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

Definition step14_l0 :=
  cls_step14 wbits (J_L0 wbits) (fun _ => True) (m2_init0 wbits) (m2_open0 wbits) (m2_inv0 wbits)
    (fun fl R HR Hfl => jk_l0 wbits fl R HR Hfl) (jv_l0 wbits) (fun _ _ => I)
    l0_keepc (fun t fed Hi => conj Hw (or_introl Hi)) (fun t fed Ho => conj Hw (or_intror (or_introl Ho)))
    l0_busy l0_fed l0_initI l0_openI
    (fun fl R HR Hfl Hm8 t fed extra Ho _ TOk _ Hex Hpc => l0_init_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho TOk Hex Hpc)
    (fun fl R HR Hfl Hm8 t fed extra Ho _ TOk Hin Hex => l0_step_ends wbits fl R Hw HR Hfl Hm8 t fed extra Ho TOk Hin Hex)
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hd => marker_call_open0 wbits t fed extra R fl c t1 Hw Ho Hex HR Hmk Hd)
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hd Hz =>
       marker_call_full0 wbits t fed extra R fl c t1 Hw Ho Hex HR Hmk Hd Hz)
    (fun fl R t fed extra c t1 Hmk HR Ho Hex Hnd Hd Hb =>
       proj1 (proj2 (marker_call_break0 wbits t fed extra R fl c t1 Hw Ho Hex HR Hmk Hnd Hd Hb)))
    (fun t fed extra ao f c t1 Hi Hex Hao Hmk Hne Hd => init_mark0 wbits t fed extra ao f c t1 Hw Hi Hex Hao Hmk Hne Hd).

End L0.
