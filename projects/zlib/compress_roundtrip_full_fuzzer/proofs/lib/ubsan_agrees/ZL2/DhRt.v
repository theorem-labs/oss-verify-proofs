(** * ZL2.DhRt —        DH (RtGlueIface's deflate half) at zlib 1.3.1's model: RT's zops record, [dh_reach], and DH
      from the class steps, modulo the start of each class at every setting.

    OWNER: mmap-port (          ;           /         DH's 1.3.1 composition after D3). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    - [rt_dinit] / [rt_dend] / [rt_dtin] / [rt_dtout]: deflateInit2 (PngModel's [defl_new]; its refusals are
      Z_STREAM_ERROR), deflateEnd (zlib 1.3.1 deflate.c:1226-1240: Z_DATA_ERROR from BUSY_STATE, else Z_OK; on S5
      deflateStateCheck always passes, amendment (c)), and the 64-bit counters.  [zoRT]: these, RT's deflate call
      [rt_dcall] (D4dLoop), compress2 / compressBound (D5Compress2), any inflate half.
    - [dh_reach_rt]: by the settings' class (D4d's four: level 0; Huffman-only; RLE; the rest), DhCls's [Reach] at
      the class's deflateInit2 and open states, at the settings' windowBits.
    - [dh_rt_of]: DH at [zoRT], from [DhStart] (deflateInit2 at every harness setting lands in [dh_reach_rt]; the
      class starts at every window and memory level, D3's widening).  DH_STEP is DhClsInst's class steps through
      D4dExit.dstep_rt; DH_CNT is [Reach]'s counters; DH_END reads the status only; DH5 is D5Close. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv plain_halts.RtSession.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.RtParamsMl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session plain_halts.J2M1.M1ClsHR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M2.M2Inv ubsan_agrees.J2M2.M2KitHR plain_halts.J2M2.M2HRWalkH ubsan_agrees.J2M2.M2HRWalkR ubsan_agrees.J2M2.M2L0Session.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.J1Frame plain_halts.ZL2.J1FrameE1 plain_halts.ZL2.J1FrameE2 plain_halts.ZL2.RtLoop plain_halts.ZL2.RtGlueIface ubsan_agrees.ZL2.D4dLoop ubsan_agrees.ZL2.D4dCall2
  ubsan_agrees.ZL2.D4dDrain2 ubsan_agrees.ZL2.D4dExit ubsan_agrees.ZL2.D4cMark ubsan_agrees.ZL2.D4cCall plain_halts.ZL2.D4bEnd ubsan_agrees.ZL2.D5Compress2 ubsan_agrees.ZL2.D5Close ubsan_agrees.ZL2.DhCls ubsan_agrees.ZL2.DhClsInst.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. RT's zops *)

Definition rt_dinit (level wbits mem strategy : Z) : Z * DSt :=
  match defl_new level Z_DEFLATED wbits mem strategy with
  | Some t => (RZ_OK, t)
  | None => (-2, deflate_reset (idat_geom 0) 1)
  end.

Definition rt_dend (s : DSt) : Z := if d_status s =? BUSY_STATE then RZ_DATA_ERROR else RZ_OK.
Definition rt_dtin (s : DSt) : Z := zs_totalin (d_strm s) mod 2 ^ 64.
Definition rt_dtout (s : DSt) : Z := zs_totalout (d_strm s) mod 2 ^ 64.

Section Zo.
Variable IS : Type.
Variable ii : Z -> Z * IS.
Variable ic : IS -> list Z -> Z -> Z -> Z * IS * Z * list Z.
Variable ie iti ito : IS -> Z.
Variable cu : list Z -> Z -> Z * list Z * Z.

Definition zoRT : zops := mkZops DSt IS rt_dinit rt_dcall rt_dend rt_dtin rt_dtout ii ic ie iti ito rt_cbound
                            rt_compress2 cu.

(** ** 2. dh_reach, by class *)

Definition dh_reach_rt (st : rt_settings) (s : DSt) (fed out : list Z) : Prop :=
  let w := s_wbits st in
  if zdefl_level (s_level st) =? 0 then Reach (fun _ => True) (m2_init0 w) (m2_open0 w) s fed out
  else if s_strategy st =? Z_HUFFMAN_ONLY then
    Reach (fun s => GS (d_cfg s)) (m1_init_k Z_HUFFMAN_ONLY w) (m2_open_x HSt Z_HUFFMAN_ONLY w) s fed out
  else if s_strategy st =? Z_RLE then
    Reach (fun s => GS (d_cfg s)) (m1_init_k Z_RLE w) (m2_open_x RSt Z_RLE w) s fed out
  else Reach (fun s => RtParamsMl.ml_ok s /\ GS (d_cfg s)) (m1_init w) (m2_open w) s fed out.

Definition DhStart : Prop :=
  forall st, harness_set st -> exists s0, rt_dinit (s_level st) (s_wbits st) (s_mem st) (s_strategy st) = (RZ_OK, s0)
    /\ dh_reach_rt st s0 [] [].

(** ** 3. The settings' windowBits *)

Lemma wb_ok_of_set : forall st, harness_set st -> m1_wb_ok (s_wbits st).
Proof.
  intros st (_ & _ & Hf & Hw & Ewb & _). rewrite Ewb. revert Hw. unfold m1_wb_ok, j1f_of.
  destruct (s_format st =? 1); [|destruct (s_format st =? 2)]; cbn [j1_window_ok j1_wbits]; intros Hw; lia.
Qed.

Lemma j1f_wbits_of_set : forall st, harness_set st -> j1f_of_wbits (s_wbits st) = j1f_of (s_format st).
Proof.
  intros st (_ & _ & Hf & Hw & Ewb & _). rewrite Ewb. revert Hw. unfold j1f_of_wbits, j1f_of.
  destruct (s_format st =? 1); [|destruct (s_format st =? 2)]; cbn [j1_window_ok j1_wbits]; intros Hw.
  - replace (- s_window st <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - replace (16 + s_window st <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (15 <? 16 + s_window st) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
  - replace (s_window st <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
    replace (15 <? s_window st) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

(** ** 4. The step's arithmetic *)

Lemma dstep_facts : forall p room fl, harness_dstep p room fl ->
  Forall (fun b => 0 <= b < 256) p /\ 1 <= droom fl room /\ 0 <= fl <= 5 /\ mbits fl < 8 * droom fl room
  /\ (fl <> Z_FINISH -> p <> []).
Proof.
  intros p room fl (Hp & Hr & Hcase).
  assert (Hfl : 0 <= fl <= 5 /\ (fl <> Z_FINISH -> p <> [])).
  { destruct Hcase as [(Hin & Hl) | (Ef & Hl)].
    - cbn [In] in Hin. unfold RZ_NO_FLUSH, RZ_PARTIAL_FLUSH, RZ_SYNC_FLUSH, RZ_FULL_FLUSH, RZ_BLOCK in Hin.
      split; [destruct Hin as [H|[H|[H|[H|[H|[]]]]]]; lia|].
      intros _ E. rewrite E in Hl. unfold rlen in Hl. cbn [length Z.of_nat] in Hl. lia.
    - split; [rewrite Ef; unfold RZ_FINISH; lia | intros N; exfalso; apply N; rewrite Ef; reflexivity]. }
  destruct Hfl as (Hfl & Hpc).
  assert (Hd : 1 <= droom fl room /\ ((fl = 1 \/ fl = 2 \/ fl = 3) -> 7 <= droom fl room)).
  { unfold droom, RZ_PARTIAL_FLUSH, RZ_SYNC_FLUSH, RZ_FULL_FLUSH.
    destruct (Z.eqb_spec fl 1), (Z.eqb_spec fl 2), (Z.eqb_spec fl 3), (Z.ltb_spec room 7); simpl; lia. }
  split; [exact Hp|]. split; [lia|]. split; [exact Hfl|]. split; [|exact Hpc].
  unfold mbits, Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH.
  destruct (Z.eqb_spec fl 1), (Z.eqb_spec fl 2), (Z.eqb_spec fl 3); simpl; lia.
Qed.

(** ** 5. DH *)

Lemma end_facts : forall wbits f w s' fed out, j1_window_ok f w -> wbits = j1_wbits f w ->
  m1_ended wbits s' fed -> zs_out (d_strm s') = out ->
  J1Frame f w out fed /\ rt_dend s' = RZ_OK.
Proof.
  intros wbits f w s' fed out Hw -> (Hfin & Hbo) Hout.
  pose proof (m1_fin_j1 f w s' fed Hw Hfin) as J. rewrite Hbo, app_nil_r, Hout in J.
  split; [exact J|].
  destruct Hfin as (_ & _ & _ & St & _). unfold rt_dend. rewrite St. reflexivity.
Qed.

Theorem dh_step_rt : DH_STEP zoRT dh_reach_rt.
Proof.
  intros st s fed out p room fl Hst Hr Hds.
  destruct (dstep_facts p room fl Hds) as (Hp & HR & Hfl & Hm8 & Hpc).
  pose proof (wb_ok_of_set st Hst) as Hw.
  pose proof (j1f_wbits_of_set st Hst) as Ef.
  pose proof Hst as (_ & _ & _ & Hwin & Ewb & _).
  set (R := droom fl room) in *.
  assert (Hcls : forall Aux Init Open,
    (exists fuel x s' o, rt_dstep fuel s p fl R 0 = ROk (x, s', o)
       /\ ClsOut (s_wbits st) Aux Init Open s' (fed ++ p) (out ++ o) x
       /\ (x = DXBreak -> is_mark fl -> FPt (s_wbits st) s' (fed ++ p))) ->
    (forall s' fed' out', Reach Aux Init Open s' fed' out' -> dh_reach_rt st s' fed' out') ->
    exists fuel x s' o, dstep_only zoRT fuel s p fl R 0 = ROk (x, s', o)
      /\ (x = DXBreak -> dh_reach_rt st s' (fed ++ p) (out ++ o)
                         /\ (is_marker fl -> J1FlushPoint2 (j1f_of (s_format st)) (out ++ o) (length (out ++ o)) (fed ++ p)))
      /\ (x = DXEnd -> J1Frame (j1f_of (s_format st)) (s_window st) (out ++ o) (fed ++ p)
                       /\ d_end zoRT s' = RZ_OK /\ d_tin zoRT s' = rlen (fed ++ p) mod 2 ^ 64
                       /\ d_tout zoRT s' = rlen (out ++ o) mod 2 ^ 64)).
  { intros Aux Init Open (fuel & x & s' & o & E & (Cb & Ce) & Fm) Hback.
    exists fuel, x, s', o. split; [unfold zoRT; rewrite dstep_rt; exact E|].
    split.
    - intros Ex. pose proof (Cb Ex) as Rs. split; [exact (Hback _ _ _ Rs)|].
      intros Hmk. assert (Hmk' : is_mark fl) by exact Hmk.
      pose proof (Fm Ex Hmk') as F. unfold FPt in F.
      destruct Rs as (_ & _ & _ & Eo & _). rewrite Eo, Ef in F. exact F.
    - intros Ex. destruct (Ce Ex) as (Hen & Eo & Ti & To).
      destruct (end_facts (s_wbits st) (j1f_of (s_format st)) (s_window st) s' (fed ++ p) (out ++ o) Hwin Ewb Hen Eo)
        as (J & De).
      split; [exact J|]. split; [exact De|].
      split.
      + change (zs_totalin (d_strm s') mod 2 ^ 64 = rlen (fed ++ p) mod 2 ^ 64). rewrite Ti. reflexivity.
      + change (zs_totalout (d_strm s') mod 2 ^ 64 = rlen (out ++ o) mod 2 ^ 64). rewrite To. reflexivity. }
  unfold dh_reach_rt in Hr. cbv zeta in Hr.
  destruct (zdefl_level (s_level st) =? 0) eqn:E0.
  - eapply Hcls; [exact (step_l0 (s_wbits st) Hw p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
    intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0. exact Rs.
  - destruct (s_strategy st =? Z_HUFFMAN_ONLY) eqn:E1.
    + eapply Hcls; [exact (step_h (s_wbits st) Hw p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
      intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0, E1. exact Rs.
    + destruct (s_strategy st =? Z_RLE) eqn:E2.
      * eapply Hcls; [exact (step_r (s_wbits st) Hw p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
        intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0, E1, E2. exact Rs.
      * eapply Hcls; [exact (step_sf0 (s_wbits st) Hw p R fl s fed out Hr Hp HR Hfl Hm8 Hpc)|].
        intros s' fed' out' Rs. unfold dh_reach_rt. cbv zeta. rewrite E0, E1, E2. exact Rs.
Qed.

Theorem dh_cnt_rt : DH_CNT zoRT dh_reach_rt.
Proof.
  intros st s fed out Hr. cbn [d_tin d_tout zoRT]. unfold rt_dtin, rt_dtout.
  assert (C : forall Aux Init Open, Reach Aux Init Open s fed out ->
            zs_totalin (d_strm s) mod 2 ^ 64 = rlen fed mod 2 ^ 64
            /\ zs_totalout (d_strm s) mod 2 ^ 64 = rlen out mod 2 ^ 64)
    by (intros Aux Init Open (_ & _ & _ & _ & To & Ti); rewrite To, Ti; split; reflexivity).
  unfold dh_reach_rt in Hr. cbv zeta in Hr.
  destruct (zdefl_level (s_level st) =? 0); [exact (C _ _ _ Hr)|].
  destruct (s_strategy st =? Z_HUFFMAN_ONLY); [exact (C _ _ _ Hr)|].
  destruct (s_strategy st =? Z_RLE); exact (C _ _ _ Hr).
Qed.

Theorem dh_end_rt : DH_END zoRT.
Proof.
  intros st s0 s _ _ _. cbn [d_end zoRT]. unfold rt_dend.
  destruct (d_status s =? BUSY_STATE); [right | left]; reflexivity.
Qed.

Theorem dh_init_rt : DhStart -> DH_INIT zoRT dh_reach_rt.
Proof. intros HS st Hst. exact (HS st Hst). Qed.

Theorem dh_rt_of : DhStart -> DH zoRT.
Proof.
  intros HS. split; [exists dh_reach_rt; split; [exact (dh_init_rt HS)|]; split; [exact dh_step_rt | exact dh_cnt_rt]|].
  split; [exact dh_end_rt|].
  exact (dh5_holds zoRT (fun _ _ _ => eq_refl) (fun _ => eq_refl)).
Qed.

End Zo.
