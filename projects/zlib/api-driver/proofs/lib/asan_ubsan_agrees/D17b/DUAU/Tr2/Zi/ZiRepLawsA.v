(*                      (           ,                       ; api r2         , ASAN+UBSAN pin                     , lps         ):
                                ,                 11-15 ASan+UBSan text                               (            unreplayed edition, md5                                 ) by
                       module paths only (           's              rules, kits keeping their sub-folder: Both/DUA/Zi/X ->
   DUAU/Tr2/Zi/X, Both/DUA/Sp/X -> DUAU/Tr2/Sp/X, Both/DUA/X -> DUAU/Tr2/X; AddrA -> AddrAU, DAImg -> DAUImg).
   RETARGET r1: no literal in the text (no image value to move); the four z_stream field offsets are named through the HSITE
   kit's D17b/DUAU/Tr2/AddrAUo (AddrAUo.o_z_stream__{next_in, avail_in, next_out, avail_out}, as its ZiRepA does; AddrAU has
   no offsets),                                           ; its imports are the r2 AU vocabulary (     ) and the HSITE
   kit's ports Tr2/ZRepA, Tr2/Zi/ZiRepA, Tr2/Sp/LibRepA (           ). Statement shapes unchanged. *)
(* pc-inflate (the ASan librep instance, ZiRepA's laws r0,           ,          ): LibRepA's named laws for the
   concrete srep_infA (DUA/Zi/ZiRepA): the frame (SREP_INF_FRAME_A), the block map (SREP_INF_MAP_A), the cursor cells
   (SREP_INF_CUR_A, SREP_INF_CUR_FRAME_A) and the header map (SREP_INF_HA_A). The kit at the top transports each memory
   predicate the representation uses along a pointwise agreement over the addresses it reads. *)
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem Nodes.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require AddrAUo.   (* the struct offsets, as the HSITE kit's ZiRepA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.   (* ab3_addr / ab3_size: qualified *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.

(* ===================================================================== *)
(** ** The kit: pointwise agreement transports the predicates            *)
(* ===================================================================== *)
Definition agree_on (m m' : mem) (lo hi : Z) : Prop := forall x, lo <= x < hi -> m' (Mem.wa x) = m (Mem.wa x).

Lemma agree_on_sub : forall m m' lo hi lo' hi', agree_on m m' lo hi -> lo <= lo' -> hi' <= hi -> agree_on m m' lo' hi'.
Proof. intros m m' lo hi lo' hi' A H1 H2 x Hx. apply A. lia. Qed.

Lemma cell_keepK : forall segs (m m' : mem) a w v, 0 <= a -> a + Z.of_nat w <= 2^64 ->
  agree_on m m' a (a + Z.of_nat w) -> MemRel.cell segs m a w v -> MemRel.cell segs m' a w v.
Proof.
  intros segs m m' a w v H0 H1 AG Hc. unfold MemRel.cell in *.
  destruct w as [|w']; [exact Hc|].
  erewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.rdn_ext; [exact Hc| |].   (* not Lib.PropExec *)
  - rewrite u_zw_small by lia. lia.
  - intros x Hx. rewrite u_zw_small in Hx by lia.
    pose proof (AG (bv_unsigned x) Hx) as E. rewrite Nodes.wa_unsigned_id in E. exact E.
Qed.

Lemma cells_keepK : forall segs (m m' : mem) P st w n f, 0 <= P -> P + st * n <= 2^64 -> Z.of_nat w <= st ->
  agree_on m m' P (P + st * n) -> MemRel.cells segs m P st w n f -> MemRel.cells segs m' P st w n f.
Proof.
  intros segs m m' P st w n f HP HPn Hw AG Hc i Hi.
  assert (st * i + st <= st * n) by nia. assert (0 <= st * i) by nia.
  apply (cell_keepK segs m m'); [nia| nia| | exact (Hc i Hi)].
  apply (agree_on_sub m m' P (P + st * n)); [exact AG| nia| nia].
Qed.

Lemma fields_keepK : forall segs (m m' : mem) S L vs size, MemRel.fields segs m S L vs ->
  MemRel.layout_within L size = true -> 0 <= S -> S + size <= 2^64 -> agree_on m m' S (S + size) ->
  MemRel.fields segs m' S L vs.
Proof.
  intros segs m m' S L. induction L as [|[o w] L' IH]; intros vs size Hf HL HS HSz AG.
  - destruct vs; [exact I | destruct Hf].
  - destruct vs as [|v vs']; [destruct Hf|]. destruct Hf as [Hc Hf'].
    cbn [MemRel.layout_within] in HL. apply andb_prop in HL as [HL HL']. apply andb_prop in HL as [H0 H1].
    apply Z.leb_le in H0. apply Z.leb_le in H1.
    split; [| exact (IH vs' size Hf' HL' HS HSz AG)].
    apply (cell_keepK segs m m'); [lia| lia| | exact Hc].
    apply (agree_on_sub m m' S (S + size)); [exact AG| lia| lia].
Qed.

Lemma bytes_keepK : forall segs (m m' : mem) a bs, bytes_at segs m a bs ->
  agree_on m m' a (a + Z.of_nat (length bs)) -> bytes_at segs m' a bs.
Proof.
  intros segs m m' a bs (H0 & H1 & H) AG. split; [exact H0| split; [exact H1|]]. intros i Hi.
  rewrite <- (H i Hi). unfold mrd. rewrite (AG (a + Z.of_nat i)) by lia. reflexivity.
Qed.

Lemma rw_cells_keepK : forall segs (m m' : mem) A cs, rw_cells segs m A cs ->
  agree_on m m' A (A + Z.of_nat (cells_size cs)) -> rw_cells segs m' A cs.
Proof.
  intros segs m m' A cs [[WF BY] (W0 & W1 & W)] AG. split; [split; [exact WF|]|].
  - eapply bytes_keepK; [exact BY|]. rewrite (cells_bytes_length cs WF). exact AG.
  - split; [exact W0| split; [exact W1|]]. intros i Hi. unfold wview. rewrite (AG (A + i)) by lia. apply (W i Hi).
Qed.

Lemma wr_at_keepK : forall segs (m m' : mem) A n, Mem.wr_at segs m A n -> agree_on m m' A (A + n) -> Mem.wr_at segs m' A n.
Proof.
  intros segs m m' A n (H0 & H1 & H) AG. split; [exact H0|]. split; [exact H1|].
  intros i Hi. specialize (H i Hi). unfold wview in *. rewrite (AG (A + i)) by lia. exact H.
Qed.

(** the shadow bytes of an 8-aligned range are the shadow of its granules' first addresses *)
Lemma shadow_byte_of : forall P len i, 0 <= P -> P mod 8 = 0 -> 0 < len ->
  0 <= i < Z.of_nat (nshz P len) -> P <= P + 8 * i < P + len /\ shadow_of P + i = shadow_of (P + 8 * i).
Proof.
  intros P len i HP H8 Hl Hi. unfold nshz in Hi. rewrite Z2Nat.id in Hi.
  - rewrite !Z.shiftr_div_pow2 in Hi by lia. change (2 ^ 3) with 8 in Hi. split.
    + clear - Hi H8 HP Hl. Z.div_mod_to_equations. nia.
    + unfold shadow_of. rewrite shr3_add by lia. ring.
  - pose proof (shr3_mono P (P + len - 1) HP ltac:(lia)). lia.
Qed.

Lemma shz0_keepK : forall (m m' : mem) P len, 0 <= P -> P mod 8 = 0 -> 0 < len -> shz0 psegs m P len ->
  (forall a, P <= a < P + len -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))) -> shz0 psegs m' P len.
Proof.
  intros m m' P len HP H8 Hl H AG. unfold shz0, u8ro in *. eapply bytes_keepK; [exact H|].
  intros x Hx. rewrite repeat_length in Hx.
  destruct (shadow_byte_of P len (x - shadow_of P) HP H8 Hl ltac:(lia)) as [R E].
  replace x with (shadow_of (P + 8 * (x - shadow_of P))) by lia. apply AG. exact R.
Qed.

Lemma shz_keepK : forall (m m' : mem) P len, 0 <= P -> P mod 8 = 0 -> 0 < len -> shz psegs m P len ->
  (forall a, P <= a < P + len -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))) -> shz psegs m' P len.
Proof.
  intros m m' P len HP H8 Hl (r & Hr & H) AG. exists r. split; [exact Hr|]. unfold u8ro in *.
  eapply bytes_keepK; [exact H|].
  assert (LEN : length (shz_bytes P len r) = nshz P len).
  { unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
    pose proof (nshz_pos P len HP Hl). lia. }
  intros x Hx. rewrite LEN in Hx.
  destruct (shadow_byte_of P len (x - shadow_of P) HP H8 Hl ltac:(lia)) as [R E].
  replace x with (shadow_of (P + 8 * (x - shadow_of P))) by lia. apply AG. exact R.
Qed.

Lemma shadow_of_range : forall a, 0 <= a < 2^64 -> 0 <= shadow_of a < 2^64.
Proof.
  intros a Ha. unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  assert (0 <= a / 8) by (apply Z.div_pos; lia). assert (a / 8 < 2^61) by (apply Z.div_lt_upper_bound; lia). lia.
Qed.

(** SEQ keeps the block ids and the header id *)
Lemma SEQ_ids : forall s s', InflateIeq.SEQ s s' ->
  is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_head s' = is_head s.
Proof.
  intros s s' (CQ & _). unfold InflateIeq.icoreq in CQ. injection CQ. intros. repeat split; assumption.
Qed.

(** zlib 1.4: the same of the representation's twin relation (ZiSeqR.SEQr = SEQ and the same requested pair) *)
Lemma SEQr_ids : forall s s', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.SEQr s s' ->
  is_self_blk s' = is_self_blk s /\ is_window_blk s' = is_window_blk s /\ is_head s' = is_head s.
Proof. intros s s' SQ. exact (SEQ_ids s s' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi.ZiSeqR.seqr_seq s s' SQ)). Qed.

(* ===================================================================== *)
(** ** The laws                                                           *)
(* ===================================================================== *)
(** where the representation reads, in terms of the stream's footprint *)
Lemma isk_blocksA_fp : forall L s st S W, isk_blocksA 32 L s S W ->
  is_self_blk s = is_self_blk st -> is_window_blk s = is_window_blk st ->
  (forall a, S <= a < S + IS_SIZE_A -> fp_blksA L (inf_blksA st) a)
  /\ (W <> 0 -> forall a, W <= a < W + arr_len (is_window s) -> fp_blksA L (inf_blksA st) a).
Proof.
  intros L s st S W [(blk & HL & ES & RS) OW] E1 E2. split.
  - intros a Ha. exists (is_self_blk st), blk. split; [left; reflexivity|]. rewrite <- E1. split; [exact HL|].
    unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.
  - intros NW a Ha. unfold ZRepA.ogrant_atA in OW. destruct (is_window_blk s) as [b|] eqn:EW; [| exfalso; exact (NW OW)].
    destruct OW as (blk' & HL' & EW' & RW). exists b, blk'. split.
    + unfold inf_blksA. right. rewrite <- E2. cbn. left. reflexivity.
    + split; [exact HL'|]. unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.
Qed.

(** the cells of the z_stream lie inside its 112 bytes *)
Ltac rwkA AZ := eapply rw_cells_keepK; [eassumption|]; eapply agree_on_sub; [exact AZ| |];
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia.

(** the representation at its witnesses, under agreement on its z_stream, its two blocks and their shadow *)
Lemma srep_infA_at_keep : forall m m' L HA pv z s S W h,
  srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) 32 m L HA pv z s S W h ->
  agree_on m m' pv (pv + 112) -> agree_on m m' S (S + IS_SIZE_A) ->
  (W <> 0 -> agree_on m m' W (W + arr_len (is_window s))) ->
  (forall a, pv <= a < pv + 112 -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))) ->
  (forall a, S <= a < S + IS_SIZE_A -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))) ->
  (W <> 0 -> forall a, W <= a < W + arr_len (is_window s) -> m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))) ->
  srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) 32 m' L HA pv z s S W h.
Proof.
  intros m m' L HA pv z s S W h (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH) AZ AS AW XZ XS XW.
  pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
  destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                  & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
  unfold IS_SIZE_A, ISLayout.isl_SIZE in *.
  split.
  { split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|].
    split; [rwkA AZ|]. split; [rwkA AZ|]. split; [rwkA AZ|].
    split; [exists ma; split; [exact MOK| rwkA AZ]|].
    split; [exists ni, ai, no, ao, rs; split; [rwkA AZ| split; [rwkA AZ| split; [rwkA AZ| split; [rwkA AZ| rwkA AZ]]]]|].
    exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))). }
  split; [exact GZ|].
  split; [unfold ISLayout.isl_scalars in *; eapply fields_keepK;
          [exact SC| exact ISLayout.isl_layout_within| lia| unfold ISLayout.isl_SIZE; lia| exact AS]|].
  split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact LE]|].
  split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact WK]|].
  split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact CO]|].
  split.
  { intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
    eapply cells_keepK; [lia| lia| cbn; lia| | exact (WI NW)]. replace (W + 1 * arr_len (is_window s)) with
      (W + arr_len (is_window s)) by lia. exact (AW NW). }
  split; [exact RG|]. split; [exact BL|].
  split.
  { destruct WR as (WS & WW & WP). split; [eapply wr_at_keepK; [exact WS| exact AS]|].
    split; [intros NW; eapply wr_at_keepK; [exact (WW NW)| exact (AW NW)]| eapply wr_at_keepK; [exact WP| exact AZ]]. }
  split; [exact AP|]. split; [exact IV|].
  destruct SH as (SZ & SS & SW). split; [eapply shz0_keepK; [lia| exact P8| lia| exact SZ| exact XZ]|].
  split; [eapply shz0_keepK; [lia| clear - S16; Z.div_mod_to_equations; lia| unfold IS_SIZE_A, ISLayout.isl_SIZE; lia
                             | exact SS| exact XS]|].
  intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
  eapply shz_keepK; [lia| clear - W16; Z.div_mod_to_equations; lia| rewrite WL; apply Z.pow_pos_nonneg; lia
                    | exact (SW NW)| exact (XW NW)].
Qed.

Theorem srep_infA_frame : SREP_INF_FRAME_A srep_infA.
Proof.
  intros m m' L HA pv z st (s & SQ & S & W & h & AT) AG.
  destruct (SEQr_ids _ _ SQ) as (E1 & E2 & E3).
  pose proof AT as (ZS & _ & _ & _ & _ & _ & _ & _ & BL & _ & _ & IV & _).
  destruct (isk_blocksA_fp L s st S W BL E1 E2) as [FS FW].
  pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
  assert (KP : forall a, 0 <= a < 2^64 -> (fp_strmA pv a \/ fp_blksA L (inf_blksA st) a) -> m' (Mem.wa a) = m (Mem.wa a)).
  { intros a Ha R. apply (proj1 (AG a Ha ltac:(left; exact R))). }
  assert (KX : forall a', 0 <= a' < 2^64 -> (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') ->
                 m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
  { intros a' Ha R. apply (proj1 (AG (shadow_of a') (shadow_of_range a' Ha) ltac:(right; exists a'; split; [exact R| reflexivity]))). }
  unfold IS_SIZE_A, ISLayout.isl_SIZE in *.
  exists s. split; [exact SQ|]. exists S, W, h.
  apply (srep_infA_at_keep m m' L HA pv z s S W h AT).
  - intros x Hx. apply KP; [lia| left; unfold fp_strmA; lia].
  - intros x Hx. apply KP; [unfold IS_SIZE_A, ISLayout.isl_SIZE in Hx; lia| right; apply FS; exact Hx].
  - intros NW x Hx. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). apply KP; [lia| right; apply (FW NW); exact Hx].
  - intros a Ha. apply KX; [lia| left; unfold fp_strmA; lia].
  - intros a Ha. apply KX; [unfold IS_SIZE_A, ISLayout.isl_SIZE in Ha; lia| right; apply FS; exact Ha].
  - intros NW a Ha. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). apply KX; [lia| right; apply (FW NW); exact Ha].
Qed.

(** the block map: only the ids the state names *)
Theorem srep_infA_map : SREP_INF_MAP_A srep_infA.
Proof.
  intros m L L' HA pv z st (s & SQ & S & W & h & AT) HL.
  destruct (SEQr_ids _ _ SQ) as (E1 & E2 & E3).
  exists s. split; [exact SQ|]. exists S, W, h.
  destruct AT as (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH).
  refine (conj ZS (conj GZ (conj SC (conj LE (conj WK (conj CO (conj WI (conj RG (conj _ (conj WR (conj AP (conj IV SH)))))))))))).
  destruct BL as [(blk & HB & ES & RS) OW]. split.
  - exists blk. rewrite (HL (is_self_blk s)); [exact (conj HB (conj ES RS))| rewrite E1; left; reflexivity].
  - unfold ZRepA.ogrant_atA in *. destruct (is_window_blk s) as [b|] eqn:EW; [| exact OW].
    destruct OW as (blk' & HB' & EW' & RW). exists blk'.
    rewrite (HL b); [exact (conj HB' (conj EW' RW))| unfold inf_blksA, oblkA; rewrite <- E2; right; left; reflexivity].
Qed.

(** the cursor cells are words *)
Theorem srep_infA_cur : SREP_INF_CUR_A srep_infA.
Proof.
  intros m L HA pv z st (s & SQ & S & W & h & ZS & _).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & _).
  exists ni, ai, no, ao. unfold zs_curwA. exact (conj C1 (conj C2 (conj C3 C4))).
Qed.

(** the header map: read only at the state's header id *)
Theorem srep_infA_ha : SREP_INF_HA_A srep_infA.
Proof.
  intros m L HA HA' pv z st (s & SQ & S & W & h & AT) EH.
  destruct (SEQr_ids _ _ SQ) as (E1 & E2 & E3).
  exists s. split; [exact SQ|]. exists S, W, h.
  destruct AT as (ZS & GZ & REST). split; [exact ZS|]. split; [| exact REST].
  unfold ZRepA.gzh_addrA in *. rewrite E3 in *.
  case_eq (is_head st =? 0); intros E0; rewrite E0 in GZ; [exact GZ|].
  destruct GZ as (P & HAa & R). rewrite EH. exact (conj P (conj HAa R)).
Qed.

(** rewriting only the cursor cells *)
Lemma rw_cells_wv : forall segs (m : mem) A cs i, rw_cells segs m A cs -> 0 <= i < Z.of_nat (cells_size cs) ->
  wview segs m (Mem.wa (A + i)) <> None.
Proof. intros segs m A cs i [[_ _] (_ & _ & W)] Hi. exact (W i Hi). Qed.

Ltac rwkC AGnc := eapply rw_cells_keepK; [eassumption|]; intros x Hx;
  cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in Hx;
  apply AGnc; [lia| unfold cur_ivlA; lia].

Lemma zsrepA_keep_cur : forall mok za zf (m m' : mem) pv S z ni' ai' no' ao',
  ZRepA.zsrepA mok za zf m pv S z ->
  (forall x, pv <= x < pv + 112 -> ~ cur_ivlA pv x -> m' (Mem.wa x) = m (Mem.wa x)) ->
  zs_curwA m' pv ni' ai' no' ao' -> ZRepA.zsrepA mok za zf m' pv S z.
Proof.
  intros mok za zf m m' pv S z ni' ai' no' ao' ZS AGnc (D1 & D2 & D3 & D4).
  destruct ZS as (Zst & Zza & Zzf & Zop & Zti & Zto & Zdt & Zad & (ma & MOK & Zmsg)
                  & (ni & ai & no & ao & rs & C1 & C2 & C3 & C4 & C5) & R1 & R2 & R3 & R4 & P0 & P8 & P256).
  split; [rwkC AGnc|]. split; [rwkC AGnc|]. split; [rwkC AGnc|]. split; [rwkC AGnc|]. split; [rwkC AGnc|].
  split; [rwkC AGnc|]. split; [rwkC AGnc|]. split; [rwkC AGnc|].
  split; [exists ma; split; [exact MOK| rwkC AGnc]|].
  split; [exists ni', ai', no', ao', rs; split; [exact D1| split; [exact D2| split; [exact D3| split; [exact D4| rwkC AGnc]]]]|].
  exact (conj R1 (conj R2 (conj R3 (conj R4 (conj P0 (conj P8 P256)))))).
Qed.

Lemma wr_at_strm_cur : forall (m m' : mem) pv ni' ai' no' ao', Mem.wr_at psegs m pv 112 ->
  (forall x, pv <= x < pv + 112 -> ~ cur_ivlA pv x -> m' (Mem.wa x) = m (Mem.wa x)) ->
  zs_curwA m' pv ni' ai' no' ao' -> Mem.wr_at psegs m' pv 112.
Proof.
  intros m m' pv ni' ai' no' ao' (WP0 & WP1 & WP) AGnc (D1 & D2 & D3 & D4).
  split; [exact WP0|]. split; [exact WP1|]. intros i Hi.
  assert (NC : ~ cur_ivlA pv (pv + i) -> wview psegs m' (Mem.wa (pv + i)) <> None).
  { intros N. unfold wview. rewrite (AGnc (pv + i)); [exact (WP i Hi)| lia| exact N]. }
  destruct (Z_lt_dec i 8) as [L1|G1].
  { replace (pv + i) with (pv + AddrAUo.o_z_stream__next_in + i) by lia. apply (rw_cells_wv _ _ _ _ i D1). cbn. lia. }
  destruct (Z_lt_dec i 12) as [L2|G2].
  { replace (pv + i) with (pv + AddrAUo.o_z_stream__avail_in + (i - 8)) by lia. apply (rw_cells_wv _ _ _ _ (i - 8) D2). cbn. lia. }
  destruct (Z_lt_dec i 24) as [L3|G3].
  { apply NC. unfold cur_ivlA. lia. }
  destruct (Z_lt_dec i 32) as [L4|G4].
  { replace (pv + i) with (pv + AddrAUo.o_z_stream__next_out + (i - 24)) by lia. apply (rw_cells_wv _ _ _ _ (i - 24) D3). cbn. lia. }
  destruct (Z_lt_dec i 36) as [L5|G5].
  { replace (pv + i) with (pv + AddrAUo.o_z_stream__avail_out + (i - 32)) by lia. apply (rw_cells_wv _ _ _ _ (i - 32) D4). cbn. lia. }
  apply NC. unfold cur_ivlA. lia.
Qed.

Theorem srep_infA_cur_frame : SREP_INF_CUR_FRAME_A srep_infA.
Proof.
  intros m m' L HA pv z st (s & SQ & S & W & h & AT) AG (ni' & ai' & no' & ao' & CUR').
  destruct (SEQr_ids _ _ SQ) as (E1 & E2 & E3).
  pose proof AT as (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH).
  destruct (isk_blocksA_fp L s st S W BL E1 E2) as [FS FW].
  pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
  assert (KN : forall x, pv <= x < pv + 112 -> ~ cur_ivlA pv x -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx N. apply (proj1 (AG x ltac:(lia) ltac:(left; split; [unfold fp_strmA; lia| exact N]))). }
  assert (KB : forall a, 0 <= a < 2^64 -> fp_blksA L (inf_blksA st) a -> m' (Mem.wa a) = m (Mem.wa a)).
  { intros a Ha R. apply (proj1 (AG a Ha ltac:(right; left; exact R))). }
  assert (KX : forall a', 0 <= a' < 2^64 -> (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') ->
                 m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
  { intros a' Ha R. apply (proj1 (AG (shadow_of a') (shadow_of_range a' Ha) ltac:(right; right; exists a'; split; [exact R| reflexivity]))). }
  assert (AS : agree_on m m' S (S + IS_SIZE_A)).
  { intros x Hx. unfold IS_SIZE_A, ISLayout.isl_SIZE in *. apply KB; [lia| apply FS; exact Hx]. }
  assert (AW : W <> 0 -> agree_on m m' W (W + arr_len (is_window s))).
  { intros NW x Hx. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). apply KB; [lia| apply (FW NW); exact Hx]. }
  exists s. split; [exact SQ|]. exists S, W, h.
  unfold IS_SIZE_A, ISLayout.isl_SIZE in *.
  split; [exact (zsrepA_keep_cur _ _ _ m m' pv S z ni' ai' no' ao' ZS KN CUR')|].
  split; [exact GZ|].
  split; [unfold ISLayout.isl_scalars in *; eapply fields_keepK;
          [exact SC| exact ISLayout.isl_layout_within| lia| unfold ISLayout.isl_SIZE; lia| exact AS]|].
  split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact LE]|].
  split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact WK]|].
  split; [eapply cells_keepK; [lia| lia| cbn; lia| eapply agree_on_sub; [exact AS| lia| lia]| exact CO]|].
  split.
  { intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
    eapply cells_keepK; [lia| lia| cbn; lia| | exact (WI NW)]. replace (W + 1 * arr_len (is_window s)) with
      (W + arr_len (is_window s)) by lia. exact (AW NW). }
  split; [exact RG|]. split; [exact BL|].
  split.
  { destruct WR as (WS & WW & WP). split; [eapply wr_at_keepK; [exact WS| exact AS]|].
    split; [intros NW; eapply wr_at_keepK; [exact (WW NW)| exact (AW NW)]| exact (wr_at_strm_cur m m' pv _ _ _ _ WP KN CUR')]. }
  split; [exact AP|]. split; [exact IV|].
  destruct SH as (SZ & SS & SW).
  split; [eapply shz0_keepK; [lia| exact P8| lia| exact SZ| intros a Ha; apply KX; [lia| left; unfold fp_strmA; lia]]|].
  split; [eapply shz0_keepK; [lia| clear - S16; Z.div_mod_to_equations; lia| unfold IS_SIZE_A, ISLayout.isl_SIZE; lia
                             | exact SS| intros a Ha; unfold IS_SIZE_A, ISLayout.isl_SIZE in Ha; apply KX; [lia| right; apply FS; exact Ha]]|].
  intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
  eapply shz_keepK; [lia| clear - W16; Z.div_mod_to_equations; lia| rewrite WL; apply Z.pow_pos_nonneg; lia
                    | exact (SW NW)| intros a Ha; apply KX; [lia| right; apply (FW NW); exact Ha]].
Qed.
