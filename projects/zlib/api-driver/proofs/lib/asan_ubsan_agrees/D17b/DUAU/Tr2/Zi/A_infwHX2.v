(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* BOTH-image text Both/DUA/Zi/A_infwHX2.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (inflate() G6 the header layer, H4 EXT-H,           ): the transfer lemmas EXT-H's proof uses to run
   case R's exit lemmas (A_infwX1 .. X6) at the patched memory A_infwHJRp.patchA (the body's exit memory off the final
   record, the entry's on it) and carry their conclusions to the real exit memory:
   - lv_memEF_pt / lv_memEF_grow: the epilogue's stores act pointwise, so the two return memories agree off the record
     and the real one has every byte the patched one has;
   - rg_hfpA6: a byte of the entry record's DSL ranges is in its J6A footprint (hfpA6_in_ranges the other way);
   - hfpA6_dslA: a byte of the final record's J6A footprint is in its DSL footprint hfpA (the buffers kept, hrel);
   - hd_off_bodyXA: the entry record is off the body's own writes (hctxA, and client memory is never shadow);
   - srep_at_hz_of: the exit's srep at the state with the record's id, from its parts at the head-free state;
   - in_franges_dec, outside_map_nin, rg_head_in: range-list plumbing.
   r1 (InflHdSA r2,               ): obuf_shA0_epiA, a buffer's shadow off the epilogue's stores (the frame F's first
   word and shadow, the slot flag), for hrepA6_agree r2's new premise, with buf_in_rgA for its placement premise. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_CallAh.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_infwHJRp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase.
#[local] Set Keyed Unification.   (*                   , as in the placed A twin                           (the AU                  sets it #[local]) *)
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(** the epilogue's stores act pointwise *)
Lemma wbytes_pt : forall bs (m1 m2 : mem) a x, m1 x = m2 x -> wbytes m1 a bs x = wbytes m2 a bs x.
Proof.
  induction bs as [|b bs IH]; intros m1 m2 a x E; cbn [wbytes]; [exact E|].
  apply IH. destruct (bv_eqb x a); [reflexivity | exact E].
Qed.

Lemma lv_memEF_pt : forall (M1 M2 : mem) NF SH flagp x, M1 x = M2 x ->
  InflA_Lv7a.lv_memEF M1 NF SH flagp x = InflA_Lv7a.lv_memEF M2 NF SH flagp x.
Proof. intros M1 M2 NF SH flagp x E. unfold InflA_Lv7a.lv_memEF. repeat apply wbytes_pt. exact E. Qed.

Lemma wbytes_grow : forall bs (m1 m2 : mem) a, (forall x, m1 x <> None -> m2 x <> None) ->
  forall x, wbytes m1 a bs x <> None -> wbytes m2 a bs x <> None.
Proof.
  induction bs as [|b bs IH]; intros m1 m2 a G; cbn [wbytes]; [exact G|].
  apply IH. intros y. destruct (bv_eqb y a); [intros _; discriminate | apply G].
Qed.

Lemma lv_memEF_grow : forall (M1 M2 : mem) NF SH flagp, (forall x, M1 x <> None -> M2 x <> None) ->
  forall x, InflA_Lv7a.lv_memEF M1 NF SH flagp x <> None -> InflA_Lv7a.lv_memEF M2 NF SH flagp x <> None.
Proof. intros M1 M2 NF SH flagp G. unfold InflA_Lv7a.lv_memEF. do 11 apply wbytes_grow. exact G. Qed.

(** the patched memory, byte by byte *)
Lemma hfpA6_dec : forall H hb g x, {InflHdSA.hfpA6 H hb g x} + {~ InflHdSA.hfpA6 H hb g x}.
Proof.
  intros H hb g x. destruct (A_infwHJRp.hfpA6b H hb g x) eqn:E.
  - left. apply A_infwHJRp.hfpA6b_spec. exact E.
  - right. intros B. apply A_infwHJRp.hfpA6b_spec in B. rewrite B in E. discriminate E.
Qed.

Lemma patchA_on : forall H hb g (m M : mem) x, InflHdSA.hfpA6 H hb g (bv_unsigned x) ->
  A_infwHJRp.patchA H hb g m M x = m x.
Proof. intros H hb g m M x B. unfold A_infwHJRp.patchA. apply A_infwHJRp.hfpA6b_spec in B. rewrite B. reflexivity. Qed.

Lemma patchA_off : forall H hb g (m M : mem) x, ~ InflHdSA.hfpA6 H hb g (bv_unsigned x) ->
  A_infwHJRp.patchA H hb g m M x = M x.
Proof.
  intros H hb g m M x N. unfold A_infwHJRp.patchA.
  destruct (A_infwHJRp.hfpA6b H hb g (bv_unsigned x)) eqn:E; [| reflexivity].
  exfalso. apply N. apply A_infwHJRp.hfpA6b_spec. exact E.
Qed.

Lemma patchA_keep : forall H hb g (m M : mem) x, M x = m x -> A_infwHJRp.patchA H hb g m M x = m x.
Proof.
  intros H hb g m M x E. unfold A_infwHJRp.patchA.
  destruct (A_infwHJRp.hfpA6b H hb g (bv_unsigned x)); [reflexivity | exact E].
Qed.

Lemma patchA_keepM : forall H hb g (m M : mem) x, M x = m x -> A_infwHJRp.patchA H hb g m M x = M x.
Proof.
  intros H hb g m M x E. unfold A_infwHJRp.patchA.
  destruct (A_infwHJRp.hfpA6b H hb g (bv_unsigned x)); [symmetry; exact E | reflexivity].
Qed.

Lemma patchA_grow : forall H hb g (m M : mem), (forall x, m x <> None -> M x <> None) ->
  (forall x, m x <> None -> A_infwHJRp.patchA H hb g m M x <> None)
  /\ (forall x, A_infwHJRp.patchA H hb g m M x <> None -> M x <> None).
Proof.
  intros H hb g m M G. split; intros x Hx; unfold A_infwHJRp.patchA in *;
    destruct (A_infwHJRp.hfpA6b H hb g (bv_unsigned x)); first [exact Hx | exact (G x Hx)].
Qed.

(** a byte of the entry record's DSL ranges is in its J6A footprint *)
Lemma rg_hfpA6 : forall HA id H hb g x, HA id = Some H -> A_infwHJRe.hb_ofA HA id g hb ->
  MemRel.in_franges (ZtRepA.head_rangesA HA (id, g)) x -> InflHdSA.hfpA6 H hb g x.
Proof.
  intros HA id H hb g x EH (BX & BN & BC) Hx. unfold ZtRepA.head_rangesA in Hx. cbv beta iota in Hx. rewrite EH in Hx.
  rewrite !A_infwHJRp.in_franges_app in Hx. cbn [MemRel.in_franges] in Hx.
  destruct Hx as [[Hx|[]]|[Hx|[Hx|Hx]]].
  - left. change (Z.of_N SIZEOF_gz_header) with 80 in Hx. exact Hx.
  - right; left. unfold ZtRepA.obuf_rangeA in Hx. destruct (gzh_extra g) as [l|]; [| destruct Hx].
    cbn [ZtRepA.obuf_ptrA] in BX. rewrite BX in Hx. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[]]. cbn [InflHdSA.obuf_inA]. unfold zlength. exact Hx.
  - right; right; left. unfold ZtRepA.obuf_rangeA in Hx. destruct (gzh_name g) as [l|]; [| destruct Hx].
    cbn [ZtRepA.obuf_ptrA] in BN. rewrite BN in Hx. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[]]. cbn [InflHdSA.obuf_inA]. unfold zlength. exact Hx.
  - right; right; right. unfold ZtRepA.obuf_rangeA in Hx. destruct (gzh_comment g) as [l|]; [| destruct Hx].
    cbn [ZtRepA.obuf_ptrA] in BC. rewrite BC in Hx. cbn [MemRel.in_franges] in Hx.
    destruct Hx as [Hx|[]]. cbn [InflHdSA.obuf_inA]. unfold zlength. exact Hx.
Qed.

(** the struct's range is the first of the record's ranges *)
Lemma rg_head_in : forall HA id H g, HA id = Some H -> In (H, 80) (ZtRepA.head_rangesA HA (id, g)).
Proof.
  intros HA id H g EH. unfold ZtRepA.head_rangesA. cbv beta iota. rewrite EH.
  apply in_or_app. left. left. reflexivity.
Qed.

(** one buffer of the final record: in the DSL ranges at the entry's address *)
Lemma obuf_dslA : forall HA key (o o' : option (list Z)) p x,
  ZtRepA.obuf_ptrA HA key o p -> ZiHdKept.hbuf_kept o o' -> InflHdSA.obuf_inA p o' x ->
  MemRel.in_franges (ZtRepA.obuf_rangeA HA key o') x.
Proof.
  intros HA key o [l'|] p x OP K Hx; [| destruct Hx].
  destruct K as (l & -> & EL). cbn [ZtRepA.obuf_ptrA] in OP. cbn [InflHdSA.obuf_inA] in Hx.
  unfold ZtRepA.obuf_rangeA. rewrite OP. cbn [MemRel.in_franges]. left. unfold zlength in Hx. exact Hx.
Qed.

(** a byte of the final record's J6A footprint is in its DSL footprint (A_infwStmt.hfpA) *)
Lemma hfpA6_dslA : forall HA id H hb g g' x, HA id = Some H -> A_infwHJRe.hb_ofA HA id g hb ->
  ZiHdKept.hbufs_kept g g' -> InflHdSA.hfpA6 H hb g' x -> A_infwStmt.hfpA HA id g' x.
Proof.
  intros HA id H hb g g' x EH (BX & BN & BC) (KX & KN & KC & _) Hx.
  assert (IN : MemRel.in_franges (ZtRepA.head_rangesA HA (id, g')) x).
  { unfold ZtRepA.head_rangesA. cbv beta iota. rewrite EH. rewrite !A_infwHJRp.in_franges_app.
    cbn [MemRel.in_franges].
    destruct Hx as [Hx|[Hx|[Hx|Hx]]].
    - left. left. change (Z.of_N SIZEOF_gz_header) with 80. exact Hx.
    - right. left. exact (obuf_dslA HA _ _ _ _ x BX KX Hx).
    - right. right. left. exact (obuf_dslA HA _ _ _ _ x BN KN Hx).
    - right. right. right. exact (obuf_dslA HA _ _ _ _ x BC KC Hx). }
  destruct (InflHdFrA.in_franges_In _ x IN) as (a & n & Hi & Hr).
  exists (a, n). split; [exact Hi | exact Hr].
Qed.

(** range-list plumbing *)
Lemma in_franges_dec : forall F x, {MemRel.in_franges F x} + {~ MemRel.in_franges F x}.
Proof.
  induction F as [|[lo n] F IH]; intros x; cbn [MemRel.in_franges]; [right; intros []|].
  destruct (Z_le_dec lo x) as [L1|L1]; [destruct (Z_lt_dec x (lo + n)) as [L2|L2]|].
  - left. left. lia.
  - destruct (IH x) as [I|I]; [left; right; exact I | right; intros [Hx|Hx]; [lia | exact (I Hx)]].
  - destruct (IH x) as [I|I]; [left; right; exact I | right; intros [Hx|Hx]; [lia | exact (I Hx)]].
Qed.

Lemma outside_map_nin : forall (RG : list (Z * Z)) x, outside (map (fun r => (fst r, fst r + snd r)) RG) x ->
  ~ MemRel.in_franges RG x.
Proof.
  induction RG as [|[a n] RG IH]; intros x; cbn [map outside MemRel.in_franges fst snd]; [tauto|].
  intros (H1 & H2) [Hx|Hx]; [lia | exact (IH x H2 Hx)].
Qed.

(** the entry record is off the body's own writes and the window *)
Lemma hd_off_bodyXA : forall v RNG hb g (M : mem) put0 put1 x, InflCtx6a.ictxA v ->
  InflHdSA.hctxA v RNG hb g -> InflHdSA.hrepA6 M (InflCtx6a.ca_hd v) hb g ->
  InflHdSA.hfpA6 (InflCtx6a.ca_hd v) hb g x -> 0 <= put0 -> put1 <= InflCtx6a.ca_NO v ->
  ~ InflA_CallF.bodyXA v put0 put1 x
  /\ ~ (InflCtx6a.ca_WB v <= x < InflCtx6a.ca_WB v + InflCtx6a.ca_WN v).
Proof.
  intros v RNG hb g M put0 put1 x C HC HR Hx P0 P1.
  pose proof (InflCtx6a.ia_am v C) as (Am_C & _ & Am_N & _).
  pose proof (InflA_CallAh.nshz_NF v C) as N8.
  destruct HC as (HCf & _).
  destruct (HCf x Hx) as (N1 & N2 & N3 & N4 & N5 & _ & N7 & NW & N9 & _).
  destruct (InflHdFrA.hfpA6_amem M _ hb g x HR Hx) as (a & n & Ha & Hax).
  split; [| exact NW].
  unfold InflA_CallF.bodyXA.
  intros [B|[B|[B|[B|[B|[B|[B|[B|[B|B]]]]]]]]].
  - exact (N1 B).
  - apply N2. unfold InflCtx6a.IA_NFR. lia.
  - apply N2. unfold InflCtx6a.IA_NFR. lia.
  - apply (InflHdFrA.client_not_shadow _ InflCtx6a.IA_NFR a n x Am_N Ha ltac:(unfold InflCtx6a.IA_NFR; lia) Hax).
    rewrite N8. exact B.
  - exact (N3 B).
  - exact (InflHdFrA.client_not_shadow _ InflCtx6a.IA_CSTK a n x Am_C Ha ltac:(unfold InflCtx6a.IA_CSTK; lia) Hax B).
  - exact (N4 B).
  - exact (N5 B).
  - apply N7. lia.
  - exact (N9 B).
Qed.

(** the exit's srep at the state carrying the record's id: every part but gzh_addrA reads no head id *)
Lemma srep_at_hz_of : forall za zf hdr (m : mem) BM HA pv z (s : inflate_state) h S W hz,
  ZRepA.zsrepA ZiRepA.zmsg_infA za zf m pv S z -> ZRepA.gzh_addrA HA h hz ->
  ISLayout.isl_scalars Segs6a.s6a_segs ZiRepA.LENFIX_A ZiRepA.DISTFIX_A m S (ISLayout.ISP pv W) (iset_head s hz) ->
  MemRel.cells Segs6a.s6a_segs m (S + 168) 2 2 320 (arr_get (is_lens s)) ->
  MemRel.cells Segs6a.s6a_segs m (S + 808) 2 2 288 (arr_get (is_work s)) ->
  MemRel.cells Segs6a.s6a_segs m (S + 1384) 4 4 1444 (arr_get (is_codes s)) ->
  (W <> 0 -> MemRel.cells Segs6a.s6a_segs m W 1 1 (arr_len (is_window s)) (arr_get (is_window s))) ->
  ZiRepA.isk_rangesA s -> ZiRepA.isk_blocksA hdr BM s S W -> ZiRepA.isk_wrA m s S W pv -> ZiRepA.isk_apartA pv S W s ->
  ZiRepA.isk_invA s S W pv -> ZiRepA.isk_shA m s S W pv ->
  ZiRepA.srep_infA_at_hz za zf hdr m BM HA pv z (iset_head s h) S W hz.
Proof.
  intros za zf hdr m BM HA pv z [] h S W hz A B C D E F G R1 R2 R3 R4 R5 R6.
  exact (conj A (conj B (conj C (conj D (conj E (conj F (conj G (conj R1 (conj R2 (conj R3 (conj R4
           (conj R5 R6)))))))))))).
Qed.

(** r1: a buffer whose bytes lie in a list of client ranges, each apart from F's 64 bytes: client memory, apart from
    them too (obuf_shA0_epiA's last premise; kept out of the exit proof's large context, where lia does not scale) *)
Lemma buf_in_rgA : forall (RG : list (Z * Z)) (p len F : Z),
  (forall r, In r RG -> amem_rng (fst r) (snd r)) ->
  (forall a n, In (a, n) RG -> a + n <= F \/ F + 64 <= a) ->
  0 < len -> (forall x, p <= x < p + len -> MemRel.in_franges RG x) ->
  0 <= p /\ p + len <= 2 ^ 47 /\ forall x, p <= x < p + len -> ~ (F <= x < F + 64).
Proof.
  intros RG p len F AM AP L0 IN.
  destruct (InflHdFrA.in_franges_In RG p (IN p ltac:(lia))) as (a0 & n0 & Hi0 & Hr0).
  destruct (InflHdFrA.in_franges_In RG (p + len - 1) (IN (p + len - 1) ltac:(lia))) as (a1 & n1 & Hi1 & Hr1).
  pose proof (AM _ Hi0) as AM0. pose proof (AM _ Hi1) as AM1. cbn [fst snd] in AM0, AM1.
  unfold amem_rng, SHB, HIGHMEM_LO in AM0, AM1. change (2 ^ 47) with 140737488355328 in *.
  split; [lia|]. split; [lia|].
  intros x Hx HF. destruct (InflHdFrA.in_franges_In RG x (IN x Hx)) as (a & n & Hi & Hr).
  pose proof (AP a n Hi) as APa. lia.
Qed.

(** r1: a present buffer's shadow is off the epilogue's stores. The frame's first word and the slot flag lie outside
    the shadow region (ABase.sclr); the frame's shadow is the 8 shadow bytes of its 64-aligned 64 bytes, and the buffer
    lies apart from those 64 bytes *)
Lemma obuf_shA0_epiA : forall (p : Z) (o : option (list Z)) (F flagp : Z),
  0 <= F -> F mod 64 = 0 -> ABase.sclr F 64 -> 0 <= flagp -> ABase.sclr flagp 1 ->
  (forall l, o = Some l -> 0 < zlength l ->
     0 <= p /\ p + zlength l <= 2 ^ 47 /\ forall x, p <= x < p + zlength l -> ~ (F <= x < F + 64)) ->
  InflHdFrA.obuf_shA0 [(F, 8); (shadow_of F, 8); (flagp, 1)] p o.
Proof.
  intros p [l|] F flagp F0 F64 SF L0 SL HX; [| exact I]. cbn [InflHdFrA.obuf_shA0].
  intros Hl y Hy Hin. destruct (HX l eq_refl Hl) as (P0 & P47 & HX').
  assert (AP : p + zlength l <= F \/ F + 64 <= p).
  { destruct (Z_le_gt_dec (p + zlength l) F) as [A|A]; [left; exact A|].
    destruct (Z_le_gt_dec (F + 64) p) as [B|B]; [right; exact B|].
    exfalso. apply (HX' (Z.max p F)); lia. }
  clear HX HX'. unfold ABase.sclr, ABase.KLS in SF, SL. cbn [MemRel.in_franges] in Hin.
  change (2 ^ 47) with 140737488355328 in P47.
  unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
  rewrite Z2Nat.id in Hy by (Z.div_mod_to_equations; lia).
  Z.div_mod_to_equations; lia.
Qed.
