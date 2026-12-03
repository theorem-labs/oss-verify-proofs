(*            (shared C5               , rules                ):                                 ,                 11-15 text                                  (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*          (               ),           ,             helper (                                  ; owner          ;
                          row Zd/ZdDeflW4 + star, the 7 W4 texts): the WRITER of this AU text. Both route, bundle
                            
   (          b06fdb61): port_r4 +             of the       11-15 Both source ad138cba4e3a57ccbd3686525e5a544f (guard 0), retarget_r5
   +              SPEED edition carried from the placed ASan r2 twin                                                                  (3-way merge over the
           template                                 , my copies of          's p1carry tools): carried: img_sh_out_run's literal-free shadow_of AddrAU.img_hi and AddrAU.img_hi / 8 (the port's two 11-15 numerals failed on AU; retarget_r5 had rewritten the two hex image tops of l.179-180 to AddrAU.img_hi) and srep_defA_at_after_nA's 22-goal sweep in goal ranges (was one all:, 5.1 s u).
   Closed arity: 5 Section lemmas carry `Proof using <list>`, each list = the lemma's used Section variables in the Both port + its numeral fixes alone (Set Suggest Proof Using,            ), so the closed arity is the Both port's; a kernel compare against that reference (w4/chk/W4K.v: kc_ types + kb_ eq_refl bodies of every name) passes, and its negative control rejects the unpinned carry. Numeral decisions (decscan r17 0 after the carry): l.142-144's 15-digit numeral = 2^47 (the user address-space top, both images) and its / 8: values, stay.
   Statements: the Both port's (paths / names / AddrAU forms only). *)
(* BOTH-image text Both/DUA/Zd/ZdDeflW4KeepA.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* reloc14 9a9fc44a239a4c1519d1aea07805bea1 *)
(*              (W4a, ASan deflate() at the stream, the post kit 2,           ): from the run's post
   (ZdDeflW4RunA.run_postA) to deflate_hkA r1's: the run's regions ZRFo inside the stream's (strm_rngsA, the output
   buffer, the stack window); the fake-frame keep over a smaller set (the stack window holds no live block and no fake
   frame's shadow); the image's shadow apart from the run's regions (img_sh_out), so the trees tables' and the
   configuration table's shadow survive (ZcC2KeepA's lemmas, restated here); the free stack after growth (ZdBrU's
   stk_grows); the twin's representation after the run at the byte-normal twin ZdNormW.normw (ZdDeflPostGU's
   srep_at_after_n / srep_at_run_g on the ASan representation, gzhead 0). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflInvBk TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel DSLayout ZSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4A. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4KitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflW4PreA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require ZcDeflStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdTwinU ZdNormW.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepD ZtSizeKeepD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DS6 DeflBlkApi6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflApiF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
Local Notation ablk3 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr * Z * Z)%type.

(** * franges over an append (ZdSetDictA2's in_franges_app_introA / in_franges_appA) *)
Lemma in_franges_app_intro : forall (F G : MemRel.franges) x,
  MemRel.in_franges F x \/ MemRel.in_franges G x -> MemRel.in_franges (F ++ G) x.
Proof.
  induction F as [|[lo len] F IH]; intros G x H; cbn [app MemRel.in_franges] in *; [destruct H as [[]|H]; exact H|].
  destruct H as [[H|H]|H]; [left; exact H | right; apply IH; left; exact H | right; apply IH; right; exact H].
Qed.

Lemma in_franges_app : forall (F G : MemRel.franges) x,
  MemRel.in_franges (F ++ G) x -> MemRel.in_franges F x \/ MemRel.in_franges G x.
Proof.
  induction F as [|[lo len] F IH]; intros G x H; cbn [app MemRel.in_franges] in *; [right; exact H|].
  destruct H as [H|H]; [left; left; exact H|]. destruct (IH G x H) as [H'|H']; [left; right; exact H' | right; exact H'].
Qed.

(** * the twins' blocks, the gzhead put back *)
Lemma def_blksA_deqW : forall s1 s2, ZdDeqU.DEQs s1 s2 -> LibRepA.def_blksA s2 = LibRepA.def_blksA s1.
Proof.
  intros s1 s2 DQ. unfold LibRepA.def_blksA.
  assert (E1 : ds_self_blk s2 = ds_self_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E2 : ds_window_blk s2 = ds_window_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E3 : ds_prev_blk s2 = ds_prev_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E4 : ds_head_blk s2 = ds_head_blk s1) by ZdTwinU.deq_eq DQ.
  assert (E5 : ds_pending_buf_blk s2 = ds_pending_buf_blk s1) by ZdTwinU.deq_eq DQ.
  rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

Lemma set_gzhead_sameW : forall X, ds_gzhead X = 0 -> set_gzhead X 0 = X.
Proof. intros [] E. cbn in E. subst. reflexivity. Qed.

(** * zp_ofB's two error entries *)
Lemma zp_ofB_se : forall inp outp resv za zf cur ma,
  ZSLayout.zp_msg (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) (MSG_ERR Z_STREAM_ERROR) = DeflApiF6a.ZMSG_SE_A.
Proof. intros. unfold ZdDeflW4A.zp_ofB, ZdDeflW4A.zmsg_mapA. cbn [ZSLayout.zp_msg]. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma zp_ofB_be : forall inp outp resv za zf cur ma,
  ZSLayout.zp_msg (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) (MSG_ERR Z_BUF_ERROR) = DeflApiF6a.ZMSG_BE_A.
Proof. intros. unfold ZdDeflW4A.zp_ofB, ZdDeflW4A.zmsg_mapA. cbn [ZSLayout.zp_msg]. reflexivity. Qed.

(** * the run's regions: the stack window, or the stream's regions and the output buffer *)
Lemma zrfo_cases : forall za zf hdr (m : mem) (BL : N -> option ablk3) HA pv z ds S p K sp inp outp resv cur ma
    (inb : list Z) out_cap olen a,
  ZdRepA.srep_defA_at_hz za zf hdr m BL HA pv z ds S p 0 -> 0 <= hdr -> 0 <= olen <= out_cap ->
  MemRel.in_franges (DeflBlkApi6_free.ZRFo K S sp p (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma)
                       (set_strm ds (cstrm_of_call (mkZCall inb out_cap z))) olen) a ->
  (sp - K <= a < sp - K + K) \/ MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) a.
Proof.
  intros za zf hdr m BL HA pv z ds S p K sp inp outp resv cur ma inb out_cap olen a SA H0 OL Ha.
  pose proof SA as SA0. destruct SA0 as (_ & PS & _ & _ & _ & _ & _ & _ & _ & _ & DZ & _).
  destruct DZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & LW & LP & LH & LB & _).
  pose proof (ZdDeflW4PreA.ds_regionsA za zf hdr m BL HA pv z ds S p 0 SA H0) as RG.
  assert (IN5 : forall R, In R [(S, ZdRepA.DS_SIZE_A); (DSLayout.p_window p, arr_len (ds_window ds));
                  (DSLayout.p_prev p, 2 * arr_len (ds_prev ds)); (DSLayout.p_head p, 2 * arr_len (ds_head ds));
                  (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds))] ->
                fst R <= a < fst R + snd R ->
                MemRel.in_franges (ZcDeflStmtA.strm_rngsA BL pv ds ++ [(outp, out_cap)]) a).
  { intros R HR Hx. destruct (RG R HR) as (b & blk & Hb & Eb & L1 & L2 & _). apply in_franges_app_intro. left.
    apply (ZdDeflW4KitA.in_rngs_blk BL pv ds b blk a Hb Eb). lia. }
  unfold DeflBlkApi6_free.ZRFo, DS6.ds6_SIZE, ZSLayout.zsl_SIZE, ZdDeflW4A.zp_ofB in Ha.
  cbn [MemRel.in_franges ZSLayout.zp_out ds_w_size ds_hash_size ds_lit_bufsize set_strm] in Ha.
  rewrite PS in Ha.
  destruct Ha as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]].
  - left. exact H.
  - right. apply (IN5 (S, ZdRepA.DS_SIZE_A)); [left; reflexivity | cbn [fst snd]; unfold ZdRepA.DS_SIZE_A; exact H].
  - right. apply (IN5 (DSLayout.p_window p, arr_len (ds_window ds))); [right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply (IN5 (DSLayout.p_prev p, 2 * arr_len (ds_prev ds))); [do 2 right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply (IN5 (DSLayout.p_head p, 2 * arr_len (ds_head ds))); [do 3 right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply (IN5 (DSLayout.p_pending_buf p, arr_len (ds_pending_buf ds)));
      [do 4 right; left; reflexivity | cbn [fst snd]; lia].
  - right. apply in_franges_app_intro. left. exact (ZdDeflW4KitA.in_rngs_pv BL pv ds a H).
  - right. apply in_franges_app_intro. right. cbn [MemRel.in_franges]. left. lia.
Qed.

(** * the fake-frame keep over a larger excluded set, and the stack window outside the kept blocks *)
Lemma fk_keep_shrink : forall (W W' : MemRel.franges) LB (m m' : mem), FrameA.fk_keep_out W LB m m' ->
  (forall a, 0 <= a < 2^64 -> MemRel.in_franges W a -> ~ MemRel.in_franges W' a ->
     ~ (ABase.in_block LB a \/ exists a', ABase.in_fake LB a' /\ a = shadow_of a')) ->
  FrameA.fk_keep_out W' LB m m'.
Proof.
  intros W W' LB m m' H SH a Ha N B. apply H; [exact Ha | intro HW; exact (SH a Ha HW N B) | exact B].
Qed.

Section Keep.
Context {rc : runConstT}.
Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).

Lemma stack_not_kept : forall L RNG st LB (m : mem) lo sp K a, AHEAPa L RNG st LB m -> ATOP + 4096 <= lo ->
  lo <= sp - K -> sp - K <= a < sp - K + K ->
  ~ (ABase.in_block LB a \/ exists a', ABase.in_fake LB a' /\ a = shadow_of a').
Proof using .
  intros L RNG st LB m lo sp K a HP LO LK Ha [(b & Hb & H1) | (a' & (cls & A & n & Hin & H2) & E)].
  - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m b HP Hb)
      as (_ & _ & BB). lia.
  - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st LB m _ HP Hin)
      as (B1 & B2 & B3). cbn [ABase.ab_addr ABase.ab_size] in B1, B2, B3.
    pose proof (@RunConst.ATOP_range rc) as AR. unfold RunConst.ATOP_MIN, RunConst.ATOP_MAX in AR.
    assert (A0 : 0 <= a') by (unfold ABase.AIMG_HI in B1; lia).
    assert (A1 : a' <= 140737479966720) by lia.
    assert (A2 : a' / 8 <= 140737479966720 / 8) by (apply Z.div_le_mono; lia).
    change (140737479966720 / 8) with 17592184995840 in A2.
    subst a. unfold shadow_of, SHB in Ha. rewrite Z.shiftr_div_pow2 in Ha by lia. change (2 ^ 3) with 8 in Ha.
    clear - Ha LK LO AR A2. lia.
Qed.

End Keep.

(** * the image's shadow, apart from the run's regions *)
Definition img_sh_out (W : list (Z * Z)) : Prop :=
  forall x, SHB <= x < shadow_of AddrAU.img_hi -> ~ MemRel.in_franges W x.

Lemma img_sh_out_run : forall K S sp p zp X0 olen L,
  Forall (fun r => amem_rng (fst r) (snd r)) (DeflBlkApi6_free.zr_regions K S sp p zp X0) ->
  0 <= olen <= Z.of_nat (length (cs_out_rev (ds_strm X0))) + cs_avail_out (ds_strm X0) ->
  ABase.AIMG_HI <= ABase.al_fake L -> amem_rng (ABase.al_fake L) AFake_iface.FAKESZ ->
  img_sh_out (DeflBlkApi6_free.ZRFo K S sp p zp X0 olen ++ FrameA.fake_out L).
Proof.
  intros K S sp p zp X0 olen L BAND OL FH FAM x Hx Hin.
  (* r2 port: shadow_of img_hi is r2's value (vm_compute), not the 11-15 numeral *)
  let v := eval vm_compute in (shadow_of AddrAU.img_hi) in
  assert (E : shadow_of AddrAU.img_hi = v) by (vm_compute; reflexivity). rewrite E in Hx.
  unfold DeflBlkApi6_free.zr_regions in BAND.
  apply Forall_cons_iff in BAND as [B1 BAND]. apply Forall_cons_iff in BAND as [B2 BAND].
  apply Forall_cons_iff in BAND as [B3 BAND]. apply Forall_cons_iff in BAND as [B4 BAND].
  apply Forall_cons_iff in BAND as [B5 BAND]. apply Forall_cons_iff in BAND as [B6 BAND].
  apply Forall_cons_iff in BAND as [B7 BAND]. apply Forall_cons_iff in BAND as [B8 _].
  cbn [fst snd] in B1, B2, B3, B4, B5, B6, B7, B8.
  apply in_franges_app in Hin. destruct Hin as [Hin|Hin].
  - unfold DeflBlkApi6_free.ZRFo in Hin. cbn [MemRel.in_franges] in Hin.
    unfold amem_rng, SHB, HIGHMEM_LO in *.
    destruct Hin as [H|[H|[H|[H|[H|[H|[H|[H|[]]]]]]]]];
      [ clear - H Hx B1 | clear - H Hx B2 | clear - H Hx B3 | clear - H Hx B4 | clear - H Hx B5 | clear - H Hx B6
      | clear - H Hx B7 | clear - H Hx B8 OL ]; lia.
  - unfold FrameA.fake_out in Hin. cbn [MemRel.in_franges] in Hin.
    destruct Hin as [H|[H|[]]].
    + clear - H Hx FAM. unfold amem_rng, SHB, HIGHMEM_LO in *. lia.
    + clear - H Hx FH. unfold shadow_of, SHB, ABase.AIMG_HI in *. rewrite Z.shiftr_div_pow2 in H by lia.
      change (2 ^ 3) with 8 in H. assert (F8 : AddrAU.img_hi / 8 <= ABase.al_fake L / 8) by (apply Z.div_le_mono; lia).
      let v := eval vm_compute in (AddrAU.img_hi / 8) in change (AddrAU.img_hi / 8) with v in F8. lia.
Qed.

(** ZcC2KeepA's img_shz0_agree / img_shz_agree / trees_tab_agreeA, word for word *)
Lemma img_shz0_agreeW : forall W (m m' : mem) P n, MemRel.agree_out W m m' -> img_sh_out W -> 0 <= P -> 0 < n ->
  P + n <= AddrAU.img_hi -> shz0 s6a_segs m P n -> shz0 s6a_segs m' P n.
Proof.
  intros W m m' P n AG IO P0 N0 PN S. apply (shz0_agree s6a_segs W m m' P n AG); [| exact S].
  intros x Hx. apply IO. unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. clear - Hx P0 N0 PN. Z.div_mod_to_equations. lia.
Qed.

Lemma img_shz_agreeW : forall W (m m' : mem) P n, MemRel.agree_out W m m' -> img_sh_out W -> 0 <= P -> 0 < n ->
  P + n <= AddrAU.img_hi -> shz s6a_segs m P n -> shz s6a_segs m' P n.
Proof.
  intros W m m' P n AG IO P0 N0 PN S. apply (shz_agree s6a_segs W m m' P n P0 N0 AG); [| exact S].
  intros x Hx. apply IO. unfold nshz, shadow_of, SHB in *. rewrite !Z.shiftr_div_pow2 in * by lia.
  change (2 ^ 3) with 8 in *. clear - Hx P0 N0 PN. Z.div_mod_to_equations. lia.
Qed.

Lemma trees_tab_agreeW : forall W (m m' : mem), MemRel.agree_out W m m' -> img_sh_out W ->
  TreesApiF6a.trees_tab_shz m -> TreesApiF6a.trees_tab_shz m'.
Proof.
  intros W m m' AG IO (T1 & T2 & T3 & T4 & T5 & T6 & T7 & T8 & T9 & T10 & T11 & T12 & T13).
  refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))))))).
  all: first [ eapply (img_shz0_agreeW W m m'); [exact AG| exact IO| vm_compute; discriminate| reflexivity
                                                  | vm_compute; discriminate| eassumption]
             | eapply (img_shz_agreeW W m m'); [exact AG| exact IO| vm_compute; discriminate| reflexivity
                                                 | vm_compute; discriminate| eassumption] ].
Qed.

Section Cfg.
Context {rc : runConstT}.
Lemma dcfg_agreeW : forall W (m m' : mem), MemRel.agree_out W m m' -> img_sh_out W -> DeflPremA.relro_noneA m' ->
  DeflPremA.dcfg_okA m -> DeflPremA.dcfg_okA m'.
Proof using .
  intros W m m' AG IO RN (_ & SH). split; [exact RN|].
  eapply (img_shz0_agreeW W m m'); [exact AG | exact IO | vm_compute; discriminate | reflexivity
                                   | vm_compute; discriminate | exact SH].
Qed.

(** the free stack after a run that only grows memory (DU/Zd/ZdBrU.stk_grows, word for word) *)
Lemma stk_growsW : forall (m m' : mem) lo hi, stk psegs m lo hi -> StoreOk.mem_grows m m' -> wmono psegs m m' ->
  stk psegs m' lo hi.
Proof using .
  intros m m' lo hi (H0 & H1 & H) G WM. split; [exact H0|]. split; [exact H1|]. intros a Ha.
  destruct (H a Ha) as [W (b & Hb)]. split; [exact (WM _ W)|].
  unfold mrd in *. destruct (m' (wa a)) as [b'|] eqn:E'; [exists b'; reflexivity|].
  destruct (m (wa a)) as [b0|] eqn:E; [exfalso; apply (G (wa a)); [rewrite E; discriminate | exact E'] | exists b; exact Hb].
Qed.
End Cfg.

(** * the twin's representation after the run, at the byte-normal twin (gzhead 0) *)
Lemma windowA_normwA : forall (m : mem) p X, DS6a.ds6a_windowA m p X -> DS6a.ds6a_windowA m p (ZdNormW.normw X).
Proof.
  intros m p X H. unfold DS6a.ds6a_windowA in *. rewrite ZdNormW.normw_window, ZdNormW.amap8_len.
  intros i Hi. rewrite ZdNormW.amap8_get. exact (ZdNormW.cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

Lemma pendA_normwA : forall (m : mem) p X, DS6a.ds6a_pendA m p X -> DS6a.ds6a_pendA m p (ZdNormW.normw X).
Proof.
  intros m p X H. unfold DS6a.ds6a_pendA in *. rewrite ZdNormW.normw_pending_buf, ZdNormW.amap8_len.
  intros i Hi. rewrite ZdNormW.amap8_get. exact (ZdNormW.cells1_wrap8 _ _ _ _ _ H i Hi).
Qed.

(** the run's shadow facts (AF6a's) at the result, whose arrays have the run state's lengths (lzk) *)
Lemma dsk_shA_after : forall (m' : mem) S p zp X0 X sp K,
  DeflKitA6a.AF6a S p zp X0 sp K 0 m' -> DeflBlkApi6_free.lzk X0 X -> ZdRepA.dsk_shA m' X S p.
Proof.
  intros m' S p zp X0 X sp K AF LZ.
  destruct AF as (_ & SHS & SHW & SHP & SHH & SHB' & SHZ & _).
  destruct LZ as (_ & _ & _ & LW & LP & LH & LB & _).
  unfold ZdRepA.dsk_shA. rewrite LW, LP, LH, LB.
  split; [exact SHZ|]. split; [exact SHS|]. split; [exact SHW|]. split; [exact SHP|]. split; [exact SHH| exact SHB'].
Qed.

Section Srep.
Context {rc : runConstT}.

Lemma srep_defA_at_after_nA : forall za zf hdr (m m' : mem) L HA pv z ds S p gh z' X,
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p gh -> wmono psegs m m' ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m' pv S z' -> ds_gzhead X = gh ->
  DS6a.ds6a_scalars m' S p X -> DS6a.ds6a_arrays m' S X -> TreeModel.tree_lens X ->
  DS6a.ds6a_windowA m' p X -> DS6a.ds6a_prevA m' p X -> DS6a.ds6a_headA m' p X -> DS6a.ds6a_pendA m' p X ->
  ds_self_blk X = ds_self_blk ds -> ds_window_blk X = ds_window_blk ds -> ds_prev_blk X = ds_prev_blk ds ->
  ds_head_blk X = ds_head_blk ds -> ds_pending_buf_blk X = ds_pending_buf_blk ds ->
  arr_len (ds_window X) = arr_len (ds_window ds) -> arr_len (ds_prev X) = arr_len (ds_prev ds) ->
  arr_len (ds_head X) = arr_len (ds_head ds) -> arr_len (ds_pending_buf X) = arr_len (ds_pending_buf ds) ->
  ZdRepA.dsk_rangesA X -> ZdRepA.dsizesA X -> ZdRepA.dsk_invA X S p -> ZdRepA.dsk_shA m' X S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv z' (set_gzhead (ZdNormW.normw X) (ds_gzhead ds)) S p gh.
Proof using .
  intros za zf hdr m m' L HA pv z ds S p gh z' X SA WM ZS' GX SC AR TL WA PA HDA PBA
         ESB EWB EPB EHB EBB LW LP LH LB RG SZ IV SH.
  refine (ZdDeflRepA.srep_defA_at_afterA za zf hdr m m' L HA pv z ds S p gh z' (ZdNormW.normw X) SA WM ZS'
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
  (*       the 22-goal sweep in six sentences over goal ranges, the original goal order (was one all:, 5.1 s u) *)
  1-4: first [ unfold ZdNormW.normw; autorewrite with dsf; assumption
             | rewrite ZdNormW.normw_window, ZdNormW.amap8_len; assumption
             | rewrite ZdNormW.normw_pending_buf, ZdNormW.amap8_len; assumption
             | exact (windowA_normwA _ _ _ WA)
             | exact (pendA_normwA _ _ _ PBA)
             | exact (ZdNormW.normw_bytes X)
             | destruct X; assumption ].
  1-4: first [ unfold ZdNormW.normw; autorewrite with dsf; assumption
             | rewrite ZdNormW.normw_window, ZdNormW.amap8_len; assumption
             | rewrite ZdNormW.normw_pending_buf, ZdNormW.amap8_len; assumption
             | exact (windowA_normwA _ _ _ WA)
             | exact (pendA_normwA _ _ _ PBA)
             | exact (ZdNormW.normw_bytes X)
             | destruct X; assumption ].
  1-4: first [ unfold ZdNormW.normw; autorewrite with dsf; assumption
             | rewrite ZdNormW.normw_window, ZdNormW.amap8_len; assumption
             | rewrite ZdNormW.normw_pending_buf, ZdNormW.amap8_len; assumption
             | exact (windowA_normwA _ _ _ WA)
             | exact (pendA_normwA _ _ _ PBA)
             | exact (ZdNormW.normw_bytes X)
             | destruct X; assumption ].
  1-4: first [ unfold ZdNormW.normw; autorewrite with dsf; assumption
             | rewrite ZdNormW.normw_window, ZdNormW.amap8_len; assumption
             | rewrite ZdNormW.normw_pending_buf, ZdNormW.amap8_len; assumption
             | exact (windowA_normwA _ _ _ WA)
             | exact (pendA_normwA _ _ _ PBA)
             | exact (ZdNormW.normw_bytes X)
             | destruct X; assumption ].
  1-3: first [ unfold ZdNormW.normw; autorewrite with dsf; assumption
             | rewrite ZdNormW.normw_window, ZdNormW.amap8_len; assumption
             | rewrite ZdNormW.normw_pending_buf, ZdNormW.amap8_len; assumption
             | exact (windowA_normwA _ _ _ WA)
             | exact (pendA_normwA _ _ _ PBA)
             | exact (ZdNormW.normw_bytes X)
             | destruct X; assumption ].
  all: first [ unfold ZdNormW.normw; autorewrite with dsf; assumption
             | rewrite ZdNormW.normw_window, ZdNormW.amap8_len; assumption
             | rewrite ZdNormW.normw_pending_buf, ZdNormW.amap8_len; assumption
             | exact (windowA_normwA _ _ _ WA)
             | exact (pendA_normwA _ _ _ PBA)
             | exact (ZdNormW.normw_bytes X)
             | destruct X; assumption ].
Qed.

(** the twin [ds] at gzhead 0, the run on [set_strm ds (call)], its result [X]: srep_defA_at of normw X *)
Lemma srep_at_runA0 : forall za zf hdr (m m' : mem) L HA pv z ds S p (inb : list Z) cap flush inp outp resv cur ma,
  let X := fst (Deflate.deflate_core (set_strm ds (cstrm_of_call (mkZCall inb cap z))) flush) in
  ds_gzhead ds = 0 ->
  ZdRepA.srep_defA_at_hz za zf hdr m L HA pv z ds S p 0 -> wmono psegs m m' ->
  DeflBlkApi6a.ZR6a m' S p (ZdDeflW4A.zp_ofB inp outp resv za zf cur ma) X ->
  DeflBlkApi6_free.lzk (set_strm ds (cstrm_of_call (mkZCall inb cap z))) X ->
  ZdRepA.zmsg_defA (cs_msg (ds_strm X)) (ZdDeflW4A.zmsg_mapA cur ma (cs_msg (ds_strm X))) ->
  0 <= cs_total_in (ds_strm X) < 2^64 -> 0 <= cs_total_out (ds_strm X) < 2^64 -> 0 <= cs_adler (ds_strm X) < 2^64 ->
  -2^31 <= cs_data_type (ds_strm X) < 2^31 ->
  ZdRepA.dsk_rangesA X -> ZdDeflRepA.dinv_mA X -> ZdRepA.dsk_shA m' X S p ->
  ZdRepA.srep_defA_at_hz za zf hdr m' L HA pv (zstrm_of_cs (ds_strm X)) (ZdNormW.normw X) S p 0.
Proof using .
  intros za zf hdr m m' L HA pv z ds S p inb cap flush inp outp resv cur ma X G0 SA WM ZR LZ EMA TIR TOR ADR DTR
         RG IM SH.
  pose proof SA as SA0.
  destruct SA0 as (ZS & PS & _ & _ & _ & _ & _ & _ & _ & _ & SZ0 & _ & _ & _ & _ & _ & _ & _ & _ & IV0 & _).
  destruct ZR as (SC & AR & TL & WA & PA & HDA & PBA & ZL & _ & _). rewrite PS in ZL.
  apply ZdDeflW4A.zsl_scalars_BA in ZL.
  pose proof (DeflInvBk.dkeep_deflate_core ds (cstrm_of_call (mkZCall inb cap z)) flush) as DK.
  fold X in DK. destruct DK as (ESB & EWB & EPB & EHB & EBB & _).
  cbn [ds_self_blk ds_window_blk ds_prev_blk ds_head_blk ds_pending_buf_blk set_strm] in ESB, EWB, EPB, EHB, EBB.
  assert (GX : ds_gzhead X = 0).
  { pose proof (ZtKeepD.gzk_deflate_core (set_strm ds (cstrm_of_call (mkZCall inb cap z))) flush) as G.
    fold X in G. unfold ZtKeepD.gzk in G. rewrite G. exact G0. }
  destruct LZ as (LW0 & LH0 & LL0 & LW & LP & LH & LB & _).
  cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm] in LW0, LH0, LL0, LW, LP, LH, LB.
  pose proof SZ0 as SZ1.
  destruct SZ0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & AW & AP & AH & AB & _).
  destruct (ZtSizeKeepD.szk_deflate_core_fields (set_strm ds (cstrm_of_call (mkZCall inb cap z))) flush)
    as (E1 & E2 & E3 & E4 & E5 & E6 & E7).
  assert (SZ : ZdRepA.dsizesA X)
    by exact (ZdDeflRepA.dsizesA_after ds X SZ1 E1 E2 E3 E4 E5 E6 E7 LW0 LH0 LL0 LW LP LH LB).
  assert (IV : ZdRepA.dsk_invA X S p)
    by (apply (ZdDeflRepA.dsk_invA_after ds X S p IV0 IM); clear - LW LP LH LB AW AP AH AB; lia).
  pose proof (srep_defA_at_after_nA za zf hdr m m' L HA pv z ds S p 0 _ X SA WM
                (ZdDeflRepA.zsrep_afterA ZdRepA.zmsg_defA za zf m m' pv S z inp outp resv _ (ds_strm X) ZS WM ZL EMA
                   TIR TOR ADR DTR) GX
                SC AR TL WA PA HDA PBA ESB EWB EPB EHB EBB
                ltac:(clear - LW AW; lia) ltac:(clear - LP AP; lia) ltac:(clear - LH AH; lia) ltac:(clear - LB AB; lia)
                RG SZ IV SH) as R.
  rewrite G0 in R. rewrite set_gzhead_sameW in R; [exact R|].
  change (ds_gzhead (ZdNormW.normw X)) with (ds_gzhead X). exact GX.
Qed.

End Srep.
