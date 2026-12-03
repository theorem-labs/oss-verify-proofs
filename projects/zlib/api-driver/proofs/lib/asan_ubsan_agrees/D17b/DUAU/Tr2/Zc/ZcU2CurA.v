(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2CurA.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2CurA.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): none (the tools' output as is).
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                   (md5         ) with the patch list                             (0 patches). A MECHANICAL twin: no patch; only the Require rules and the whole-image constants. Every statement is the template's, word for word. *)
(* unit-d            (ZC on ASan, W5 loop kit 1): the inflate stream's representation across the cursor stores, at any
   hook kind. pc-inflate's ZiRepLawsA.srep_infA_cur_frame is the law at the dsl's hooks (HKA_FA, header 32);
   uncompress2's stream carries zcalloc's hooks (ZcHkStmtA.HKA_ZC, header 0). The proof is that law's, with the block
   footprint lemma restated at any header >= 0. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ArmStmtA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.   (* LAST *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation mem := (word -> option byte).
Module ZL := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.

(** where the representation reads, at any header >= 0 (ZiRepLawsA.isk_blocksA_fp at header 32) *)
Lemma isk_blocksA_fpH : forall hdr L s st S W, 0 <= hdr -> isk_blocksA hdr L s S W ->
  is_self_blk s = is_self_blk st -> is_window_blk s = is_window_blk st ->
  (forall a, S <= a < S + IS_SIZE_A -> fp_blksA L (inf_blksA st) a)
  /\ (W <> 0 -> forall a, W <= a < W + arr_len (is_window s) -> fp_blksA L (inf_blksA st) a).
Proof.
  intros hdr L s st S W H0 [(blk & HL & ES & RS) OW] E1 E2. split.
  - intros a Ha. exists (is_self_blk st), blk. split; [left; reflexivity|]. rewrite <- E1. split; [exact HL|].
    unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.
  - intros NW a Ha. unfold ZRepA.ogrant_atA in OW. destruct (is_window_blk s) as [b|] eqn:EW; [| exfalso; exact (NW OW)].
    destruct OW as (blk' & HL' & EW' & RW). exists b, blk'. split.
    + unfold inf_blksA. right. rewrite <- E2. cbn. left. reflexivity.
    + split; [exact HL'|]. unfold ArmStmtA.ab3_addr, ArmStmtA.ab3_size. lia.
Qed.

(** srep_infA_hz across a change that keeps the z_stream's non-cursor bytes, the state's blocks and their shadow, with
    the four cursors words after it (ZiRepLawsA.srep_infA_cur_frame at any hook kind) *)
Theorem srep_infA_hz_curA : forall za zf hdr (m m' : mem) L HA pv z st, 0 <= hdr ->
  srep_infA_hz za zf hdr m L HA pv z st ->
  keepsA m m' (fun a => (fp_strmA pv a /\ ~ cur_ivlA pv a) \/ fp_blksA L (inf_blksA st) a
                        \/ (exists a', (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') /\ a = shadow_of a')) ->
  (exists ni ai no ao : word, zs_curwA m' pv ni ai no ao) ->
  srep_infA_hz za zf hdr m' L HA pv z st.
Proof.
  intros za zf hdr m m' L HA pv z st H0 (s & SQ & S & W & h & AT) AG (ni' & ai' & no' & ao' & CUR').
  destruct (ZL.SEQr_ids _ _ SQ) as (E1 & E2 & E3).
  pose proof AT as (ZS & GZ & SC & LE & WK & CO & WI & RG & BL & WR & AP & IV & SH).
  destruct (isk_blocksA_fpH hdr L s st S W H0 BL E1 E2) as [FS FW].
  pose proof IV as (S16 & SH0 & SH1 & SAM & PH0 & PAM & WEQ & WIV & _).
  pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & P256).
  assert (KN : forall x, pv <= x < pv + 112 -> ~ cur_ivlA pv x -> m' (Mem.wa x) = m (Mem.wa x)).
  { intros x Hx N. apply (proj1 (AG x ltac:(lia) ltac:(left; split; [unfold fp_strmA; lia| exact N]))). }
  assert (KB : forall a, 0 <= a < 2^64 -> fp_blksA L (inf_blksA st) a -> m' (Mem.wa a) = m (Mem.wa a)).
  { intros a Ha R. apply (proj1 (AG a Ha ltac:(right; left; exact R))). }
  assert (KX : forall a', 0 <= a' < 2^64 -> (fp_strmA pv a' \/ fp_blksA L (inf_blksA st) a') ->
                 m' (Mem.wa (shadow_of a')) = m (Mem.wa (shadow_of a'))).
  { intros a' Ha R.
    apply (proj1 (AG (shadow_of a') (ZL.shadow_of_range a' Ha)
                     ltac:(right; right; exists a'; split; [exact R| reflexivity]))). }
  assert (AS : ZL.agree_on m m' S (S + IS_SIZE_A)).
  { intros x Hx. unfold IS_SIZE_A, ISLayout.isl_SIZE in *. apply KB; [lia| apply FS; exact Hx]. }
  assert (AW : W <> 0 -> ZL.agree_on m m' W (W + arr_len (is_window s))).
  { intros NW x Hx. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM). apply KB; [lia| apply (FW NW); exact Hx]. }
  exists s. split; [exact SQ|]. exists S, W, h.
  unfold IS_SIZE_A, ISLayout.isl_SIZE in *.
  split; [exact (ZL.zsrepA_keep_cur _ _ _ m m' pv S z ni' ai' no' ao' ZS KN CUR')|].
  split; [exact GZ|].
  split; [unfold ISLayout.isl_scalars in *; eapply ZL.fields_keepK;
          [exact SC| exact ISLayout.isl_layout_within| lia| unfold ISLayout.isl_SIZE; lia| exact AS]|].
  split; [eapply ZL.cells_keepK; [lia| lia| cbn; lia| eapply ZL.agree_on_sub; [exact AS| lia| lia]| exact LE]|].
  split; [eapply ZL.cells_keepK; [lia| lia| cbn; lia| eapply ZL.agree_on_sub; [exact AS| lia| lia]| exact WK]|].
  split; [eapply ZL.cells_keepK; [lia| lia| cbn; lia| eapply ZL.agree_on_sub; [exact AS| lia| lia]| exact CO]|].
  split.
  { intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
    eapply ZL.cells_keepK; [lia| lia| cbn; lia| | exact (WI NW)]. replace (W + 1 * arr_len (is_window s)) with
      (W + arr_len (is_window s)) by lia. exact (AW NW). }
  split; [exact RG|]. split; [exact BL|].
  split.
  { destruct WR as (WS & WW & WP). split; [eapply ZL.wr_at_keepK; [exact WS| exact AS]|].
    split; [intros NW; eapply ZL.wr_at_keepK; [exact (WW NW)| exact (AW NW)]
           | exact (ZL.wr_at_strm_cur m m' pv _ _ _ _ WP KN CUR')]. }
  split; [exact AP|]. split; [exact IV|].
  destruct SH as (SZ & SS & SW).
  split; [eapply ZL.shz0_keepK; [lia| exact P8| lia| exact SZ| intros a Ha; apply KX; [lia| left; unfold fp_strmA; lia]]|].
  split; [eapply ZL.shz0_keepK; [lia| clear - S16; Z.div_mod_to_equations; lia| unfold IS_SIZE_A, ISLayout.isl_SIZE; lia
                                | exact SS| intros a Ha; unfold IS_SIZE_A, ISLayout.isl_SIZE in Ha; apply KX;
                                  [lia| right; apply FS; exact Ha]]|].
  intros NW. destruct (WIV NW) as (WB & WL & W16 & WH & WT & WAM).
  eapply ZL.shz_keepK; [lia| clear - W16; Z.div_mod_to_equations; lia| rewrite WL; apply Z.pow_pos_nonneg; lia
                       | exact (SW NW)| intros a Ha; apply KX; [lia| right; apply (FW NW); exact Ha]].
Qed.
