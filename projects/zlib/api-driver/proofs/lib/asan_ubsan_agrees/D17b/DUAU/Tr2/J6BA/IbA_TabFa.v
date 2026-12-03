(*            (shared C5               , rules                ):                               ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                  (md5         ) with the patch list                               (6 patches). Numbers of the both frame: 472 -> 504 (the slot area), put's slot [296, 304) -> put's CELL [328, 336), the saves 472 .. 568 -> 504 .. 600, the constant slots 8 .. 464 -> 16 .. 496; and the proof's put site: the both IBMEM.bm_put is an exact cell, carried across the store as it is. The statements differ from the template's by these numbers only. The header's words on frame 8, 72, 80, 176, 336, 344 and slot 288 are the template's and STALE. *)
(* ZIB_A, arm group TABLE (       ,           ): IBMEM across a store into one of the arm's temporary frame slots
   (TABLE writes frame 8, 72, 80, 176, 336, 344: shadow addresses and s9's save). IBMEM reads the frame only at the
   saved registers (sp - 576 + 472 .. sp), the CONST slots (ib_fslots) and put's slot 288, so a store in [FA, FA + 472)
   that misses those keeps it. The proof is IbMem6a.ibmem_gen3's, field by field, with every range IBMEM reads but the
   frame apart from the store (ib_rd_nofr). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Ftmp.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NN := (bc_NN v). Local Abbreviation NF := (bc_NF v).
  Local Abbreviation FA := (fa_of (bc_sp v)).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  (* ib_rd without its frame disjunct (False keeps the others in their places) *)
  Definition ib_rd_nofr (a n : Z) : Prop :=
    False \/ (NF + 32 <= a /\ a + n <= NF + 40)
    \/ (ZP <= a /\ a + n <= ZP + 112)
    \/ (S <= a /\ a + n <= S + 7176) \/ (CP <= a /\ a + n <= CP + 48) \/ (W <= a /\ a + n <= W + WN)
    \/ (INP <= a /\ a + n <= INP + INN) \/ (NIN <= a /\ a + n <= NIN + NN)
    \/ (0 <= a /\ a + n <= AddrAU.img_hi) \/ (a = A_SHGOT /\ n = 8) \/ (a = A_SHVAR /\ n = 8)
    \/ (exists P len, In (P, len) (ib_shz_rngs v) /\ 0 < len /\ a = shadow_of P /\ n = Z.of_nat (nshz P len))
    \/ (a = shadow_of (NF + 32) /\ n = 1).

  Lemma ib_rd_nofr_ftmp : forall o k, 0 <= o -> o + k <= 504 ->
    forall a n, ib_rd_nofr a n -> disj_franges [(FA + o, k)] a n.
  Proof.
    intros o k Ho Hk.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1, Fa2.
    unfold IB_NFR, IB_SAVE in *.
    intros a n Hrd x Hx Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
    destruct Hrd as [[]|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|[H|H]]]]]]]]]]]].
    + pose proof (bx_d_fN v C). unfold IB_NFR in *. lia.
    + exact (proj1 (proj2 (bx_d_sZ v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sS v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sC v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sW v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sI v C x ltac:(lia))) ltac:(lia)).
    + exact (proj1 (proj2 (bx_d_sN v C x ltac:(lia))) ltac:(lia)).
    + lia.
    + destruct H as [-> ->]. unfold A_SHGOT in *. lia.
    + destruct H as [-> ->]. unfold A_SHVAR in *. lia.
    + destruct H as (P & len & HinP & HL & -> & ->).
      assert (AmP : amem_rng P len).
      { unfold ib_shz_rngs in HinP. cbn in HinP.
        repeat (destruct HinP as [HinP|HinP]; [injection HinP as <- <-; assumption|]). contradiction. }
      exact (no_shadow_in FA (sp - FA) P len x Am_F AmP HL ltac:(lia) Hx).
    + destruct H as [-> ->].
      apply (shadow_apart (bc_NF v) 64 FA (sp - FA) (bc_NF v + 32) Am_N Am_F ltac:(lia)). lia.
  Qed.

  (** a store into a temporary frame slot keeps IBMEM *)
  Lemma ibmem_ftmp : forall (b : ibst) (I0 : Z) (M : word -> option byte) (o : Z) (bs : list byte),
    IBMEM v b I0 M -> 0 <= o -> o + Z.of_nat (length bs) <= 504 ->
    (* zlib 1.4 (unit-d           ): off put's spill slot [FA + 296, FA + 304) (1.3.1: [FA + 288, FA + 296)) *)
    (* BOTH (b3): off put's cell [FA + 328, FA + 336) *)
    (o + Z.of_nat (length bs) <= 328 \/ 336 <= o) ->
    (forall o' c, In (o', c) (ib_fslots v) -> o + Z.of_nat (length bs) <= o' \/ o' + 8 <= o) ->
    IBMEM v b I0 (wbytes M (zw (FA + o)) bs).
  Proof.
    intros b I0 M o bs HM Ho Hk Hput Hfs.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & _). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_am v C) as (Am_C & Am_F & _).
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    set (F := [(FA + o, Z.of_nat (length bs))]).
    set (M' := wbytes M (zw (FA + o)) bs).
    assert (HA : agree_out F M M').
    { apply agree_out_wbytes; [apply agree_out_refl | unfold IB_SAVE in *; lia | unfold IB_SAVE in *; lia |].
      intros y Hy. unfold F. cbn [in_franges]. lia. }
    assert (HG : forall x : word, M x <> None -> M' x <> None) by (intros x Hx; apply wbytes_grows, Hx).
    pose proof (ib_rd_nofr_ftmp o (Z.of_nat (length bs)) Ho Hk) as DJ. fold F in DJ.
    pose proof (sf_agree v _ M M' F C (ibmem_sf v _ _ _ HM) HA
                  ltac:(intros a n [H|H]; apply DJ; [do 3 right; left; exact H | do 5 right; left; exact H])) as SF.
    destruct SF as (Smode & Slast & Sws & Swh & Swp & Swin & Stabs & Sarrs).
    destruct HM as [bm_rod0 bm_mode0 bm_last0 bm_wsize0 bm_whave0 bm_window0 bm_win0 bm_in0 bm_next0 bm_put0 bm_inrng0
                    bm_ctx0 bm_inp0 bm_zs0 bm_tabs0 bm_fr0 bm_sh0 bm_map_f0 bm_map_N0 bm_map_Z0 bm_map_S0 bm_map_W0
                    bm_map_C0 bm_map_cs0 bm_arrs0 bm_rt0 bm_inv0 bm_awin0].
    unfold IB_SAVE, IB_NFR, IB_LENFIX, IB_DISTFIX, IB_ORDER, RODA_LO, RODA_HI in *.
    constructor.
    - (* rod *) intros x Hx. rewrite (HA x); [exact (bm_rod0 x Hx)|].
      apply (DJ (bv_unsigned x) 1); [do 8 right; left; unfold RODA_LO, RODA_HI in Hx; lia | lia].
    - exact Smode.
    - exact Slast.
    - exact Sws.
    - exact Swh.
    - exact Swp.
    - exact Swin.
    - destruct bm_inrng0 as (Hh0 & [Hr | [Hr | Hr]]).
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | apply DJ; do 7 right; left; lia | lia | lia | lia | exact bm_in0].
      + eapply cells_agree_out; [exact HA | apply DJ; do 6 right; left; lia | lia | lia | lia | exact bm_in0].
    - eapply cell_agree_out; [exact HA | apply DJ; right; left; zl | lia | zl | exact bm_next0].
    - (* zlib 1.4 (unit-d           ): IBMEM keeps only SOME value in put's spill slot FA + 296 *)
      (* BOTH (b3): put's frame cell FA + 328 is exact *)
      eapply cell_agree_out; [exact HA | | lia | zl | exact bm_put0].
      intros y Hy Hin. unfold F in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn in Hy. lia.
    - exact bm_inrng0.
    - destruct bm_ctx0 as (C0 & C8 & C12 & C16 & C24 & C32 & C40).
      repeat split; (eapply cell_agree_out; [exact HA | apply DJ; do 4 right; left; zl | lia | zl | eassumption]).
    - intros Hs. destruct (bm_inp0 Hs) as (Hz & Hc). split; [exact Hz|].
      eapply cells_agree_out; [exact HA | apply DJ; do 6 right; left; lia | lia | lia | lia | exact Hc].
    - destruct bm_zs0 as ((ma & C48) & C56). split; [exists ma|];
        (eapply cell_agree_out; [exact HA | apply DJ; do 2 right; left; zl | lia | zl | eassumption]).
    - exact Stabs.
    - destruct bm_fr0 as (Fsv & Fsl). unfold IB_SAVE in *. split.
      + intros r o' Hin. pose proof (Fsv r o' Hin) as Fq.
        assert (Ho' : 504 <= o' <= 600).
        { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as _ <-; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | | unfold IB_SAVE; zl | unfold IB_SAVE; zl | exact Fq].
        intros y Hy Hin'. unfold F in Hin'. cbn [in_franges] in Hin'. destruct Hin' as [Hin'|[]]. unfold IB_SAVE in Hy. cbn in Hy. lia.
      + intros o' c Hin. pose proof (Fsl o' c Hin) as Fq. pose proof (Hfs o' c Hin) as Hd.
        assert (Ho' : 16 <= o' <= 496).  (* zlib 1.4: ib_fslots has slot 8 (1.3.1: from 16) *)
        { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | | zl | zl | exact Fq].
        intros y Hy Hin'. unfold F in Hin'. cbn [in_franges] in Hin'. destruct Hin' as [Hin'|[]]. cbn in Hy. lia.
    - destruct bm_sh0 as (G1 & G2 & Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & N1 & Stk).
      assert (DJS : forall P len, In (P, len) (ib_shz_rngs v) /\ 0 < len ->
                      disj_franges F (shadow_of P) (Z.of_nat (nshz P len))).
      { intros P len [Hin Hl]. apply DJ. do 11 right; left.
        exists P, len. split; [exact Hin | split; [exact Hl | split; reflexivity]]. }
      unfold ibshadow.
      split; [eapply cell_agree_out; [exact HA | apply DJ; do 9 right; left; split; reflexivity | unfold A_SHGOT; lia
                                     | unfold A_SHGOT; zl | exact G1]|].
      split; [eapply cell_agree_out; [exact HA | apply DJ; do 10 right; left; split; reflexivity | unfold A_SHVAR; lia
                                     | unfold A_SHVAR; zl | exact G2]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z1]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z2]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z3]|].
      split; [eapply shz_agree; [lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z4]|].
      split; [intros Hi; eapply shz_agree; [lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact (Z5 Hi)]|].
      split; [intros Hi; eapply shz_agree; [lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact (Z6 Hi)]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z7]|].
      split; [eapply shz0_agree; [exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z8]|].
      split; [eapply shz_agree; [unfold IB_ORDER; lia | lia | exact HA | apply DJS; split; [cbn; tauto | lia] | exact Z9]|].
      split.
      + pose proof (shadow_of_range (NF + 32) ltac:(lia)) as Hr. unfold SHB in Hr.
        eapply cell_agree_out; [exact HA | apply DJ; do 12 right; split; reflexivity | lia | zl | exact N1].
      + eapply stk_shz0_agree; [exact HA | | exact Stk].
        intros y Hy Hin. unfold F in Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        apply (no_shadow_in FA (sp - FA) (bc_CSP v - IB_CSTK) IB_CSTK y Am_F Am_C ltac:(unfold IB_CSTK; lia));
          [lia | exact Hy].
    - intros x Hx. apply HG, bm_map_f0, Hx.
    - intros x Hx. apply HG, bm_map_N0, Hx.
    - intros x Hx. apply HG, bm_map_Z0, Hx.
    - intros x Hx. apply HG, bm_map_S0, Hx.
    - intros x Hx. apply HG, bm_map_W0, Hx.
    - intros x Hx. apply HG, bm_map_C0, Hx.
    - intros x Hx. apply HG, bm_map_cs0, Hx.
    - exact Sarrs.
    - eapply rt_cellsA_agree; [exact HA | apply DJ; do 8 right; left; lia | exact bm_rt0].
    - apply mem_inv_wbytes; [exact bm_inv0 | lia | lia |].
      intros y Hy. apply bm_map_f0. lia.
    - destruct bm_awin0 as (A1 & A2 & A3).
      split; [exact (asan_win_grow M M' _ _ HG A1)|].
      split; [intros Hi; exact (asan_win_grow M M' _ _ HG (A2 Hi)) | intros Hi; exact (asan_win_grow M M' _ _ HG (A3 Hi))].
  Qed.
End Ftmp.
End FXG.

(* the store misses every CONST slot: a finite check over ib_fslots *)
Ltac tb_nfs := intros ? ? Hin_; rewrite ?length_Z_to_le_bytes; unfold ib_fslots in Hin_; cbn [In] in Hin_;
  repeat (destruct Hin_ as [Hin_|Hin_]; [injection Hin_ as <- _; cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia|]);
  contradiction.
