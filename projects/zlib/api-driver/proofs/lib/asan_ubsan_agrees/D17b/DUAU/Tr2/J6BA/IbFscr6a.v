(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                 (md5         ) with the patch list                           (5 patches). Numbers of the both frame in ibmem_fscr (472 -> 504; put's slot [296, 304) -> put's cell [328, 336); the saves 504 .. 600; the constant slots 16 .. 496) and the exact put cell. LEN's three slot lemmas are RE-STATED on the both frame's untracked slots 176, 264, 272 (the template's 344 / 336 are constant slots on the both frame): ibmem_f176, and the NEW names ibmem_f264, ibmem_f272; ibmem_f336 and ibmem_f344 have no both twin. The header's slot numbers are the template's and STALE. *)
(* ZIB_A, arm group LEN (g-residue,           ): IBMEM across a store into an untracked slot of inflateBack's frame on
   the dsl ASan image. LEN parks values in its own slots (FA + 344: s9 or &extra's shadow address; FA + 336 / 344: the
   shadow addresses of &offset / &length). IBMEM reads the frame only through ibframe (the save area and the tracked
   slots ib_fslots) and put's slot FA + 288, so a store to any other 8-byte slot below the save area keeps it. (The
   framework's ib_rd lists the whole frame but left's slot, so ibmem_agree cannot see this.) *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require StackA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbRt6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbMem6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Section Fscr.
  Variable v : ibcv.
  Hypothesis C : ibctx v.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation FA := (fa_of (bc_sp v)). Local Abbreviation S := (bc_S v).
  Local Abbreviation ZP := (bc_ZP v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NF := (bc_NF v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation NN := (bc_NN v).
  Local Abbreviation CSP := (bc_CSP v).
  Local Ltac zl := cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in *; lia.

  Lemma ibmem_fscr : forall (b : ibst) (I0 : Z) (M : word -> option byte) (o x : Z),
    (* zlib 1.4 (unit-d           ): off put's spill slot [FA + 296, FA + 304) (1.3.1: [FA + 288, FA + 296)) *)
    (* BOTH (b3): the slot area is 504 bytes; off put's cell [FA + 328, FA + 336) *)
    IBMEM v b I0 M -> 0 <= o -> o + 8 <= 504 -> (o + 8 <= 328 \/ 336 <= o) ->
    (forall o' c, In (o', c) (ib_fslots v) -> o' + 8 <= o \/ o + 8 <= o') ->
    IBMEM v b I0 (wbytes M (zw (FA + o)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros b I0 M o x HM Ho0 Ho1 Hop Hfree.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_ZP v C) as (CZ1 & CZ2 & CZ3).
    pose proof (bx_S v C) as (CS1 & CS2 & CS3). pose proof (bx_CP v C) as (CC1 & CC2 & CC3).
    pose proof (bx_W v C) as (CW1 & CW2 & CW3). pose proof (bx_INP v C) as (CI1 & CI2 & CI3).
    pose proof (bx_NIN v C) as (CN1 & CN2 & CN3 & CN4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_CSP v C) as (CC'1 & CC'2 & CC'3).
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & Am_P & Am_W & Am_I & Am_n & Am_lf & Am_df & Am_or
                               & Am_g & Am_v).
    pose proof (bx_d_fN v C) as DfN. pose proof (bx_d_fC v C) as DfC.
    pose proof (fa_of_bounds sp) as (Fa1 & Fa2).
    unfold IB_SAVE, IB_NFR, IB_CSTK in *.
    set (M' := wbytes M (zw (FA + o)) (Z_to_le_bytes 8 x)).
    assert (HA : agree_out [(FA + o, 8)] M M').
    { apply agree_out_wbytes; [apply agree_out_refl | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. cbn [in_franges]. rewrite length_Z_to_le_bytes in Hy. cbn in Hy. lia. }
    assert (HG : forall y : word, M y <> None -> M' y <> None) by (intros y Hy; apply wbytes_grows, Hy).
    (* a range of a region apart from the frame misses the store *)
    assert (DjR : forall a n, (forall y, a <= y < a + n -> ~ (FA <= y < sp)) -> disj_franges [(FA + o, 8)] a n).
    { intros a n H y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. exact (H y Hy ltac:(lia)). }
    assert (DjS : forall a n, S <= a -> a + n <= S + 7176 -> disj_franges [(FA + o, 8)] a n)
      by (intros a n H1 H2; apply DjR; intros y Hy; exact (proj1 (proj2 (bx_d_sS v C y ltac:(lia))))).
    assert (DjC : forall a n, CP <= a -> a + n <= CP + 48 -> disj_franges [(FA + o, 8)] a n)
      by (intros a n H1 H2; apply DjR; intros y Hy; exact (proj1 (proj2 (bx_d_sC v C y ltac:(lia))))).
    assert (DjW : forall a n, W <= a -> a + n <= W + WN -> disj_franges [(FA + o, 8)] a n)
      by (intros a n H1 H2; apply DjR; intros y Hy; exact (proj1 (proj2 (bx_d_sW v C y ltac:(lia))))).
    assert (DjZ : forall a n, ZP <= a -> a + n <= ZP + 112 -> disj_franges [(FA + o, 8)] a n)
      by (intros a n H1 H2; apply DjR; intros y Hy; exact (proj1 (proj2 (bx_d_sZ v C y ltac:(lia))))).
    assert (DjI : forall a n, INP <= a -> a + n <= INP + INN -> disj_franges [(FA + o, 8)] a n)
      by (intros a n H1 H2; apply DjR; intros y Hy; exact (proj1 (proj2 (bx_d_sI v C y ltac:(lia))))).
    assert (DjN : forall a n, NIN <= a -> a + n <= NIN + NN -> disj_franges [(FA + o, 8)] a n)
      by (intros a n H1 H2; apply DjR; intros y Hy; exact (proj1 (proj2 (bx_d_sN v C y ltac:(lia))))).
    assert (DjL : forall a n, 0 <= a -> a + n <= AddrAU.img_hi -> disj_franges [(FA + o, 8)] a n)
      by (intros a n H1 H2 y Hy Hin; cbn [in_franges] in Hin; lia).
    assert (DjSh : forall P len, amem_rng P len -> 0 < len ->
                   disj_franges [(FA + o, 8)] (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len AmP HL y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
      exact (no_shadow_in FA (sp - FA) P len y Am_F AmP HL ltac:(lia) Hy). }
    destruct HM as [bm_rod0 bm_mode0 bm_last0 bm_wsize0 bm_whave0 bm_window0 bm_win0 bm_in0 bm_next0 bm_put0 bm_inrng0
                    bm_ctx0 bm_inp0 bm_zs0 bm_tabs0 bm_fr0 bm_sh0 bm_map_f0 bm_map_N0 bm_map_Z0 bm_map_S0 bm_map_W0
                    bm_map_C0 bm_map_cs0 bm_arrs0 bm_rt0 bm_inv0 bm_awin0].
    constructor.
    - intros y Hy. rewrite (HA y); [exact (bm_rod0 y Hy)|]. cbn [in_franges]. unfold RODA_LO, RODA_HI in Hy. lia.
    - eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact bm_mode0].
    - eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact bm_last0].
    - eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact bm_wsize0].
    - eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact bm_whave0].
    - eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact bm_window0].
    - eapply cells_agree_out; [exact HA | apply DjW; lia | lia | lia | lia | exact bm_win0].
    - destruct bm_inrng0 as (Hh0 & [Hr | [Hr | Hr]]).
      + intros i Hi. rewrite Hr in Hi. lia.
      + eapply cells_agree_out; [exact HA | apply DjN; lia | lia | lia | lia | exact bm_in0].
      + eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact bm_in0].
    - eapply cell_agree_out; [exact HA | apply DjR; intros y Hy; lia | lia | zl | exact bm_next0].
    - (* zlib 1.4 (unit-d           ): IBMEM keeps only SOME value in put's spill slot FA + 296 *)
      (* BOTH (b3): put's frame cell FA + 328 is exact *)
      eapply cell_agree_out; [exact HA | intros y Hy Hin; cbn [in_franges] in Hin; zl | lia | zl | exact bm_put0].
    - exact bm_inrng0.
    - destruct bm_ctx0 as (C0 & C8 & C12 & C16 & C24 & C32 & C40).
      split; [eapply cell_agree_out; [exact HA | apply DjC; zl | lia | zl | exact C0]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; zl | lia | zl | exact C8]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; zl | lia | zl | exact C12]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; zl | lia | zl | exact C16]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; zl | lia | zl | exact C24]|].
      split; [eapply cell_agree_out; [exact HA | apply DjC; zl | lia | zl | exact C32]|].
      eapply cell_agree_out; [exact HA | apply DjC; zl | lia | zl | exact C40].
    - intros Hs. destruct (bm_inp0 Hs) as (Hz & Hc). split; [exact Hz|].
      eapply cells_agree_out; [exact HA | apply DjI; lia | lia | lia | lia | exact Hc].
    - destruct bm_zs0 as ((ma & Cm) & C56). split; [exists ma|].
      + eapply cell_agree_out; [exact HA | apply DjZ; zl | lia | zl | exact Cm].
      + eapply cell_agree_out; [exact HA | apply DjZ; zl | lia | zl | exact C56].
    - intros Hm. destruct (bm_tabs0 Hm) as (T1 & T2 & T3 & T4 & T5).
      split; [eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact T1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact T2]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact T3]|].
      split; [eapply cell_agree_out; [exact HA | apply DjS; zl | lia | zl | exact T4]|].
      intros o' Ho'. eapply cells_agree_out; [exact HA | apply DjS; lia | lia | lia | lia | exact (T5 o' Ho')].
    - destruct bm_fr0 as (Fsv & Fsl). split.
      + intros r o' Hin. pose proof (Fsv r o' Hin) as Fq.
        assert (Ho' : 504 <= o' <= 600).
        { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as _ <-; lia|]). contradiction. }
        unfold IB_SAVE in *.
        eapply cell_agree_out; [exact HA | intros y Hy Hin'; cbn [in_franges] in Hin'; zl | lia | zl | exact Fq].
      + intros o' c Hin. pose proof (Fsl o' c Hin) as Fq. pose proof (Hfree o' c Hin) as Hf.
        assert (Ho' : 16 <= o' <= 496).  (* zlib 1.4: ib_fslots has slot 8 (1.3.1: from 16) *)
        { clear - Hin. cbn in Hin. repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction. }
        eapply cell_agree_out; [exact HA | intros y Hy Hin'; cbn [in_franges] in Hin'; zl | lia | zl | exact Fq].
    - destruct bm_sh0 as (G1 & G2 & Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & N1 & Stk).
      unfold ibshadow.
      split; [eapply cell_agree_out; [exact HA | apply DjL; unfold A_SHGOT; lia | unfold A_SHGOT; lia
                                     | unfold A_SHGOT; zl | exact G1]|].
      split; [eapply cell_agree_out; [exact HA | apply DjL; unfold A_SHVAR; lia | unfold A_SHVAR; lia
                                     | unfold A_SHVAR; zl | exact G2]|].
      split; [eapply shz0_agree; [exact HA | apply DjSh; [exact Am_S | lia] | exact Z1]|].
      split; [eapply shz0_agree; [exact HA | apply DjSh; [exact Am_Z | lia] | exact Z2]|].
      split; [eapply shz0_agree; [exact HA | apply DjSh; [exact Am_P | lia] | exact Z3]|].
      split; [eapply shz_agree; [lia | lia | exact HA | apply DjSh; [exact Am_W | lia] | exact Z4]|].
      split; [intros Hi; eapply shz_agree; [lia | lia | exact HA | apply DjSh; [exact Am_I | lia] | exact (Z5 Hi)]|].
      split; [intros Hi; eapply shz_agree; [lia | lia | exact HA | apply DjSh; [exact Am_n | lia] | exact (Z6 Hi)]|].
      split; [eapply shz0_agree; [exact HA | apply DjSh; [exact Am_lf | lia] | exact Z7]|].
      split; [eapply shz0_agree; [exact HA | apply DjSh; [exact Am_df | lia] | exact Z8]|].
      split; [eapply shz_agree; [unfold IB_ORDER; lia | lia | exact HA | apply DjSh; [exact Am_or | lia] | exact Z9]|].
      split.
      + pose proof (shadow_of_range (NF + 32) ltac:(lia)) as Hr. unfold SHB in Hr.
        eapply cell_agree_out; [exact HA | | lia | zl | exact N1].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]]. cbn in Hy.
        apply (shadow_apart NF 64 FA (sp - FA) (NF + 32) Am_N Am_F ltac:(lia)). lia.
      + eapply stk_shz0_agree; [exact HA | | exact Stk].
        intros y Hy Hin. cbn [in_franges] in Hin. destruct Hin as [Hin|[]].
        apply (no_shadow_in FA (sp - FA) (CSP - 16384) 16384 y Am_F Am_C ltac:(lia)); [lia | exact Hy].
    - intros y Hy. apply HG, bm_map_f0, Hy.
    - intros y Hy. apply HG, bm_map_N0, Hy.
    - intros y Hy. apply HG, bm_map_Z0, Hy.
    - intros y Hy. apply HG, bm_map_S0, Hy.
    - intros y Hy. apply HG, bm_map_W0, Hy.
    - intros y Hy. apply HG, bm_map_C0, Hy.
    - intros y Hy. apply HG, bm_map_cs0, Hy.
    - apply (ibarrs_agree v [(FA + o, 8)] _ M M'); [lia | lia | exact HA | apply DjS; lia | apply DjS; lia | exact bm_arrs0].
    - eapply rt_cellsA_agree; [exact HA | apply DjL; lia | exact bm_rt0].
    - apply mem_inv_wbytes; [exact bm_inv0 | lia | rewrite length_Z_to_le_bytes; lia |].
      intros y Hy. rewrite length_Z_to_le_bytes in Hy. apply bm_map_f0. cbn in Hy. lia.
    - destruct bm_awin0 as (A1 & A2 & A3).
      split; [exact (asan_win_grow M M' _ _ HG A1)|].
      split; [intros Hi; exact (asan_win_grow M M' _ _ HG (A2 Hi)) | intros Hi; exact (asan_win_grow M M' _ _ HG (A3 Hi))].
  Qed.

  (* BOTH (b3): LEN's three untracked slots on the both frame: 176 (B:L124043), 264 (B:L124279), 272
     (B:L124262). The template's 336 / 344 are constant slots here (ib_fslots) *)
  Lemma ibmem_f176 : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (x : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 176)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros b I0 M x HM. apply ibmem_fscr; [exact HM | lia | lia | lia |].
    intros o' c Hin. unfold ib_fslots in Hin. cbn in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction.
  Qed.
  Lemma ibmem_f264 : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (x : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 264)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros b I0 M x HM. apply ibmem_fscr; [exact HM | lia | lia | lia |].
    intros o' c Hin. unfold ib_fslots in Hin. cbn in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction.
  Qed.
  Lemma ibmem_f272 : forall (b : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.ibst) (I0 : Z) (M : word -> option byte) (x : Z),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbCtx6a.IBMEM v b I0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 272)) (Z_to_le_bytes 8 x)).
  Proof using C.
    intros b I0 M x HM. apply ibmem_fscr; [exact HM | lia | lia | lia |].
    intros o' c Hin. unfold ib_fslots in Hin. cbn in Hin.
    repeat (destruct Hin as [Hin|Hin]; [injection Hin as <- _; lia|]). contradiction.
  Qed.
End Fscr.
End FXG.
