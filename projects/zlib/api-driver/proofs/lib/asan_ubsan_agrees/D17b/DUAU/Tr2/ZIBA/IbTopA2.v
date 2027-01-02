(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*     (          P1,                  ): the shadow offsets of the static table range (11-15 literals 19032 / 19076) named
   as addr! (AddrAU.d_inflate_table__lbase / 8) and the range end / 8,          's ASan r2 forms. *)
(*     (          P1,               ): the 11-15 decimal address literals named in          's ASan r2 forms (AddrAU names;
   addr! = Lib.AddrEval, the value as a literal): image range img_lo / img_hi, A_SHGOT / A_SHVAR, img_hi / 8, the order table
   d_inflateBack__order; values (u16 bounds, loop bounds, FAKESZ / 8) are kept. *)
(* RETARGET (          P1, claim                         ): retarget_r5 REVIEW literals named by hand: inflate_table's
   static tables lbase / lext / dbase / dext (11-15 AddrA d_inflate_table__* l.2447-2450) -> AddrAU.d_inflate_table__*
   (     AddrAU l.2428-2431); the table range end dext + 0x40 -> (AddrAU.d_inflate_table__dext + 0x40) (same 0x60 spacing
   and 352-byte range on both images). *)
(* BOTH-image text Both/ZIBA/IbTopA2.v (unit-d (               ),           ; OWNERS: unit-d): the both port of
   ZIBA/IbTopA2.v. What changes: the Require lines and paths (Both); the image end          (ASan         ); the
   inftrees tables' shadow at AddrAU.d_inflate_table__lbase .. (AddrAU.d_inflate_table__dext + 0x40) (both ItRec6a's im_tlb .. im_tde; ASan         .. AddrAU.d_inflate_table__dbase); the
   frame's write in ib_ent6 is FA .. FA + 504 (both IbEntA4c; ASan 472). No statement changes. The template's
   comments below describe the ASan image. *)
(* reloc14 a19c6ef34f5da09c43e69b5316a781cf *)
(*            (ZIB_A, the top's                 -10-31): what the top hands IbLoopA and TABLE besides the walk's context:
   the client ranges of ib_mframe's writes over the heap list with `next`'s frame (HCL, for HPA_mf and TABLE), TABLE's
   call constants (ItRec6a.itb_cst), and the heap record HPA at the dispatch head from IbE3dA's at the malloc return
   (the entry's six writes are client ranges and miss inftrees.c's table shadows). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import ItRec6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Callee6ia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_TabBra.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbTopA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZIBA Require Import IbEntA4c.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Section Top2.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).

  (** the three ways a range is a client range of the heap interface *)
  Lemma ac_app : forall LB SP A n, SP <= A -> A + n <= 2 ^ 47 -> AMalloc_iface.aclient_range CI LB SP A n.
  Proof using. intros LB SP A n H1 H2. left. left. split; assumption. Qed.
  Lemma ac_fake : forall LB SP c F N A n, In (ABase.mkABlock (ABase.ABFake c) F N) LB -> F <= A -> A + n <= F + N ->
    AMalloc_iface.aclient_range CI LB SP A n.
  Proof using. intros LB SP c F N A n Hb H1 H2. left. right. right. exists c, F, N. split; [exact Hb | lia]. Qed.
  Lemma ac_blk : forall LB SP b A n, In b LB -> ABase.ab_addr b <= A -> A + n <= ABase.ab_addr b + ABase.ab_size b ->
    AMalloc_iface.aclient_range CI LB SP A n.
  Proof using. intros LB SP b A n Hb H1 H2. right. left. exists b. split; [exact Hb | lia]. Qed.
  (* a shadow range is a client range when the range it shadows is an application range at ATOP *)
  Lemma ac_shadow : forall LB SP P n, 0 <= P -> P mod 8 = 0 -> n mod 8 = 0 ->
    AMalloc_iface.aclient_app_range CI LB ATOP P n -> AMalloc_iface.aclient_range CI LB SP (shadow_of P) (n / 8).
  Proof using.
    intros LB SP P n H0 H8 Hn H. right. right.
    replace (8 * (shadow_of P - AsanEmbed.ASHOFF)) with P.
    - replace (8 * (n / 8)) with n by (Z.div_mod_to_equations; lia). exact H.
    - unfold shadow_of, SHB, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia.
  Qed.

  (** ib_mframe's writes are client ranges over the heap list with `next`'s frame *)
  Lemma hcl_of : forall (v : ibcv) (LBk : list ABase.ablock) bS bZ bC bW,
    ibctx v -> bc_CSP v = fa_of (bc_sp v) -> ATOP + 4096 + 16384 <= fa_of (bc_sp v) ->
    In bS LBk -> ABase.ab_addr bS <= bc_S v -> bc_S v + 7176 <= ABase.ab_addr bS + ABase.ab_size bS ->
    In bZ LBk -> ABase.ab_addr bZ <= bc_ZP v -> bc_ZP v + 112 <= ABase.ab_addr bZ + ABase.ab_size bZ ->
    In bC LBk -> ABase.ab_addr bC <= bc_CP v -> bc_CP v + 48 <= ABase.ab_addr bC + ABase.ab_size bC ->
    In bW LBk -> ABase.ab_addr bW <= bc_W v -> bc_W v + bc_WN v <= ABase.ab_addr bW + ABase.ab_size bW ->
    Forall (fun iv => AMalloc_iface.aclient_range CI (FKBo 0 (bc_NF v) :: LBk) (ATOP + 4096) (fst iv) (snd iv - fst iv))
           (ib_mf_ivls v).
  Proof using.
    intros v LBk bS bZ bC bW C CSPe HF IS S1 S2 IZ Z1 Z2 IC C1 C2 IW W1 W2.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1.
    unfold ib_mf_ivls. rewrite CSPe. unfold IB_CSTK.
    apply Forall_forall. intros iv Hiv. cbn [In] in Hiv.
    destruct Hiv as [<- | Hiv]; [| destruct Hiv as [<- | Hiv]]; [| | destruct Hiv as [<- | Hiv]];
      [| | | destruct Hiv as [<- | Hiv]]; [| | | | destruct Hiv as [<- | Hiv]]; [| | | | | destruct Hiv as [<- | Hiv]];
      [| | | | | | destruct Hiv as [<- | Hiv]]; [| | | | | | | destruct Hiv as [<- | Hiv]];
      [| | | | | | | | destruct Hiv as [<- | []]]; cbn [fst snd].
    - apply ac_app; lia.
    - apply (ac_fake _ _ 0 (bc_NF v) (AFake_iface.fk_fsize 0)); [left; reflexivity | lia | ].
      unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
    - apply ac_app; lia.
    - assert (E : Z.of_nat (nshz (fa_of (bc_sp v) - 16384) 16384) = 16384 / 8).
      { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
        rewrite Z2Nat.id by (clear - Fa2; Z.div_mod_to_equations; lia). clear - Fa2. Z.div_mod_to_equations. lia. }
      replace (shadow_of (fa_of (bc_sp v) - 16384) + Z.of_nat (nshz (fa_of (bc_sp v) - 16384) 16384)
               - shadow_of (fa_of (bc_sp v) - 16384)) with (16384 / 8) by lia.
      apply ac_shadow; [lia | clear - Fa2; Z.div_mod_to_equations; lia | reflexivity |].
      left. split; lia.
    - apply (ac_blk _ _ bS); [right; exact IS | lia | lia].
    - apply (ac_blk _ _ bZ); [right; exact IZ | lia | lia].
    - apply (ac_blk _ _ bC); [right; exact IC | lia | lia].
    - apply (ac_blk _ _ bC); [right; exact IC | lia | lia].
    - apply (ac_blk _ _ bW); [right; exact IW | lia | lia].
  Qed.

  (** TABLE's call constants *)
  Lemma cst_of : forall (L : ABase.alayout) (v : ibcv) (LBk : list ABase.ablock) bS,
    ibctx v -> bc_CSP v = fa_of (bc_sp v) -> getr (bc_R0 v) 4 = zw RATP_A ->
    ATOP + 4096 + 16384 <= fa_of (bc_sp v) -> bc_sp v <= ABase.al_top L ->
    (forall b, In b (FKBo 0 (bc_NF v) :: LBk) -> ABase.ablk (ABase.ab_addr b) (ABase.ab_addr b + ABase.ab_size b)) ->
    ABase.ablk (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ) ->
    In bS LBk -> ABase.ab_addr bS <= bc_S v -> bc_S v + 7176 <= ABase.ab_addr bS + ABase.ab_size bS ->
    ABase.ab_addr bS + ABase.ab_size bS <= ATOP ->
    (bc_S v + 7176 <= ABase.al_fake L \/ ABase.al_fake L + AFake_iface.FAKESZ <= bc_S v) ->
    itb_cst L (FKBo 0 (bc_NF v) :: LBk) (bc_CSP v) (bc_S v) (getr (bc_R0 v) 4).
  Proof using.
    intros L v LBk bS C CSPe TP HF HT HLB FKA IS S1 S2 S3 SF.
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE in Fa1.
    unfold Callee6ia.ITSTK_a, Callee6ia.ITFR_a, Callee6a.AM_STK.
    constructor; rewrite ?CSPe.
    - exact TP.
    - unfold Callee6ia.ITSTK_a, Callee6ia.ITFR_a, Callee6a.AM_STK. lia.
    - lia.
    - unfold Callee6ia.ITSTK_a, Callee6ia.ITFR_a, Callee6a.AM_STK. lia.
    - exact HLB.
    - exact FKA.
    - exists bS. split; [right; exact IS | lia].
    - exact SF.
  Qed.

  (** the heap record at the dispatch head, from the malloc return's, past the entry's six writes *)
  Lemma hpa_entry : forall (L : ABase.alayout) (RNG : footprint) (st : AsanCtrl.astate) (LBk : list ABase.ablock)
      (v : ibcv) (M1 M3 : word -> option byte) bS bZ,
    ibctx v -> bc_CSP v = fa_of (bc_sp v) -> ATOP + 4096 + 16384 <= fa_of (bc_sp v) ->
    In bS LBk -> ABase.ab_addr bS <= bc_S v -> bc_S v + 7176 <= ABase.ab_addr bS + ABase.ab_size bS ->
    In bZ LBk -> ABase.ab_addr bZ <= bc_ZP v -> bc_ZP v + 112 <= ABase.ab_addr bZ + ABase.ab_size bZ ->
    itb_mem AHEAPa L RNG st (FKBo 0 (bc_NF v) :: LBk) (fa_of (bc_sp v)) M1 ->
    cell s6a_segs M1 (bc_NF v + 56) 8 (AFake_iface.fflag L 0 (bc_NF v)) ->
    agree_out (ib_ent6 v) M1 M3 -> (forall x : word, M1 x <> None -> M3 x <> None) ->
    HPA AI L RNG st LBk v M3 M3.
  Proof using.
    intros L RNG st LBk v M1 M3 bS bZ C CSPe HF IS S1 S2 IZ Z1 Z2 [Hh T1 T2 T3 T4 Sw] FL AG G.
    pose proof (bx_sp v C) as (Csp1 & Csp2 & Csp3 & Csp4). pose proof (bx_NF v C) as (CNF1 & CNF2 & CNF3).
    pose proof (bx_d_fN v C) as DfN.
    pose proof (bx_am v C) as (Am_C & Am_F & Am_N & Am_Z & Am_S & _).
    pose proof (fa_of_bounds (bc_sp v)) as (Fa1 & Fa2). unfold IB_SAVE, IB_NFR in *.
    (* both (unit-d           ): the both image ends at          (ASan         ) *)
    assert (Ei : AddrAU.img_hi = (addr! AddrAU.img_hi)) by reflexivity.
    assert (WM : Frame.wmono s6a_segs M1 M3) by exact (ShadowKitA.wmono_grow _ M1 M3 G).
    assert (ShN : 2147450880 + (addr! (AddrAU.img_hi / 8)) <= shadow_of (bc_NF v) /\ shadow_of (bc_NF v) + 8 <= 17594333495296).
    { rewrite ShadowSym.shadow_of_div. change (2 ^ 3) with 8. clear - CNF1 CNF2 Ei. Z.div_mod_to_equations. lia. }
    (* the image's table shadows miss the six writes; both: the tables are at AddrAU.d_inflate_table__lbase .. (AddrAU.d_inflate_table__dext + 0x40) (ItRec6a's im_tlb ..
       im_tde; ASan         .. AddrAU.d_inflate_table__dbase) *)
    assert (DT : forall P n, AddrAU.d_inflate_table__lbase <= P -> P + n <= (AddrAU.d_inflate_table__dext + 0x40) -> 0 < n ->
              disj_franges (ib_ent6 v) (shadow_of P) (Z.of_nat (nshz P n))).
    { intros P n H1 H2 H3 x Hx Hin.
      assert (Hx' : 2147450880 + (addr! (AddrAU.d_inflate_table__lbase / 8)) <= x < 2147450880 + (addr! ((AddrAU.d_inflate_table__dext + 0x40 + 7) / 8))).
      { rewrite ShadowSym.shadow_of_div in Hx. unfold nshz in Hx. rewrite !Z.shiftr_div_pow2 in Hx by lia.
        change (2 ^ 3) with 8 in Hx. rewrite Z2Nat.id in Hx by (Z.div_mod_to_equations; lia).
        Z.div_mod_to_equations; lia. }
      unfold ib_ent6 in Hin. cbn [in_franges] in Hin. unfold amem_rng, SHB, HIGHMEM_LO in *.
      destruct Hin as [H|[H|[H|[H|[H|[H|[]]]]]]]; lia. }
    split; [constructor|]; [| | | | | | split].
    - (* the heap: the six writes are client ranges *)
      apply (AMalloc_iface.AI_frame AI L RNG st _ M1 M3
               [(fa_of (bc_sp v), fa_of (bc_sp v) + 504); (bc_NF v, bc_NF v + 40); (shadow_of (bc_NF v), shadow_of (bc_NF v) + 8);
                (bc_ZP v + 48, bc_ZP v + 56); (bc_S v + 8, bc_S v + 16); (bc_S v + 76, bc_S v + 80)] Hh).
      + intros x Hx. cbn [Frame.outside] in Hx. apply AG. unfold ib_ent6. cbn [in_franges]. lia.
      + exact WM.
      + apply Forall_forall. intros iv Hiv. cbn [In] in Hiv.
        destruct Hiv as [<- | [<- | [<- | [<- | [<- | [<- | []]]]]]]; cbn [fst snd].
        * apply ac_app; lia.
        * apply (ac_fake _ _ 0 (bc_NF v) (AFake_iface.fk_fsize 0)); [left; reflexivity | lia |].
          unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
        * replace (shadow_of (bc_NF v) + 8 - shadow_of (bc_NF v)) with (64 / 8) by (change (64 / 8) with 8; lia).
          apply ac_shadow; [lia | clear - CNF3; Z.div_mod_to_equations; lia | reflexivity |].
          right. right. exists 0, (bc_NF v), (AFake_iface.fk_fsize 0). split; [left; reflexivity|].
          unfold AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64. lia.
        * apply (ac_blk _ _ bZ); [right; exact IZ | lia | lia].
        * apply (ac_blk _ _ bS); [right; exact IS | lia | lia].
        * apply (ac_blk _ _ bS); [right; exact IS | lia | lia].
    - exact (shz_agree s6a_segs _ M1 M3 AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) AG (DT AddrAU.d_inflate_table__lbase 62 ltac:(lia) ltac:(lia) ltac:(lia)) T1).
    - exact (shz_agree s6a_segs _ M1 M3 AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) AG (DT AddrAU.d_inflate_table__lext 62 ltac:(lia) ltac:(lia) ltac:(lia)) T2).
    - exact (shz0_agree s6a_segs _ M1 M3 AddrAU.d_inflate_table__dbase 64 AG (DT AddrAU.d_inflate_table__dbase 64 ltac:(lia) ltac:(lia) ltac:(lia)) T3).
    - exact (shz0_agree s6a_segs _ M1 M3 AddrAU.d_inflate_table__dext 64 AG (DT AddrAU.d_inflate_table__dext 64 ltac:(lia) ltac:(lia) ltac:(lia)) T4).
    - rewrite CSPe. unfold stk_shw, shw in *. exact (Frame.wr_at_transport _ _ _ _ _ Sw WM).
    - eapply cell_agree_out; [exact AG | | lia | lia | exact FL].
      intros x Hx Hin. unfold ib_ent6 in Hin. cbn [in_franges] in Hin. cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx.
      pose proof (fun H => proj2 (proj2 (bx_d_sS v C x H))) as XS. pose proof (fun H => proj2 (proj2 (bx_d_sZ v C x H))) as XZ.
      unfold IB_NFR in XS, XZ. unfold amem_rng, SHB, HIGHMEM_LO in Am_N.
      destruct Hin as [H|[H|[H|[H|[H|[H|[]]]]]]]; try lia; first [ (apply XS; lia) | (apply XZ; lia) ].
    - intros a _ _ _ _ _ _ _. reflexivity.
  Qed.
End Top2.
