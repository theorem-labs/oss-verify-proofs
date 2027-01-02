(*                      AU PORT (                         , helper            the U2 chain;                   ,                       ):
   D17b/DUAU/Tr2/Zc/ZcU2TopA5.v from the 11-15 Both text D17b/Both/DUA/Zc/ZcU2TopA5.v (             , unreplayed; md5                                 ) by the Both route,
                     (TOOLS         ): port_r4 +            , retarget_r5 +                       's dis compare (      ): the
   zlib functions these walks step (uncompress2_z, uncompress2, uncompress, inflateInit_, inflateEnd, updatewindow) are EQUAL
   AU r2 vs 11-15 Both up to addresses.
   CHANGES beyond the tools' paths / names / values (decided with          ,       ; statements otherwise unchanged): 1 closed-numeral Ei assert deleted.
   JT1: NO U2 text walks inflate (ZcU2LoopA2's pcz_infl = AddrAU.f_inflate is only the STOP address of the uncompress2 walks;
   inflate is used through its contract), so the inflate+0x4f4 .rodata object, the one AU / Both difference, is never read.
   DATA CHECK (                   (3);          's read-only tools over the AU r2 pin's unstripped twin and the 11-15 Both
   build,       ): the data the U2 walks and statements read are equal on both: fa_n, inflate_table.lbase / lext / dbase /
   dext BYTES-EQUAL (               ); uncompress2_z's two .rodata references (+0xcc the frame description, +0x1d4 the
   version string) STR-EQUAL (            ); its / uncompress2's / uncompress's .got loads SAME-SYM (                 ).
       inputs:          's AU Zc C2 / shared texts,          's J6BA/IbRt6a 000fccf3,          's J6BA/IbStk6a c0696d5e.
   No stubs. Symbol plus offset only. *)
(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* DRAFT of the both twin (b3, seat of             ): NOT BUILT, NOT REVIEWED. Made by                   from the ASan template                    (md5         ) with the patch list                            (0 patches). The template's text but for its Requires and the whole-image constants the draft tool rewrites: u2_epi's both statement is the template's and no register of the both code's other plan is named here. *)
(* reloc14 30201be99bc6a137d18bd09dd414331d *)
(* unit-d            (ZC on ASan, W5): uncompress2's end, shared by its exits: ZcCTopA5.c1_release at uncompress2's
   frame. From the epilogue (+0x214) with a0 = the result: ZcU2EpiA.u2_epi (the fake frame read back from frame 24),
   then the heap without the frame (FrameA.fake_release_a). NF's shadow in s8, NF in s9, FA in s1. NEW. *)
(* zlib 1.4 (              ,           , over       's 1.4 u2_epi): the epilogue tests the fake path on s2 = F
   directly, so u2_release takes getr R 18 = zw F and no longer FA, its three premises, the FA + 24 cell or its
   footprint row. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require FrameA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require BridgeKit RegsFull.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2EntA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcC2TopA0. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc Require Import ZcU2EpiA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require IbRt6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdDeflRepA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module BK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.BridgeKit.
Module RF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP.RegsFull.
Module AB := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.
Module AM := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.
Module AF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFake_iface.
#[local] Abbreviation mem := (word -> option byte).

(** a one-byte cell above the image is the memory's own byte (          's IbPostKitA.cell1_own, restated) *)
Lemma cell1_ownZ : forall (m : mem) a v, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 1 v -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= a < 2 ^ 63 ->
  m (Z_to_bv 64 a) = Some (Z_to_bv 8 v).
Proof.
  intros m a v H Ha. apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.cell_ov psegs) in H.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.ov_bytes_at psegs m (Z_to_le_bytes 1 v) a ltac:(lia)
                ltac:(cbn; lia) H) as (_ & _ & B).
  specialize (B 0%nat ltac:(cbn; lia)). rewrite Z.add_0_r in B.
  rewrite ref_mrd_overlay in B by (rewrite Mem.wa_unsigned by lia; lia).
  unfold Mem.wa in B. rewrite B. cbn. f_equal; try (apply bv_eq; rewrite !Z_to_bv_unsigned; unfold bv_wrap; cbn;
  rewrite Z.mod_mod by lia; reflexivity).
Qed.

Section Top5.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : AM.AMallocIface.
  Local Notation AHEAPa := (AM.AHEAP AI).
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  Hypothesis FFA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.FrameFlagA.fake_flag_a AI.

  Lemma u2_release : forall (L : AB.alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.astate) (LBk : list AB.ablock)
      (M : mem) (R : bvmap 5 word) (FR : bvmap 5 word) (fc : bv 32)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F rcv : Z),
    RF.rfull R ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 8 = sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rcv -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw F ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 3 = gp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr R 4 = tp ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi + 1024 <= bv_unsigned sp <= 2 ^ 47 -> bv_unsigned sp mod 16 = 0 -> bv_unsigned ra mod 2 = 0 ->
    0 <= rcv < 2 ^ 64 ->
    AHEAPa L RNG st (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA4.FKBo 2 F :: LBk) M ->
    0 < F -> F mod 64 = 0 -> AB.ablk F (F + 256) -> F + 256 <= bv_unsigned sp - 160 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= bv_unsigned sp - 160 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (bv_unsigned sp - 160) 160 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs M (F + 248) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (Z_to_bv 64 (AF.fflag L 2 F))] ->
    (forall r o, In (r, o) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA1.c2_saved ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (bv_unsigned sp - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcKitA.ZC_SAVE + o) 8
         (bv_unsigned (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.getr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp ra ra ra s0 s1 ra ra ra ra ra ra ra ra s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                              ra ra ra ra) (Z_to_bv 5 r)))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M ->
    (forall x : word, F <= bv_unsigned x < F + 8 -> M x <> None) ->
    (forall x : word, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F <= bv_unsigned x < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F + 32 -> M x <> None) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (bv_unsigned sp - 160) 160 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG F 256 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F) 32 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG
      (fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (M' : mem),
         ms' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw rcv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                       t3 t4 t5 t6) FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc ra) fc None M' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)
         /\ AHEAPa L RNG st LBk M'
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out [(F, 8); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcC2EntA2.zfsh F, 32); (AF.fflag L 2 F, 1)] M M'
         /\ (forall x : word, M x <> None -> M' x <> None)
         /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA M')
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS R FR (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zc.ZcU2EpiA.pcz_u2rel) fc None M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG st LBk M R FR fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F rcv
      RFR H8 H10 H24 H25 H18 H3 H4 HSP SP16 RA2 Hrc HA F0 F64 ABK FSP HAT AMF FLC SV MI RT WF WS RF0
      RFF RFS.
    set (SP := bv_unsigned sp) in *.
    pose proof (@ATOP_hi rc) as AHi.
    (* the slot flag *)
    destruct (FFA L RNG st _ M 2 F (AF.fk_fsize 2) HA (or_introl eq_refl))
      as (FLrw & FLrng & FLablk & FLtop & FLdis & FLci & FLbnd & FLF1 & FLF2).
    set (FL := AF.fflag L 2 F) in *.
    pose proof (FLdis _ (or_introl eq_refl)) as DNL. cbn [AB.ab_addr AB.ab_size] in DNL.
    change (AF.fk_fsize 2) with 256 in DNL.
    unfold AB.ablk, AB.KLS, AB.AIMG_HI in ABK, FLablk.
    assert (AmN : amem_rng F 256) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (AmL : amem_rng FL 1) by (unfold amem_rng, SHB, HIGHMEM_LO; lia).
    assert (WFL : forall x : word, bv_unsigned x = FL -> M x <> None).
    { intros x Hx. destruct FLrw as (_ & W). cbn [cells_size csize] in W.
      apply (ZdDeflRepA.mapped_of_wr_atA M FL 1 W ltac:(right; lia)). lia. }
    pose proof (ZdDeflRepA.rw8_cellA M (F + 248) FL FLC) as C248.
    (* the save area *)
    unfold ZC_SAVE in SV.
    pose proof (SV 1 152 ltac:(cbn; tauto)) as S1. pose proof (SV 8 144 ltac:(cbn; tauto)) as S8.
    pose proof (SV 9 136 ltac:(cbn; tauto)) as S9. pose proof (SV 18 128 ltac:(cbn; tauto)) as S18.
    pose proof (SV 19 120 ltac:(cbn; tauto)) as S19. pose proof (SV 20 112 ltac:(cbn; tauto)) as S20.
    pose proof (SV 21 104 ltac:(cbn; tauto)) as S21. pose proof (SV 22 96 ltac:(cbn; tauto)) as S22.
    pose proof (SV 23 88 ltac:(cbn; tauto)) as S23. pose proof (SV 24 80 ltac:(cbn; tauto)) as S24.
    pose proof (SV 25 72 ltac:(cbn; tauto)) as S25. pose proof (SV 26 64 ltac:(cbn; tauto)) as S26.
    pose proof (SV 27 56 ltac:(cbn; tauto)) as S27.
    replace (SP - 160 + 152) with (SP - 8) in S1 by lia. replace (SP - 160 + 144) with (SP - 16) in S8 by lia.
    replace (SP - 160 + 136) with (SP - 24) in S9 by lia. replace (SP - 160 + 128) with (SP - 32) in S18 by lia.
    replace (SP - 160 + 120) with (SP - 40) in S19 by lia. replace (SP - 160 + 112) with (SP - 48) in S20 by lia.
    replace (SP - 160 + 104) with (SP - 56) in S21 by lia. replace (SP - 160 + 96) with (SP - 64) in S22 by lia.
    replace (SP - 160 + 88) with (SP - 72) in S23 by lia. replace (SP - 160 + 80) with (SP - 80) in S24 by lia.
    replace (SP - 160 + 72) with (SP - 88) in S25 by lia. replace (SP - 160 + 64) with (SP - 96) in S26 by lia.
    replace (SP - 160 + 56) with (SP - 104) in S27 by lia.
    assert (H8' : getr R 8 = zw SP) by (rewrite H8; unfold SP; symmetry; apply zw_u).
    destruct (@u2_epi (OP.mkFP FR fc) RNG M R SP F FL rcv
                (bv_unsigned ra) (bv_unsigned s0) (bv_unsigned s1) (bv_unsigned s2) (bv_unsigned s3) (bv_unsigned s4)
                (bv_unsigned s5) (bv_unsigned s6) (bv_unsigned s7) (bv_unsigned s8) (bv_unsigned s9) (bv_unsigned s10)
                (bv_unsigned s11) H8' H10 H24 H25 H18 ltac:(lia) SP16 ltac:(lia) ltac:(lia) F64 ltac:(lia) Hrc
                (OP.u64_range ra) RA2 (OP.u64_range s0) (OP.u64_range s1)
                (OP.u64_range s2) (OP.u64_range s3) (OP.u64_range s4) (OP.u64_range s5)
                (OP.u64_range s6) (OP.u64_range s7) (OP.u64_range s8) (OP.u64_range s9)
                (OP.u64_range s10) (OP.u64_range s11)
                C248 S1 S8 S9 S18 S19 S20 S21 S22 S23 S24 S25 S26 S27
                ltac:(left; lia) ltac:(left; lia) DNL AMF AmN AmL
                ltac:(intros x Hx; apply WF; lia) WS WFL RF0 RFF RFS FLrng)
      as (R7 & M7 & MS7 & R7_10 & R7_2 & R7_1 & R7_8 & R7_9 & R7_18 & R7_19 & R7_20 & R7_21 & R7_22 & R7_23 & R7_24
          & R7_25 & R7_26 & R7_27 & FR7 & AG7 & CFL7 & G7).
    rewrite !BK.mkst_MS in MS7.
    exists (MS R7 FR (zw (bv_unsigned ra)) fc None M7 (seg_rom psegs)). split; [exact MS7|].
    pose proof (RF.msteps_rfull s6a_segs _ _ (mstepsF_msteps s6a_segs RNG _ _ MS7) RFR) as RF7.
    cbn [ms_regs MS] in RF7.
    destruct RF7 as (x1 & x2 & x3 & x4 & x5 & x6 & x7 & x8 & x9 & x10 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x18
                     & x19 & x20 & x21 & x22 & x23 & x24 & x25 & x26 & x27 & x28 & x29 & x30 & x31 & E7).
    assert (X3 : OP.getr R7 3 = gp) by (rewrite FR7 by reflexivity; exact H3).
    assert (X4 : OP.getr R7 4 = tp) by (rewrite FR7 by reflexivity; exact H4).
    clear FR7. subst R7.
    destruct (BK.getr_mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                x24 x25 x26 x27 x28 x29 x30 x31)
      as (g1 & g2 & g3 & g4 & _ & _ & _ & g8 & g9 & g10 & _ & _ & _ & _ & _ & _ & _ & g18 & g19 & g20 & g21 & g22 & g23
          & g24 & g25 & g26 & g27 & _).
    rewrite g1 in R7_1. rewrite g2 in R7_2. rewrite g3 in X3. rewrite g4 in X4. rewrite g8 in R7_8.
    rewrite g9 in R7_9. rewrite g10 in R7_10. rewrite g18 in R7_18. rewrite g19 in R7_19. rewrite g20 in R7_20.
    rewrite g21 in R7_21. rewrite g22 in R7_22. rewrite g23 in R7_23. rewrite g24 in R7_24. rewrite g25 in R7_25.
    rewrite g26 in R7_26. rewrite g27 in R7_27.
    rewrite zw_u in R7_1, R7_8, R7_9, R7_18, R7_19, R7_20, R7_21, R7_22, R7_23, R7_24, R7_25, R7_26, R7_27.
    assert (X2 : x2 = sp) by (rewrite R7_2; unfold SP; apply zw_u). clear R7_2.
    subst x1 x2 x3 x4 x8 x9 x10 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27.
    clear g1 g2 g3 g4 g8 g9 g10 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27.
    exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, M7.
    split; [rewrite (BK.ret_pc_of_even ra RA2), zw_u; reflexivity|].
    assert (EZ : zfsh F = shadow_of F) by (rewrite shadow_of_div; reflexivity).
    split.
    { apply (FREL L RNG st LBk M M7 2 F HA).
      - intros x Hx. cbn [in_franges] in Hx. change (AF.fk_fsize 2) with 256 in Hx. change (256 / 8) with 32 in Hx.
        apply AG7; rewrite ?EZ; lia.
      - exact G7.
      - exact (cell1_ownZ M7 FL 0 CFL7 ltac:(unfold AB.AIMG_HI in *; lia)). }
    split; [intros x Hx; cbn [in_franges] in Hx; apply AG7; lia|].
    split; [exact G7|].
    assert (AG7' : agree_out [(F, 8); (zfsh F, 32); (FL, 1)] M M7) by (intros x Hx; cbn [in_franges] in Hx; apply AG7; lia).
    split.
    { apply (IbRt6a.mem_inv_agree _ M M7 AG7'); [| exact MI].
      intros x Hx. cbn [in_franges] in Hx.
      destruct Hx as [H|[H|[H|[]]]]; [apply WF | apply WS | apply WFL]; lia. }
    apply (IbRt6a.rt_cellsA_agree _ M M7 AG7'); [| exact RT].
    intros x Hx Hin. cbn [in_franges] in Hin. unfold zfsh in Hin. unfold AB.AIMG_HI in *.
    change (2 ^ 3) with 8 in Hin. Z.div_mod_to_equations. lia.
  Qed.
End Top5.
