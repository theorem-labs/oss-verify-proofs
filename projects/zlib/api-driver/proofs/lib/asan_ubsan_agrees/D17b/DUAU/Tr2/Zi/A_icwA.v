(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   NO STATEMENT CHANGED.     , proof text only, the placed DUA twin's method (         's             , read, not
   run;                      ): the z_streams' and the state block's placement disjunctions and alignment facts
   hidden in boxF once their users are built; every later lia is blia (lia, then with the mod facts back, then
   with all of them); the twin's five targeted fixes (SSC2 / SHS2 / ZSC2 / PDC2 / BS), whose text stands here too. *)
(* over D17b/Both/DUA/Zi/A_icwA.v                                  (the mover's copy that stood in the cut tdc);       's edition s1-e2 = s1-e1                                  + this line only *)
(* DRAFT (              , by its copy of       's                    ): G3 of        gifts (                                      ), taker               
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(* pc-inflate (ASan inflate API ring:        's ICOPY): THE PROOF of A_icwStmt.copy_walkA, inflateCopy's whole call
   on the set-16 dsl ASan image in bytes (layer 1):
   - the model cut at its state zalloc (ZLiftSplitA.zliftD_splitA with A_icModelA.icopy_k_runA), and, when the source
     has a window, at the window's zalloc (icopy_k2_runA); the hooks' own statements (A_hookF) run the zallocs and the
     zfree of a refused window;
   - the machine: A_icF's pieces (enter / za0 / zaC / zw0 / zf / zwW) and A_icTailB.aicA_tail (the three memcpy calls
     and the fix-ups);
   - the post: A_copyCS.copy_postA at the bytes view A_icwStmt.icopy_bytesA.
   ZLIB 1.4 EDITION (            ,           ): the 1.4 statement (whave, b2'; Api14.inflateCopy14_m); the 1.4
   aicA_enter (the slot holds dest; its continuation gives s1j a4 a5); the state zalloc refused: the failure tail stores
   NULL to dest->state (A_icStmt.aicA_fail_post), a store inside the destination's 112 bytes; granted: A_icwB / A_icwC
   (which open with the new __asan_memset call, A_icwKitA.aicA_zamsA).
   BOTH IMAGE (              , ed3): the both aicA_enter keeps s1 = dest and its continuation gives (jk a4 a5) with
   the frame slot CB 8 jk; so the frame at m2 holds CB 8 jk, the both aicA_za0 takes jk, and A_icwB.nowinA /
   A_icwC.winA take jk in the place of s1j (rows G3-W1, G3-W2). The statement copy_walkA is unchanged. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface InflateState Inflate InflateApi2.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookFW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zi Require A_icModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icTailA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icTailB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwC.
Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

(*      (         ; the placed DUA twin's boxF / hideF / blia,          ): an opaque box that hides a fact from lia
   (whole-context lias case-split every disjunction and expand every mod in context); blia = lia, then with the
   alignment (mod) facts back, then with every hidden fact back *)
Local Definition boxF (P : Prop) : Prop := P.
Local Ltac hideF H := let T := type of H in change (boxF T) in H.
Local Ltac blia := first [ lia
                   | (repeat match goal with H : boxF (?a mod ?b = ?c) |- _ => change (a mod b = c) in H end; lia)
                   | (unfold boxF in *; lia) ].

Section IcwA.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  Lemma nodup_apartA : forall {T} (l1 l2 : list T) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
  Proof.
    induction l1 as [|a l1 IH]; intros l2 x ND I1 I2; [destruct I1|]. cbn in ND. apply List.NoDup_cons_iff in ND.
    destruct ND as [NI ND]. destruct I1 as [<-|I1]; [apply NI; apply in_or_app; right; exact I2| exact (IH l2 x ND I1 I2)].
  Qed.

  (** a block of the caller's arena and one of the library's lie apart *)
  Lemma blk_apartA : forall L RNG st LB LBL FK (m : word -> option byte) (b1 b2 : ablk3),
    AHEAPa L RNG st (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LB ++ LBL) ++ FK) m -> In b1 LB -> In b2 LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b1 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 \/ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b2 + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size b2 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr b1.
  Proof.
    intros L RNG st LB LBL FK m b1 b2 HP I1 I2.
    assert (NE : to_ablock b1 <> to_ablock b2).
    { intros E. pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP) as ND.
      assert (ND' : List.NoDup (map to_ablock LB ++ map to_ablock LBL)).
      { rewrite <- map_app. exact (List.NoDup_app_remove_r _ _ ND). }
      apply (nodup_apartA _ _ (to_ablock b1) ND'); [apply in_map; exact I1| rewrite E; apply in_map; exact I2]. }
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP
                  (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl I1)))))
                  (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror I2))))) NE) as DJ.
    destruct b1 as [[p1 A1] n1], b2 as [[p2 A2] n2]. unfold ab3_addr, ab3_size. cbn in DJ |- *. lia.
  Qed.

  Theorem copy_walkA_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.copy_walkA AI RESV.
  Proof.
    unfold A_icwStmt.copy_walkA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv pd S W z st z0 z1 pdj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx
      HP RV HCI LREL AEF SCH AN0 AN2 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1 UF
      ZSC PV0 PV8 SHZ PVR PVI PVS OPQ PVB SSC SHS SBLK MR LCR DCR LDE NXR WR WINF
      PDC PD8 PD0 SHD PDR PDI PDS PDB PDV FSTK FSTKS FIMG FIMGS FPD FPDS FPV FPVS ISC WBE WHE WEQ.
    (* 17b, FORM A (      's edition s1-e1 of the moved text         ): the statement's new premise LDE, kept under
       `id` away from lia and handed to A_icwC.winA / A_icwB.nowinA; nothing else differs *)
    change (id (((S + 1384 <=? lc) && (lc <=? S + 7156)) = ((S + 1384 <=? dc) && (dc <=? S + 7156)))) in LDE.
    (* sp as a number *)
    assert (ESP : sp = wz (bv_unsigned sp)) by (symmetry; apply Z_to_bv_bv_unsigned).
    set (spZ := bv_unsigned sp) in *. clearbody spZ. subst sp tp.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HP)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    unfold A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK in LOS, SZ0.
    (* the model cut at its state zalloc *)
    eapply (A_icwKitA.zliftD_extA RESV req_fa G0 _
              (fun hk : zhooks zghost => sbind (zalloc hk 1 SIZEOF_inflate_state) (fun r => A_icModelA.icopy_k st r hk)));
      [intros hk; exact (A_icModelA.icopy_splitA hk st ISC)|].
    eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_splitA (amallocD RESV) afreeD req_fa G0
              (fun hk : zhooks zghost => zalloc hk 1 SIZEOF_inflate_state)
              (fun r (hk : zhooks zghost) => A_icModelA.icopy_k st r hk)).
    { intros t sc cf b g E. cbn in E. destruct (aef_bit sc (sched_ext cf) t); injection E as <- <-; split; reflexivity. }
    { intros b t sc cf l a g E. cbv beta in E |- *. rewrite A_icModelA.icopy_k_runA in E |- *. injection E as <- <-.
      cbn. rewrite app_nil_r. reflexivity. }
    { intros b t sc cf l N a g _. exact (N _ _ (A_icModelA.icopy_k_runA req_fa G0 st b t sc cf [])). }
    (* the machine to the state zalloc's hook *)
    apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_zallocA.implMDA_prefix.
    assert (NZP : Z.of_nat (nshz pv 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia; clear - PV8; Z.div_mod_to_equations; lia).
    assert (NZD : Z.of_nat (nshz pd 112) = 14)
      by (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_minvA.nshz_val by lia; clear - PD8; Z.div_mod_to_equations; lia).
    rewrite NZP in FPVS. rewrite NZD in FPDS.
    unfold HIGHMEM_LO in *.
    (* the source state's block, and where it lies *)
    destruct SBLK as (pS & AS & nS & HSB & ES & ESZ).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pS AS nS HP
                  (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror HSB))))))
      as (NBS & (ABKS & N0S & ATPS & A16S) & R1S & R2S & ASHS & WRAS & CHKS & RRGS).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in ABKS.
    unfold req_fa, A_hookStmt.HOOK_HDR_A in *.
    destruct PVB as (bP & HbP & PB1 & PB2). destruct PDB as (bD & HbD & DB1 & DB2).
    pose proof (blk_apartA _ _ _ _ _ _ _ _ _ HP HbP HSB) as APS. pose proof (blk_apartA _ _ _ _ _ _ _ _ _ HP HbD HSB) as ADS.
    unfold ab3_addr, ab3_size in APS, ADS. cbn [fst snd] in APS, ADS.
    assert (GEO : A_icStmt.aicA_geo spZ lo pv pd).
    { unfold A_icStmt.aicA_geo, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO.
      refine (conj _ (conj SP16 (conj _ (conj _ (conj PV0 (conj PV8 (conj PVR (conj PVS (conj PVI
               (conj PD0 (conj PD8 (conj PDR (conj PDS (conj PDI (conj PDV _))))))))))))))); clear - LOS LOH SPT TOP47 LOA AL; lia. }
    assert (FP0 : A_icStmt.aicA_fp RNG spZ pv pd).
    { unfold A_icStmt.aicA_fp. refine (conj FIMG (conj _ (conj FPV (conj FPVS (conj FPD FPDS))))).
      eapply rng_sub; [exact FSTK| |]; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia. }
    (*      (         ; the placed DUA twin's method,          ): the z_streams' placement disjunctions and the
       alignment facts out of the lias' sight from here on (GEO and FP0 above hold them) *)
    hideF PVS. hideF PDS. hideF PDV. hideF SP16. hideF RA2. hideF PV8. hideF PD8.
    assert (BS : A_icStmt.aicA_blk RNG lo pv pd S).
    { subst S. destruct bP as [[p0 A0] n0], bD as [[p1 A1] n1]. unfold ab3_addr, ab3_size in PB1, PB2, DB1, DB2.
      cbn [fst snd] in PB1, PB2, DB1, DB2, APS, ADS.
      unfold A_icStmt.aicA_blk, amem_rng, HIGHMEM_LO, SHB.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      7: (Z.div_mod_to_equations; blia). 6: (Z.div_mod_to_equations; blia). 5: (Z.div_mod_to_equations; blia).
      4: (Z.div_mod_to_equations; blia). 3: (Z.div_mod_to_equations; blia). 2: (Z.div_mod_to_equations; blia).
      1: (Z.div_mod_to_equations; blia).
      - eapply rng_sub; [exact R1S| blia| blia].
      - eapply rng_sub; [exact R2S| |];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
          rewrite !Z.shiftr_div_pow2 by blia; Z.div_mod_to_equations; blia. }
    (* the cells the entry reads: the z_stream's four words, the state's strm and mode *)
    pose proof (proj1 (A_icTailA.zs_cellsA_split m pv _ _ _ _ _ _) ZSC) as (ZS0 & ZS56 & ZS64).
    change [C8 (wz A_hookStmt.A_FA_ZALLOC); C8 (wz A_hookStmt.A_FA_ZFREE); C8 (wz opq); CB 24 z1]
      with ([C8 (wz A_hookStmt.A_FA_ZALLOC); C8 (wz A_hookStmt.A_FA_ZFREE); C8 (wz opq)] ++ [CB 24 z1]) in ZS64.
    apply Startup_kit.rw_cells_app in ZS64. destruct ZS64 as [ZS64 ZS88]. cbn [cells_size csize Nat.add] in ZS88.
    assert (ZSH : rw_cells psegs m (pv + 56)
                    [C8 (wz S); C8 (wz A_hookStmt.A_FA_ZALLOC); C8 (wz A_hookStmt.A_FA_ZFREE); C8 (wz opq)]).
    { change [C8 (wz S); C8 (wz A_hookStmt.A_FA_ZALLOC); C8 (wz A_hookStmt.A_FA_ZFREE); C8 (wz opq)]
        with ([C8 (wz S)] ++ [C8 (wz A_hookStmt.A_FA_ZALLOC); C8 (wz A_hookStmt.A_FA_ZFREE); C8 (wz opq)]).
      apply Startup_kit.rw_cells_app. split; [exact ZS56|]. cbn [cells_size csize Nat.add].
      replace (pv + 56 + Z.of_nat 8) with (pv + 64) by blia. exact ZS64. }
    pose proof (proj1 (A_icTailA.is_cellsA_split m S _ _ _ _ _ _ _ _ _ _ _ _ _ _) SSC)
      as (Q0 & Q8 & Q72 & Q80 & Q104 & Q120 & Q144 & Q152).
    change [C4 (wz mode); CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2']
      with ([C4 (wz mode)] ++ [CB 56 b1; C4 (wz wbits); CB 4 b2; C4 (wz whave); CB 8 b2']) in Q8.
    apply Startup_kit.rw_cells_app in Q8. destruct Q8 as [Q8 Q12]. cbn [cells_size csize Nat.add] in Q12.
    assert (SMD : rw_cells psegs m S [C8 (wz pv); C4 (wz mode)]).
    { change [C8 (wz pv); C4 (wz mode)] with ([C8 (wz pv)] ++ [C4 (wz mode)]).
      apply Startup_kit.rw_cells_app. split; [exact Q0|]. cbn [cells_size csize Nat.add].
      replace (S + Z.of_nat 8) with (S + 8) by blia. exact Q8. }
    eapply (A_icF.aicA_enter_ok RNG FR fc spZ lo pv pd S _ m A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq mode);
      [ exact GEO | exact FP0 | exact BS | exact ST | exact MI | exact RT | exact ZSH | exact SHZ | exact SMD | exact SHS
      | unfold A_hookStmt.A_FA_ZALLOC; blia | unfold A_hookStmt.A_FA_ZALLOC; reflexivity
      | unfold A_hookStmt.A_FA_ZFREE; blia | exact OPQ | exact MR | ].
    intros m1 jk a4' a5' MU1 WM1 MI1 RT1 ST1 FR1 ZSH1 SHZ1 SMD1 SHS1.
    apply evtF_done.
    (*      (         ): the state block's disjunctions and mod facts out of the lias' sight from here on *)
    hideF ABKS. hideF APS. hideF ADS. hideF A16S. hideF RRGS.
    (* the state zalloc's hook: one [zalloc hk 1 7176] of the model *)
    assert (HP1 : AHEAPa L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK) m1).
    { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m m1 _ HP MU1 WM1 _).
      constructor; [| constructor]; cbn [fst snd]. left; left; blia. }
    assert (AEF1 : aef_cells psegs PAEF_BLOCK PAEF_EXT m1 d).
    { eapply aef_cells_munchA; [exact AEF| exact MU1| exact WM1|].
      intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd]. repeat split; try exact I; blia. }
    eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.implMDA_bindD_fwdA.
    { eapply (A_hookFW.zalloc_hookA_ok AI RESV G0 L RNG d s (map to_ablock (LB ++ LBL) ++ FK) m1);
        [ exact HP1| exact RV| exact HCI| exact MI1| exact ST1| exact LOA
        | unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK; blia
        | blia| blia| exact U2| exact U1| exact RT1| exact AEF1| exact SCH| blia| exact CFG| blia| cbv [SIZEOF_inflate_state]; blia
        | cbv [A_hookStmt.HOOK_HDR_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AREQMAX SIZEOF_inflate_state]; blia
        | exact FSTK| exact FIMG]. }
    intros o d1 st1 RNG1 ms1 HPOST.
    unfold A_hookStmt.zalloc_hook_postA in HPOST. cbv beta iota in HPOST.
    destruct HPOST as (FPLE1 & t0' & t1' & t2' & a1' & a2' & a3'' & a4'' & a5'' & a6'' & a7'' & t3' & t4' & t5' & t6' & m2 & nb
                       & NL & EMS & ED1 & HNB & HP2 & PSO & HBLK & AEF2 & MI2 & ST2 & RT2 & HPR).
    subst ms1.
    (* the facts every exit uses: the frame, the footprint, the client addresses kept, the stack's shadow *)
    unfold A_icStmt.aicA_frame in FR1.
    assert (FRM2 : rw_cells psegs m2 (spZ - 112)
                     [CB 8 jk; C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| exact FR1|]. intros x Hx. cbn [cells_size csize Nat.add Z.of_nat] in Hx.
      split; [left; blia| unfold A_hookStmt.hook_XA, PAEF_BLOCK; blia]. }
    assert (FP1 : A_icStmt.aicA_fp RNG1 spZ pv pd).
    { pose proof FP0 as (F1 & F2 & F3 & F4 & F5 & F6).
      refine (conj _ (conj _ (conj _ (conj _ (conj _ _))))); eapply ITreeAU2.rng_fp_le; eassumption. }
    assert (USP : bv_unsigned (wz spZ) = spZ) by (apply unsigned_lit; blia).
    assert (UZA : ret_pc (wz A_icStmt.A_IC_RA_ZA) = wz A_icStmt.A_IC_RA_ZA)
      by (apply ret_pc_even; unfold A_icStmt.A_IC_RA_ZA; blia).
    rewrite UZA.
    assert (KEEP2 : forall a, 0 <= a < 2^64 ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a ->
              ~ A_copyCS.copyX pd a ->
              m2 (Mem.wa a) = m (Mem.wa a) /\ (wview psegs m (Mem.wa a) <> None -> wview psegs m2 (Mem.wa a) <> None)).
    { intros a Ha HC NX. unfold A_copyCS.copyX, LibRepA.fp_strmA in NX.
      assert (O1 : outside [(spZ - 112, spZ)] a).
      { destruct (aclient_splitA AI _ _ _ _ _ _ _ HP HC) as [X|X]; cbn [outside fst snd]; repeat split; try exact I; blia. }
      destruct (HPR a Ha (aclient_lowerA AI _ spZ (spZ - 112) a ltac:(blia) HC) ltac:(intros X; apply NX; right; exact X))
        as [E2 W2].
      split; [rewrite E2; exact (munch_keepA _ _ _ _ MU1 Ha O1)| intros X; apply W2, WM1, X]. }
    assert (SZ02 : stk_shz0 psegs m2 spZ (112 + 8192)).
    { unfold stk_shz0 in *. eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [blia| blia| blia| exact SZ0|].
      intros a Ra. pose proof (shadow_clientA AI (map to_ablock (LB ++ LBL) ++ FK) (spZ - 112) a ltac:(blia)) as SC.
      assert (SR : SHB <= shadow_of a < SHB + 2^44) by (unfold shadow_of; rewrite Z.shiftr_div_pow2 by blia; Z.div_mod_to_equations; blia).
      destruct (HPR (shadow_of a) ltac:(unfold SHB in SR; blia) SC ltac:(unfold A_hookStmt.hook_XA, PAEF_BLOCK; unfold SHB in SR; blia))
        as [E2 _].
      rewrite E2. apply (munch_keepA _ _ _ _ MU1); [unfold SHB in SR; blia|].
      cbn [outside fst snd]. unfold SHB in SR. repeat split; try exact I; blia. }
    (* the source and destination cells at m2: client addresses of their blocks *)
    assert (ZSC2 : rw_cells psegs m2 pv (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC A_hookStmt.A_FA_ZFREE opq z1)).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact ZSC| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd]. change (Z.of_nat (cells_size (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC
          A_hookStmt.A_FA_ZFREE opq z1))) with 112. repeat split; try exact I; first [(unfold boxF in PVS, APS; lia) | blia].
      + intros x Hx. change (Z.of_nat (cells_size (A_icwStmt.zs_cellsA z0 S A_hookStmt.A_FA_ZALLOC
          A_hookStmt.A_FA_ZFREE opq z1))) with 112 in Hx.
        split; [right; right; left; exists (to_ablock bP); split; [apply in_or_app; left; apply in_map; apply in_or_app;
          left; exact HbP|]|].
        * destruct bP as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn in PB1, PB2 |- *. blia.
        * unfold A_hookStmt.hook_XA, PAEF_BLOCK. blia. }
    assert (SSC2 : rw_cells psegs m2 S (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx b5)).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact SSC| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd]. change (Z.of_nat (cells_size (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3
          lc dc b4 nx b5))) with 7176. repeat split; try exact I; blia.
      + intros x Hx. change (Z.of_nat (cells_size (A_icwStmt.is_cellsA pv mode b1 wbits b2 whave b2' W b3 lc dc b4 nx
          b5))) with 7176 in Hx.
        split; [right; right; left; exists (to_ablock (pS, AS, nS)); split; [apply in_or_app; left; apply in_map;
          apply in_or_app; right; exact HSB| cbn; blia]|].
        unfold A_hookStmt.hook_XA, PAEF_BLOCK. unfold boxF in ABKS. lia. }
    assert (PDC2 : rw_cells psegs m2 pd [CB 112 pdj]).
    { eapply (hpres_rw_cellsA AI); [exact HPR| eapply rw_cells_transport; [exact PDC| exact MU1| exact WM1|]|].
      + cbn [disjoint_from fst snd cells_size csize]. repeat split; try exact I; first [(unfold boxF in PDS, ADS; lia) | blia].
      + intros x Hx. cbn [cells_size csize] in Hx.
        split; [right; right; left; exists (to_ablock bD); split; [apply in_or_app; left; apply in_map; apply in_or_app;
          left; exact HbD|]|].
        * destruct bD as [[p1 A1] n1]. unfold ab3_addr, ab3_size in DB1, DB2. cbn in DB1, DB2 |- *. blia.
        * unfold A_hookStmt.hook_XA, PAEF_BLOCK. blia. }
    (* the shadows: their blocks' shadows are pinned across the hook *)
    assert (SHZ2 : shz0 psegs m2 pv 112).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [blia| exact PV8| blia| exact SHZ1|].
      intros a Ha. destruct bP as [[p0 A0] n0]. unfold ab3_addr, ab3_size in PB1, PB2. cbn [fst snd] in PB1, PB2.
      exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p0 A0 n0 a HP1
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbP)))))
                      HP2 (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                                        (in_or_app _ _ _ (or_introl HbP)))))))
                      ltac:(blia))). }
    assert (SHS2 : shz0 psegs m2 S 7176).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [subst S; unfold boxF in ABKS; clear - ABKS; lia| subst S; unfold boxF in A16S; clear - A16S; Z.div_mod_to_equations; lia| lia|
        exact SHS1|].
      intros a Ha.
      exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ pS AS
                      nS a HP1
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror HSB)))))
                      HP2 (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                                        (in_or_app _ _ _ (or_intror HSB)))))))
                      ltac:(blia))). }
    assert (SHD1 : shz0 psegs m1 pd 112).
    { eapply A_icTailA.shz0_munchI; [exact SHD| exact MU1| blia| exact PD8| reflexivity| blia|].
      change (112 / 8) with 14. cbn [disjoint_from fst snd].
      assert (SR : 2147450880 <= shadow_of pd /\ shadow_of pd + 14 <= 17594333495296)
        by (unfold amem_rng, HIGHMEM_LO, SHB in PDR; unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by blia;
            change (2 ^ 3) with 8; clear - PDR PD0; Z.div_mod_to_equations; blia).
      repeat split; try exact I; blia. }
    assert (SHD2 : shz0 psegs m2 pd 112).
    { eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepLawsA.shz0_keepK; [blia| exact PD8| blia| exact SHD1|].
      intros a Ha. destruct bD as [[p1 A1] n1]. unfold ab3_addr, ab3_size in DB1, DB2. cbn [fst snd] in DB1, DB2.
      exact (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_sitesA.shadow_pin_hbA AI _ _ _ _ _ _ _ _ _ _ p1 A1 n1 a HP1
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbD)))))
                      HP2 (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                                        (in_or_app _ _ _ (or_introl HbD)))))))
                      ltac:(blia))). }
    destruct o as [[b g]|].
    2: {
      (* ===== the state's zalloc DENIED: Z_MEM_ERROR ===== *)
      destruct HNB as [-> ->].
      apply (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.ZLiftSplitA.zliftD_runA (amallocD RESV) afreeD req_fa G0
                      (fun hk : zhooks zghost => A_icModelA.icopy_k st None hk) d1 _ _ RNG1 st1 _ _
                      (A_icModelA.icopy_k_runA req_fa G0 st None _ _ _ []))).
      cbn [A_icModelA.ick_log A_icModelA.ick_res A_icModelA.ick_tick zg_log zg_tick app rev].
      apply (implMDA_nolog_retA RESV). cbv beta iota.
      (* zlib 1.4: the failure tail stores NULL to dest->state (the destination's bytes 56 .. 64) *)
      destruct (A_hookF.rw_cells_split_CBA m2 pd 112 56 pdj ltac:(blia) PDC2) as [_ D56a].
      change (pd + Z.of_nat 56) with (pd + 56) in D56a.
      destruct (A_hookF.rw_cells_split_CBA m2 (pd + 56) (112 - 56) 8 (skipn 56 pdj) ltac:(blia) D56a) as [D56b _].
      eapply (A_icF.aicA_za0_ok RNG1 FR fc spZ lo pv pd _ m2 (firstn 8 (skipn 56 pdj)) jk
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
        [exact GEO| exact FP1| exact ST2| exact MI2| unfold A_icStmt.aicA_frame; exact FRM2| exact D56b| exact SHD2| ].
      unfold A_icStmt.aicA_fail_post. intros m3 MU3 WM3 MI3 STF D56'.
      unfold A_icStmt.aicA_ret. intros y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31.
      unfold A_copyCS.copy_postA. cbv beta iota zeta. rewrite USP.
      split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_of_le _ _ _ FPLE1)|].
      do 14 eexists. exists FR, fc, m3, [], [].
      split; [reflexivity|]. split; [exact FRM0|].
      split; [subst d1; reflexivity|].
      split; [subst d1; cbn [d_alloc_n sd_alloc_n]; rewrite m32_smallA by blia; blia|].
      split; [intros b0 []|]. split; [constructor|]. split; [exact I|].
      split.
      { (* the heap: the store lies in the destination's block *)
        refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m2 m3 _ HP2 MU3 WM3 _).
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock bD).
        split; [apply in_or_app; right; apply in_or_app; left; apply in_map; apply in_or_app; left; exact HbD|].
        destruct bD as [[p1 A1] n1]. unfold ab3_addr, ab3_size in DB1, DB2. cbn in DB1, DB2 |- *. blia. }
      split; [exact PSO|].
      split.
      { eapply aef_cells_munchA; [exact AEF2| exact MU3| exact WM3|].
        intros X n HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from fst snd].
        clear - HX PDI. repeat split; try exact I; blia. }
      split; [exact MI3|].
      split.
      { apply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinF.rt_cellsA_eq_on m2 m3 RT2). intros x Hx. apply MU3.
        cbn [outside fst snd]. clear - Hx PDI. split; [blia| exact I]. }
      split; [exact STF|].
      split.
      { unfold A_icwStmt.ICOPY_STK_A, A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AMALLOC_STACK,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK.
        unfold stk_shz0 in SZ02 |- *.
        eapply (shz0_munch_amemA [(pd + 56, pd + 64)] m2 m3);
          [exact SZ02| exact MU3| | blia| clear - SP16; Z.div_mod_to_equations; blia| blia| blia].
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. clear - PDR. unfold amem_rng, HIGHMEM_LO, SHB in *. blia. }
      split.
      { (* the caller's client addresses off the destination: kept by the hook (KEEP2) and by the store *)
        intros a Ha HC NX. destruct (KEEP2 a Ha HC NX) as [E2 W2].
        assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
        split; [| intros X; apply WM3, W2, X].
        rewrite <- E2. apply (munch_keepA _ _ _ _ MU3 Ha). cbn [outside fst snd]. clear - NP. split; [blia| exact I]. }
      split; [cbv [Z_MEM_ERROR]; blia|].
      split; [cbv [Z_MEM_ERROR Z_OK]; blia|]. split; reflexivity. }
    (* ===== the state's zalloc GRANTED: the copy C = A + 32 ===== *)
    destruct HNB as (EB & p & A & -> & ->).
    destruct (HBLK _ (or_introl eq_refl)) as (HDR & (body & BODY) & FRB & FRBS). clear HBLK.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr] in HDR, BODY, FRB, FRBS |- *.
    unfold req_fa, A_hookStmt.HOOK_HDR_A in *.
    change (Z.to_nat (1 * 7176)) with 7176%nat in BODY.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A (32 + 1 * 7176) HP2
                  (or_introl eq_refl))
      as (NBC & (ABKC & N0C & ATPC & A16C) & R1C & R2C & ASHC & WRAC & CHKC & RRGC).
    (* the blocks' placements and shadow-writable windows after the hook *)
    assert (WINC : A_icwKitA.blk_winA RNG1 m2 A (32 + 1 * 7176)) by exact (conj ABKC RRGC).
    assert (WINP : A_icwKitA.blk_winA RNG1 m2 (ab3_addr bP) (ab3_size bP)).
    { destruct bP as [[p0 A0] n0].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p0 A0 n0 HP2
                    (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                              (in_or_app _ _ _ (or_introl HbP))))))))
        as (_ & (B & _) & _ & _ & _ & _ & _ & R).
      exact (conj B R). }
    assert (WIND : A_icwKitA.blk_winA RNG1 m2 (ab3_addr bD) (ab3_size bD)).
    { destruct bD as [[p1 A1] n1].
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p1 A1 n1 HP2
                    (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                              (in_or_app _ _ _ (or_introl HbD))))))))
        as (_ & (B & _) & _ & _ & _ & _ & _ & R).
      exact (conj B R). }
    assert (WINS : A_icwKitA.blk_winA RNG1 m2 AS nS).
    { pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ pS AS nS HP2
                    (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl (in_map to_ablock _ _
                                                                              (in_or_app _ _ _ (or_intror HSB))))))))
        as (_ & (B & _) & _ & _ & _ & _ & _ & R).
      exact (conj B R). }
    (* the grant lies apart from every block of the caller's heap *)
    assert (NEWB : forall bb, In bb (map to_ablock (LB ++ LBL) ++ FK) ->
              OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb
                + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size bb <= A
              \/ A + (32 + 1 * 7176) <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr bb).
    { intros bb Hbb.
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ HP2) as ND.
      cbn [app] in ND. apply List.NoDup_cons_iff in ND.
      assert (NE : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ABHeap p)
                     A (32 + 1 * 7176) <> bb) by (intros E; apply (proj1 ND); rewrite E; exact Hbb).
      pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP2
                    (or_introl eq_refl) (or_intror Hbb) NE) as DJ.
      cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size] in DJ.
      clear - DJ. blia. }
    pose proof (NEWB (to_ablock bP) (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbP))))))
      as APC.
    pose proof (NEWB (to_ablock bD) (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbD))))))
      as ADC.
    pose proof (NEWB (to_ablock (pS, AS, nS))
                  (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_intror HSB)))))) as ASC.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size
      to_ablock fst snd] in APC, ADC, ASC.
    (* the copy's block C = A + 32 *)
    pose proof ABKC as ABKC'.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABKC'.
    assert (BC : A_icStmt.aicA_blk RNG1 lo pv pd (A + 32)).
    { pose proof PB1 as PB1'. pose proof PB2 as PB2'. pose proof DB1 as DB1'. pose proof DB2 as DB2'.
      unfold ab3_addr, ab3_size in PB1', PB2', DB1', DB2'.
      unfold A_icStmt.aicA_blk.
      refine (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ (conj _ _)))))))).
      - clear - ABKC'. blia.
      - clear - A16C. Z.div_mod_to_equations. blia.
      - clear - ABKC' AH. unfold amem_rng, HIGHMEM_LO, SHB. blia.
      - clear - ABKC'. blia.
      - clear - ABKC' LOA LOH. blia.
      - clear - APC PB1' PB2'. blia.
      - clear - ADC DB1' DB2'. blia.
      - eapply rng_sub; [exact FRB| clear; blia| clear; blia].
      - eapply rng_sub; [exact FRBS| |];
          unfold shadow_of, SHB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF;
          rewrite !Z.shiftr_div_pow2 by blia; clear - A16C ABKC'; Z.div_mod_to_equations; blia. }
    assert (BS1 : A_icStmt.aicA_blk RNG1 lo pv pd S).
    { destruct BS as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9).
      refine (conj B1 (conj B2 (conj B3 (conj B4 (conj B5 (conj B6 (conj B7 (conj _ _))))))));
        eapply ITreeAU2.rng_fp_le; eassumption. }
    assert (SCX : S + 7176 <= A + 32 \/ A + 32 + 7176 <= S) by (clear - ASC ES ESZ; blia).
    assert (SHC : shz0 psegs m2 (A + 32) 7176).
    { eapply (shz0_of_ablockA m2 A (32 + 1 * 7176) (A + 32) 7176 ASHC); clear - ABKC' A16C AH; Z.div_mod_to_equations; blia. }
    (* the grant is no client address of the caller's heap *)
    assert (NEWX : forall a, A <= a < A + (32 + 1 * 7176) ->
              ~ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) spZ a).
    { intros a Ha HC. destruct HC as [X|[X|[X|X]]].
      - clear - X Ha ABKC' LOA LOS LOH. blia.
      - destruct X as (iv & Hiv & R). pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. clear - B R Ha ABKC'. blia.
      - destruct X as (bb & Hbb & R). pose proof (NEWB bb Hbb) as DJ. clear - DJ R Ha. blia.
      - destruct X as (a' & Ha' & ->).
        assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [Ha'|[(iv & Hiv & R)|(cls & A1 & n1 & Hin & R)]]; [clear - Ha' AL; blia| |].
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as B.
            pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as B'.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B. clear - B B' R. blia.
          - pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin)
              as (B0 & _ & B).
            cbn in B0, B. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in B0. clear - B0 B R AH. blia. }
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF in Ha.
        rewrite Z.shiftr_div_pow2 in Ha by blia. clear - Ha A47 ABKC'. Z.div_mod_to_equations. blia. }
    clear ZS0 ZS56 ZS64 ZS88 ZSH Q0 Q8 Q12 Q72 Q80 Q104 Q120 Q144 Q152 SMD FR1 ZSH1 SMD1 SHZ1 SHS1 SHD1 HP1 AEF1 UZA
      NBC N0C ATPC R1C R2C WRAC CHKC RRGC NBS ABKS N0S ATPS R1S R2S WRAS CHKS RRGS.
    destruct (is_window_blk st) as [w|] eqn:EW.
    - (* the source has a window: A_icwC (the window's zalloc refused or granted) *)
      exact (A_icwC.winA AI RESV L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 FR fc lo pv pd S W z st z0 z1 pdj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP RV HCI LREL
               AEF SCH AN0 AN2 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF ZSC PV0 PV8 SHZ PVR PVI PVS OPQ
               bP HbP PB1 PB2 SSC SHS pS AS nS HSB ES ESZ MR LCR DCR LDE NXR WR WINF PDC PD8 PD0 SHD PDR PDI PDS bD HbD DB1 DB2
               PDV FSTK FSTKS FIMG FIMGS FPD FPDS FPV FPVS ISC WBE WHE w EW WEQ AL AH TOP47 NZP NZD A16S ASHS APS ADS GEO FP0
               BS m1 jk a4' a5' MU1 WM1 MI1 RT1 ST1 b g d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3'' a4'' a5'' a6'' a7'' t3'
               t4' t5' t6' m2 p ED1 EB A HP2 PSO AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP KEEP2 SZ02 ZSC2 SSC2 PDC2 SHZ2 SHS2 SHD2
               HDR body BODY FRB FRBS ABKC A16C ASHC WINC WINP WIND WINS NEWB APC ADC ASC ABKC' BC BS1 SCX SHC NEWX).
    - (* no window: A_icwB *)
      exact (A_icwB.nowinA AI RESV L RNG d s LB LBL FK HA m ra gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
               s10 s11 t3 t4 t5 t6 FR fc lo pv pd S W z st z0 z1 pdj b1 b2 b2' b3 b4 b5 wb opq mode wbits whave lc dc nx HP RV HCI LREL
               AEF SCH AN0 AN2 CFG IDS MI RT spZ ST LOA LOH LOS SPT SP16 SZ0 RA2 FRM0 U2 U1 UF ZSC PV0 PV8 SHZ PVR PVI PVS OPQ
               bP HbP PB1 PB2 SSC SHS pS AS nS HSB ES ESZ MR LCR DCR LDE NXR WR WINF PDC PD8 PD0 SHD PDR PDI PDS bD HbD DB1 DB2
               PDV FSTK FSTKS FIMG FIMGS FPD FPDS FPV FPVS ISC WBE WHE EW WEQ AL AH TOP47 NZP NZD A16S ASHS APS ADS GEO FP0
               BS m1 jk a4' a5' MU1 WM1 MI1 RT1 ST1 b g d1 st1 RNG1 FPLE1 t0' t1' t2' a1' a2' a3'' a4'' a5'' a6'' a7'' t3'
               t4' t5' t6' m2 p ED1 EB A HP2 PSO AEF2 MI2 ST2 RT2 HPR FRM2 FP1 USP KEEP2 SZ02 ZSC2 SSC2 PDC2 SHZ2 SHS2 SHD2
               HDR body BODY FRB FRBS ABKC A16C ASHC WINC WINP WIND WINS NEWB APC ADC ASC ABKC' BC BS1 SCX SHC NEWX).
  Qed.
End IcwA.
