(*            (shared C5               , rules                ):                             ,                 11-15 text                              (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                2 border Require(s) re-pointed at the twin's D17b/ texts, 23 line(s) changed; nothing else differs *)
(* b2 (                ), seat of             ,             the both image's edition of                    (ASan text md5         , first 8), made by                           with the rules                                 A COMPOSITION, no machine step of its own. What differs from the ASan text, all read off the LAID                      (      's adcA_fail, adcA_fH, adcA_fP, adcA_fW, adcA_fS, adcA_fret): (1) the register file between the failure pieces (dc_jms, mid_pieceC, dc_ostepC, dc_owalkC, fail_tailC's TAIL): s4 .. s11 = the shadow of NS + 96, NS + 5888, NS + 112, the shadow of pv + 80, NS + 16, the shadow of pv + 72, NS + 96, the shadow of NS + 112 (the ASan text: the shadow of pv + 80, NS + 112, the shadow of pv + 72, the shadow of NS + 112, NS + 96, the shadow of NS + 16, NS + 120, NS + 16); fail_tailC's entry file is the both adcA_fail's (s8 = pv + 64 there); (2) the frame has ELEVEN cells and no junk list: mid_pieceC, dc_ostepC and dc_owalkC take v0 v8 v16 v24 v32 v40 v48 v72 v80 and fix the slots 56 / 64 to the shadow of NS + 120 and NS + 120 (the both adcA_fH reads head through them; the ASan text: junk j0, ten words, the slots 72 / 88 fixed); fail_tailC's frame premise, TAIL's and BF6 are the eleven cells of the both adcA_fail; fail_tailC keeps its list j0, now unused, so that its arity is the template's (its citer A_dcAfterBC passes one list to it and to ok_tailC); (3) the both adcA_fail's two exits: the zfree entry has a2 = zfree and a3 = the shadow of NS + 16 (the ASan text: other a-registers), the NULL exit has a0 = dest, a1 = 0 and a3 = the shadow of NS + 16; (4) numbers: the frame 192 (the ASan text: 208), the image range         ; (5) the Requires and whole paths point at the Both texts (          ,                 , DU and the image-free DslSpec texts stay). It stands on EDITION 2 of                      and on                    , ZdInitEndA1, ZdInitEndA2. Other comments are the ASan text's. *)
(*         (ASan arm 12's DCOPY, layer C, r0           ): THE FAILURE TAIL. At pending_buf's zalloc return with some
   array denied: A_copyCS.copy_postA's None branch.             's ZdInitFailA1.fail_tailA shape.
   zlib 1.4 (                 , rewritten on the 1.4 walks): 1.3.1 called deflateEnd(dest) here, and this text ran
   deflateEnd's whole lift (ZdInitEndA2.dend_owalkA). 1.4 frees pending_buf, head, prev, window (each when not NULL)
   and the copy through the SOURCE's zfree, five calls of deflateCopy's own, then writes dest->state := NULL:
   - [dc_ofreeC]: one optional free: at the zfree hook (ZdEndA1W.ade_hfreeA, generic in the registers) when the
     slot holds a block, straight on when it is NULL;
   - [mid_pieceC]: the shape the three middle pieces share (A_dcStmt.adcA_fH / fP / fW, with their S := NS: the
     pieces read the source's struct nowhere); [dc_ostepC]: one middle piece and its optional free;
   - [dc_owalkC]: from the pending_buf slot to the state's zfree return, the replay of the model's frees done
     (ZdInitEndA2's removal lists, as dend_owalkA);
   - [fail_tailC]: A_dcStmt.adcA_fail, the walk, A_dcStmt.adcA_fret, the post.
   The source is read only through its z_stream's two hook words, kept by the frees (its block is listed). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate Api14.
Import -(notations) ZIface DeflateState.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A12_keepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepLawsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_hookStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA1W. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdEndA5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdHeapKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitLibA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcMidC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcKit2C. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_dcRun14A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdInitEndA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import ZdInitEndA2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitModelU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdEndWalkU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require Import A_dcCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA DslPrimD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import LiaTuning.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation al_top := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_top.
#[local] Abbreviation al_U := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.al_U.
#[local] Abbreviation AFREE_PC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC.
#[local] Abbreviation fpk := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation og := (option (aptrA * Z * list byte)).
#[local] Abbreviation ZA0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_za OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
#[local] Abbreviation ZF0 := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.hka_zf OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ZRepA.HKA_FA).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation BITx d := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.aef_bit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_sched32 d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl.DslState.sched_ext (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_cfg d))).

(** the machine between the failure path's pieces: the frame's sp, s0 = the copy NS, s1 = the shadow base, the
    s-registers as A_dcStmt.adcA_fail leaves them *)
Definition dc_jms (pc sp pv NS : Z) (y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : mem) : machine_state :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 192)) y3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) y10 y11 y12 y13 y14 y15 y16 y17
          (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
          (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (NS + 16)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (NS + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112)))
          y28 y29 y30 y31)
     FR (wz pc) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs).

Section FailTail.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).
  #[local] Abbreviation RP := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD (T:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt) (H:=OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj)).
  #[local] Abbreviation replay := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.replayD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.amallocD RESV) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.afreeD).
  #[local] Abbreviation apres := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aheap_pres CI).

  (* ===================================================================== *)
  (** ** one optional free *)

  (** a slot's pointer is a word; a slot with a block is not NULL *)
  Lemma oval_factsC : forall (Lay : alayout) (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) stm (LO LBL : list ablk3) (FK : list ablock) (m : mem)
      (bl : list (N * (aptrA * Z))) (o : option (N * ablk3)),
    AHEAPa Lay RNG stm (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot bl LBL o ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o < 2^64 /\ (o <> None -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o <> 0).
  Proof.
    intros Lay RNG stm LO LBL FK m bl [[i k]|] HA OS; cbn [oval oslot] in *;
      [| split; [lia| intros X; exfalso; apply X; reflexivity]].
    pose proof (LibRepAP.bmapA_In _ _ _ _ OS) as IN.
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ k HA (ZdEndA5.In_LBL_heapA LO LBL FK k IN)) as (BK & BN & BT & _).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
    pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX in AHI. unfold HOOK_HDR_A.
    split; [destruct BK as [[B1 _]|[B1 _]]; lia| intros _; destruct BK as [[B1 _]|[B1 _]]; lia].
  Qed.

  Lemma dc_ofreeC : forall (Lay : alayout) (RNGs RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3)
      (FK : list ablock) (m1 m : mem) (sp lo NS RA : Z) (o : option (N * ablk3)) (rest : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev)
      (gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop),
    fpk Lay RNGs RNG ->
    AHEAPa Lay RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL o ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp mod 16 = 0 -> sp <= al_top Lay ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) ->
    In [AFREE_PC; RA] (al_U Lay) -> 4096 <= RA < 2^63 -> RA mod 2 = 0 -> RA <> AFREE_PC ->
    0 <= NS <= sp - 192 ->
    apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) (sp - 192) m1 m ->
    (forall (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m' : mem)
            (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       fpk Lay RNGs RNG' ->
       AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
       apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 192) m1 m' ->
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))) st' Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) z5 z6 z7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) z10 z11 z12 z13 z14 z15 z16 z17
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) FR (wz RA) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o <> 0 -> forall (t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) ++ rest) d) st Q
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz RA) (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) a0 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o)) a2 a3 a4 a5 a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o = 0 -> forall (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) ++ rest) d) st Q
            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR r1 (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) z5 z6 z7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) z10 z11 z12 z13 z14 z15 z16 z17
                     s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) FR (wz RA) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))).
  Proof.
    intros Lay RNGs RNG d st LO LBL FK m1 m sp lo NS RA o rest gp s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc Q
      LE HA LR OS MI ST LOA LOS SP16 STOP FSTK U2 RAR RA2 RAN NSR KP K.
    unfold A_dcMidC.DC_STACK_C in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_layout AI _ _ _ _ _ HA)
      as (_ & _ & TOP47 & _ & _ & _ & _ & _).
    destruct (oval_factsC Lay RNG _ LO LBL FK m _ o HA OS) as [OVR OVN].
    destruct o as [[i k]|]; cbn [oids oval oslot map app] in *.
    - split; [| intros Z0; exfalso; apply OVN; [discriminate| exact Z0]].
      intros _ t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
      eapply (ZdEndA1W.ade_hfreeA AI RESV Lay RNG d st LO LBL FK m);
        [exact HA| exact LR| exact OS| exact MI| exact ST| exact LOA
        | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
        | clear - SP16; Z.div_mod_to_equations; lia
        | lia
        | rewrite unsigned_lit by lia; exact U2
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit by lia; lia
        | rewrite unsigned_lit by lia; exact RAN
        | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact FSTK|];
          apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia
        | ].
      intros RNG' st' m' t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE' HA' SOE MI' ST' KP'.
      rewrite ret_pc_even by lia.
      pose proof (K RNG' st' m' (wz RA) t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE LE')) as K1.
      rewrite lremsA_one, bremsA_one in K1.
      exact (K1 HA' SOE MI' ST' (ZdEndA5.apres_stepA AI LO i (d_blocks d) LBL FK (sp - 192) m1 m m' KP KP')).
    - split; [intros NZ; exfalso; apply NZ; reflexivity|].
      intros _ r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31.
      pose proof (K RNG st m r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 LE HA eq_refl MI ST KP) as K1.
      cbn [bremsA lremsA] in K1. rewrite A_hookF.sd_blocks_idA in K1. exact K1.
  Qed.

  (* ===================================================================== *)
  (** ** the facts a failure-path piece asks, at a memory after some frees *)

  Lemma dc_factsC : forall (Lay : alayout) (RNGs RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) stm (LO LBL : list ablk3) (FK : list ablock)
      (m1 m : mem) (sp lo pv pd NS : Z) (bz kv kS : ablk3),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) -> fpk Lay RNGs RNG ->
    AHEAPa Lay RNG stm (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top Lay ->
    In bz LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    In kv LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
    In kS LBL -> NS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
    apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) (sp - 192) m1 m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG sp pv pd /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG NS NS
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS 5968
    /\ (forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 A cs -> sp - 192 <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= 2^47 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs)
    /\ (forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 A cs -> pv <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= pv + 112 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs)
    /\ (forall A cs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 A cs -> NS <= A -> A + Z.of_nat (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size cs) <= NS + 5968 ->
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A cs).
  Proof.
    intros Lay RNGs RNG stm LO LBL FK m1 m sp lo pv pd NS bz kv kS GEO SGN FIMG FSTK LE HA LOA LOS STOP INZ Z1 Z2
      IKV KV1 KV2 INS ES SSZ KP.
    unfold A_dcMidC.DC_STACK_C in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    pose proof SGN as (NS0 & NS8 & NSR & NSS & NSI & NSV & NSD).
    unfold amem_rng, SHB, HIGHMEM_LO, A_dcStmt.DC_SIZE in PVR, NSR, PDR.
    pose proof (ZdEndA5.In_LO_heapA LO LBL FK bz INZ) as IZ'. pose proof (ZdEndA5.In_LO_heapA LO LBL FK kv IKV) as IV'.
    pose proof (ZdEndA5.In_LBL_heapA LO LBL FK kS INS) as IS'.
    destruct (A_dcMidC.blk_rangeC AI Lay RNG _ _ m kv pv 112 HA IV' KV1 KV2 ltac:(lia) PV8 ltac:(reflexivity))
      as (RSV & WSV & _ & ZSV & _ & _ & _ & SSV).
    destruct (A_dcMidC.blk_rangeC AI Lay RNG _ _ m bz pd 112 HA IZ' Z1 Z2 ltac:(lia) PD8 ltac:(reflexivity))
      as (RSD & WSD & _ & _ & _ & _ & _ & SSD).
    destruct (A_dcMidC.blk_rangeC AI Lay RNG _ _ m kS NS 5968 HA IS' ltac:(lia) ltac:(lia) ltac:(lia) NS8
                ltac:(reflexivity)) as (RNS & WNS & _ & ZNS & _ & _ & _ & SNS).
    change (112 / 8) with 14 in SSV, SSD. change (5968 / 8) with 746 in SNS.
    split.
    { unfold A_dcStmt.adcA_fp, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK, HIGHMEM_LO in GHL.
      refine (conj _ (conj _ (conj RSV (conj SSV (conj RSD (conj SSD (conj WSV WSD))))))).
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE| exact FIMG|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
      - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk;
          [exact LE| eapply rng_sub; [exact FSTK| lia| lia]|].
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm. lia. }
    split; [unfold A_dcStmt.adcA_sfp, A_dcStmt.DC_SIZE; exact (conj RNS (conj SNS (conj RNS (conj SNS (conj WNS WNS)))))|].
    split; [exact ZSV|]. split; [exact ZNS|].
    split; [intros A cs RW L1 L2; eapply (ZdEndA2.rw_cells_pres_stkA AI); [exact KP| exact RW| lia| exact L1| exact L2]|].
    split.
    - intros A cs RW L1 L2. eapply (ZdEndA2.rw_cells_pres_blkA AI); [exact KP| exact RW| exact IV'| ..];
        destruct kv as [[pk Ak] nk]; unfold ab3_addr, ab3_size in KV1, KV2; cbn in KV1, KV2 |- *; lia.
    - intros A cs RW L1 L2. eapply (ZdEndA2.rw_cells_pres_blkA AI); [exact KP| exact RW| exact IS'| ..];
        destruct kS as [[pk Ak] nk]; unfold ab3_addr, ab3_size in ES, SSZ; cbn in ES, SSZ |- *; lia.
  Qed.

  (* ===================================================================== *)
  (** ** the middle pieces (head, prev, window) in one shape *)

  Definition mid_pieceC (RAp RAn : Z) (fld : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs -> Z) : Prop :=
    forall (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv pd NS : Z) (Q : machine_state -> Prop) (m : mem)
           (zf opq : Z) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
           (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
           (y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG sp pv pd ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG NS NS ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
        x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz zf)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz opq)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m pv 112 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.DC_SIZE ->
      0 < zf < 2 ^ 64 -> zf mod 2 = 0 -> 0 <= opq < 2 ^ 64 -> 0 <= fld c < 2 ^ 64 ->
      (fld c <> 0 ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz RAn) (wz (sp - 192)) y3 (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB)
                    (wz opq) (wz (fld c)) (wz zf) y13 y14 y15 y16 y17
                    (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96))) (wz (NS + 5888))
                    (wz (NS + 112)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (NS + 16)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72)))
                    (wz (NS + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112))) y28 y29 y30 y31)
               F (wz zf) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
      (fld c = 0 -> forall a0 : word,
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (dc_jms RAn sp pv NS y1 y3 y5 y6 y7 a0 (wz 0) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F fc m)) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q (dc_jms RAp sp pv NS y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 F fc m).

  Lemma mid_fHC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fH -> mid_pieceC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FB OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd.
  Proof.
    intros H RNG F fc sp lo pv pd NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2.
    unfold dc_jms in *.
    exact (H RNG F fc sp lo pv pd NS NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             y1 y3 (wz RATP_A) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
             G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2).
  Qed.

  Lemma mid_fPC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fP -> mid_pieceC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FH OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv.
  Proof.
    intros H RNG F fc sp lo pv pd NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2.
    unfold dc_jms in *.
    exact (H RNG F fc sp lo pv pd NS NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 (wz (shadow_of (NS + 120))) (wz (NS + 120)) v72 v80
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             y1 y3 (wz RATP_A) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
             G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2).
  Qed.

  Lemma mid_fWC : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fW -> mid_pieceC OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FP OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FW OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win.
  Proof.
    intros H RNG F fc sp lo pv pd NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2.
    unfold dc_jms in *.
    exact (H RNG F fc sp lo pv pd NS NS Q m zf opq c v0 v8 v16 v24 v32 v40 v48 (wz (shadow_of (NS + 120))) (wz (NS + 120)) v72 v80
             x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
             y1 y3 (wz RATP_A) y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
             G1 G2 G3 G4 G5 G6 G7 G8 G9 G10 G11 G12 G13 G14 G15 G16 K1 K2).
  Qed.

  (** one middle piece and its optional free *)
  Lemma dc_ostepC : forall (RAp RAn : Z) (fld : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs -> Z), mid_pieceC RAp RAn fld ->
    forall (Lay : alayout) (RNGs RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock)
           (m1 m : mem) (sp lo pv pd NS : Z) (o : option (N * ablk3)) (iS : N) (bz kv kS : ablk3) (rest : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.zev)
           (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
           (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
           (y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word)
           (FR : bvmap 5 word) (fc : bv 32) (Q : unit * DS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint -> machine_state -> Prop),
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) -> fpk Lay RNGs RNG ->
      AHEAPa Lay RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL o -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL iS = Some kS ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top Lay ->
      In [AFREE_PC; RAn] (al_U Lay) -> 4096 <= RAn < 2^63 -> RAn mod 2 = 0 -> RAn <> AFREE_PC ->
      In bz LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
      In kv LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
      NS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
      apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) (sp - 192) m1 m ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48)
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
        x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZF0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m1 NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) -> fld c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval o ->
      (forall (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (m' : mem)
              (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
         fpk Lay RNGs RNG' ->
         AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) ->
         apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 192) m1 m' ->
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG' (replay rest (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))) st' Q
           (dc_jms RAn sp pv NS r1 gp z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 FR fc m')) ->
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oids o) ++ rest) d) st Q
        (dc_jms RAp sp pv NS y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR fc m).
  Proof.
    intros RAp RAn fld PIECE Lay RNGs RNG d st LO LBL FK m1 m sp lo pv pd NS o iS bz kv kS rest c v0
      v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 FR fc Q
      GEO SGN FIMG FSTK LE HA LR OS BS MI ST LOA LOS STOP U2 RAR RA2 RAN INZ Z1 Z2 IKV KV1 KV2 ES SSZ KP FRM ZFC OPC NC
      EF K.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof LOS as LOS'. unfold A_dcMidC.DC_STACK_C in LOS'.
    pose proof GEO as (_ & SP16 & SP47 & _).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    destruct (dc_factsC Lay RNGs RNG _ LO LBL FK m1 m sp lo pv pd NS bz kv kS GEO SGN FIMG FSTK LE HA LOA LOS STOP INZ
                Z1 Z2 IKV KV1 KV2 INS ES SSZ KP) as (FP & SFP & ZSV & ZNS & KSTK & KPV & KNS).
    destruct (oval_factsC Lay RNG _ LO LBL FK m _ o HA OS) as [OVR _].
    assert (NSR : 0 <= NS <= sp - 192).
    { destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ kS HA (ZdEndA5.In_LBL_heapA LO LBL FK kS INS)) as (BK & BN & BT & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      destruct BK as [[B1 _]|[B1 _]]; lia. }
    destruct (dc_ofreeC Lay RNGs RNG d st LO LBL FK m1 m sp lo NS RAn o rest gp
                (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
                (wz (shadow_of (pv + 80))) (wz (NS + 16)) (wz (shadow_of (pv + 72))) (wz (NS + 96)) (wz (shadow_of (NS + 112)))
                FR fc Q LE HA LR OS MI ST LOA LOS SP16 STOP FSTK U2 RAR RA2 RAN NSR KP K) as [T1 T2].
    unfold dc_jms. apply A_zallocA.implMDA_prefix.
    eapply (PIECE RNG FR fc sp lo pv pd NS _ m ZF0 0 c v0 v8 v16 v24 v32 v40 v48 v72 v80
              x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
              y1 gp y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
      [exact GEO| exact SGN| exact FP| exact SFP| exact ST| exact MI
      | unfold A_dcStmt.adcA_frame in FRM |- *; exact (KSTK _ _ FRM ltac:(lia) ltac:(cbn; lia))
      | exact (KPV _ _ ZFC ltac:(lia) ltac:(cbn; lia))| exact (KPV _ _ OPC ltac:(lia) ltac:(cbn; lia))
      | exact ZSV| exact (KNS _ _ NC ltac:(lia) ltac:(rewrite A_dcKitA.dc_cells_sizeZA; lia))
      | exact ZNS
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; lia
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; reflexivity
      | lia
      | rewrite EF; exact OVR
      | intros NZ; apply evtF_done; rewrite EF in NZ |- *; exact (T1 NZ y5 y6 y7 (wz 0) (wz ZF0) y13 y14 y15 y16 y17 y28 y29 y30 y31)
      | intros Z0 a0; apply evtF_done; rewrite EF in Z0; unfold dc_jms;
        exact (T2 Z0 y1 y5 y6 y7 a0 (wz 0) y12 y13 y14 y15 y16 y17 y28 y29 y30 y31) ].
  Qed.

  (* ===================================================================== *)
  (** ** the walk: from the pending_buf slot to the state's zfree return *)

  Hypothesis FHH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fH.
  Hypothesis FPH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fP.
  Hypothesis FWH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fW.
  Hypothesis FSH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fS.

  (** what holds at the state's zfree return *)
  Definition dc_wpostC (Lay : alayout) (RNGs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3) (FK : list ablock)
      (m : mem) (sp lo pv NS : Z) (F : list N) (gp : word) (FR : bvmap 5 word) (fc : bv 32)
      (pr : unit * DS) (st' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (RNG' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (ms' : machine_state) : Prop :=
    snd pr = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d))
    /\ fpk Lay RNGs RNG' /\
    exists (m' : mem) (r1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 : word),
      ms' = dc_jms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FS sp pv NS r1 gp u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 FR fc m'
      /\ AHEAPa Lay RNG' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st') (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) m'
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_so st /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo (sp - 192) /\ rt_cellsA m'
      /\ apres (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lremsA F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL) ++ FK) (sp - 192) m m'.

  Lemma dc_owalkC : forall (Lay : alayout) (RNGs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LO LBL : list ablk3)
      (FK : list ablock) (m : mem) (sp lo pv pd NS : Z) (bz kv kS : ablk3) (iS : N)
      (oP oH oR oW : option (N * ablk3)) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (v0 v8 v16 v24 v32 v40 v48 v72 v80 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp : word) (FR : bvmap 5 word) (fc : bv 32),
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd NS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNGs lo (al_top Lay - lo) ->
    AHEAPa Lay RNGs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.psa_m st) (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (LO ++ LBL) ++ FK) m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL ->
    List.NoDup (map fst (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 192) -> rt_cellsA m ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top Lay ->
    Forall (fun r => In [AFREE_PC; r] (al_U Lay)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKit2C.dc_frasC ->
    In bz LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    In kv LO -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
    NS = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + 32 + 5968 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kS + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kS ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.bmapA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL iS = Some kS -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oP -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oH ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oslot (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL oW ->
    List.NoDup (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v8) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v16) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v24) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v40) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v48)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 120)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (NS + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v72) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 v80)
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZF0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oH -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oR -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oW ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oP <> 0 -> forall (t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNGs (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS)) d) st
         (dc_wpostC Lay RNGs d st LO LBL FK m sp lo pv NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) gp FR fc)
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FB) (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) t0 t1 t2 (wz NS) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) a0 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oP))
                  a2 a3 a4 a5 a6 a7
                  (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
                  (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (NS + 16)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (NS + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (NS + 112)))
                  t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.A_FA_ZFREE) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)))
    /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.oval oP = 0 -> forall (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNGs (replay (map OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS)) d) st
            (dc_wpostC Lay RNGs d st LO LBL FK m sp lo pv NS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitEndDefsA.ofrees oP oH oR oW iS) gp FR fc)
            (dc_jms OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_FB sp pv NS r1 gp z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 FR fc m)).
  Proof.
    intros Lay RNGs d st LO LBL FK m sp lo pv pd NS bz kv kS iS oP oH oR oW c v0 v8 v16 v24 v32 v40 v48 v72 v80
      x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 gp FR fc
      GEO SGN FIMG FSTK HA LR NDB MI ST RT LOA LOS STOP TRS INZ Z1 Z2 IKV KV1 KV2 ES SSZ BS OP OH OR OW NDF
      FRM ZFC OPC NC EH EP EW.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI. unfold ATOP_MAX, ATOP_MIN in ALO, AHI.
    pose proof LOS as LOS'. unfold A_dcMidC.DC_STACK_C in LOS'.
    pose proof GEO as (_ & SP16 & SP47 & _).
    (* the five free traces and return addresses *)
    rewrite Forall_forall in TRS.
    assert (T1 : In [AFREE_PC; A_dcStmt.A_DC_RA_FB] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T2 : In [AFREE_PC; A_dcStmt.A_DC_RA_FH] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T3 : In [AFREE_PC; A_dcStmt.A_DC_RA_FP] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T4 : In [AFREE_PC; A_dcStmt.A_DC_RA_FW] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    assert (T5 : In [AFREE_PC; A_dcStmt.A_DC_RA_FS] (al_U Lay)) by (apply TRS; unfold A_dcKit2C.dc_frasC; cbn; tauto).
    clear TRS.
    assert (RR1 : 4096 <= A_dcStmt.A_DC_RA_FB < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FB mod 2 = 0 /\ A_dcStmt.A_DC_RA_FB <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FB, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR2 : 4096 <= A_dcStmt.A_DC_RA_FH < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FH mod 2 = 0 /\ A_dcStmt.A_DC_RA_FH <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FH, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR3 : 4096 <= A_dcStmt.A_DC_RA_FP < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FP mod 2 = 0 /\ A_dcStmt.A_DC_RA_FP <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FP, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR4 : 4096 <= A_dcStmt.A_DC_RA_FW < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FW mod 2 = 0 /\ A_dcStmt.A_DC_RA_FW <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FW, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    assert (RR5 : 4096 <= A_dcStmt.A_DC_RA_FS < 2 ^ 63 /\ A_dcStmt.A_DC_RA_FS mod 2 = 0 /\ A_dcStmt.A_DC_RA_FS <> AFREE_PC)
      by (unfold A_dcStmt.A_DC_RA_FS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; vm_compute; repeat split; congruence).
    destruct RR1 as (RA1 & RB1 & RC1). destruct RR2 as (RA2 & RB2 & RC2). destruct RR3 as (RA3 & RB3 & RC3).
    destruct RR4 as (RA4 & RB4 & RC4). destruct RR5 as (RA5 & RB5 & RC5).
    (* the ids: each slot's id is not among those freed before it, nor is the state's *)
    unfold ofrees in NDF.
    assert (AP2 : forall i k, oH = Some (i, k) -> ~ In i (oids oP)).
    { apply (oslot_apartA (oids oP) oH (oids oR ++ oids oW ++ [iS])). exact NDF. }
    assert (AP3 : forall i k, oR = Some (i, k) -> ~ In i (oids oP ++ oids oH)).
    { apply (oslot_apartA (oids oP ++ oids oH) oR (oids oW ++ [iS])). rewrite <- app_assoc. exact NDF. }
    assert (AP4 : forall i k, oW = Some (i, k) -> ~ In i ((oids oP ++ oids oH) ++ oids oR)).
    { apply (oslot_apartA ((oids oP ++ oids oH) ++ oids oR) oW [iS]). rewrite <- !app_assoc. exact NDF. }
    assert (AP5 : ~ In iS (((oids oP ++ oids oH) ++ oids oR) ++ oids oW)).
    { intros IS. apply (nodup_app_apartA (((oids oP ++ oids oH) ++ oids oR) ++ oids oW) [iS] iS); [| exact IS| left; reflexivity].
      rewrite <- !app_assoc. exact NDF. }
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS) as INS.
    assert (NSR : 0 <= NS <= sp - 192).
    { destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ kS HA (ZdEndA5.In_LBL_heapA LO LBL FK kS INS)) as (BK & BN & BT & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in BK.
      destruct BK as [[B1 _]|[B1 _]]; lia. }
    replace (map ZF (ofrees oP oH oR oW iS))
      with (map ZF (oids oP) ++ map ZF (oids oH) ++ map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS])
      by (unfold ofrees; rewrite !map_app; reflexivity).
    (* -- pending_buf *)
    apply (dc_ofreeC Lay RNGs RNGs d st LO LBL FK m m sp lo NS A_dcStmt.A_DC_RA_FB oP
             (map ZF (oids oH) ++ map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS]) gp
             (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (NS + 96))) (wz (NS + 5888)) (wz (NS + 112))
             (wz (shadow_of (pv + 80))) (wz (NS + 16)) (wz (shadow_of (pv + 72))) (wz (NS + 96)) (wz (shadow_of (NS + 112)))
             FR fc _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_refl Lay RNGs) HA LR OP MI ST LOA LOS SP16 STOP
             FSTK T1 RA1 RB1 RC1 NSR (apres_reflA AI _ _ m)).
    intros RNG1 st1 m2 r1 u5 u6 u7 u10 u11 u12 u13 u14 u15 u16 u17 u28 u29 u30 u31 LE1 HA2 SO2 MI2 ST2 KP2.
    set (bl := d_blocks d) in *.
    (* -- head *)
    pose proof (lbl_relA_rems (oids oP) bl LBL LR) as LR1.
    pose proof (NoDup_bremsA (oids oP) bl NDB) as ND1.
    assert (OH1 : oslot (bremsA (oids oP) bl) (lremsA (oids oP) bl LBL) oH) by (apply oslot_rems; assumption).
    assert (BS1 : bmapA (bremsA (oids oP) bl) (lremsA (oids oP) bl LBL) iS = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5.
      apply in_or_app; left. apply in_or_app; left. apply in_or_app; left. exact X. }
    eapply (dc_ostepC A_dcStmt.A_DC_RA_FB A_dcStmt.A_DC_RA_FH c_hd (mid_fHC FHH) Lay RNGs RNG1 _ st1 LO _ FK m m2
              sp lo pv pd NS oH iS bz kv kS (map ZF (oids oR) ++ map ZF (oids oW) ++ map ZF [iS]) c v0
              v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [exact GEO| exact SGN| exact FIMG| exact FSTK| exact LE1| exact HA2
      | rewrite ZdEndA4.d_blocks_sdA; exact LR1| rewrite ZdEndA4.d_blocks_sdA; exact OH1
      | rewrite ZdEndA4.d_blocks_sdA; exact BS1
      | exact MI2| exact ST2| exact LOA| exact LOS| exact STOP| exact T2| exact RA2| exact RB2| exact RC2
      | exact INZ| exact Z1| exact Z2| exact IKV| exact KV1| exact KV2| exact ES| exact SSZ
      | exact KP2| exact FRM| exact ZFC| exact OPC| exact NC| exact EH| ].
    intros RNG2 st2 m3 r2 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 LE2 HA3 SO3 MI3 ST3 KP3.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA3, KP3.
    (* -- prev *)
    pose proof (lbl_relA_rems (oids oP ++ oids oH) bl LBL LR) as LR2.
    pose proof (NoDup_bremsA (oids oP ++ oids oH) bl NDB) as ND2.
    assert (OR2 : oslot (bremsA (oids oP ++ oids oH) bl) (lremsA (oids oP ++ oids oH) bl LBL) oR)
      by (apply oslot_rems; assumption).
    assert (BS2 : bmapA (bremsA (oids oP ++ oids oH) bl) (lremsA (oids oP ++ oids oH) bl LBL) iS = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5.
      apply in_or_app; left. apply in_or_app; left. exact X. }
    eapply (dc_ostepC A_dcStmt.A_DC_RA_FH A_dcStmt.A_DC_RA_FP c_prv (mid_fPC FPH) Lay RNGs RNG2 _ st2 LO _ FK m m3
              sp lo pv pd NS oR iS bz kv kS (map ZF (oids oW) ++ map ZF [iS]) c v0
              v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [exact GEO| exact SGN| exact FIMG| exact FSTK| exact LE2| exact HA3
      | rewrite ZdEndA4.d_blocks_sdA; exact LR2| rewrite ZdEndA4.d_blocks_sdA; exact OR2
      | rewrite ZdEndA4.d_blocks_sdA; exact BS2
      | exact MI3| exact ST3| exact LOA| exact LOS| exact STOP| exact T3| exact RA3| exact RB3| exact RC3
      | exact INZ| exact Z1| exact Z2| exact IKV| exact KV1| exact KV2| exact ES| exact SSZ
      | exact KP3| exact FRM| exact ZFC| exact OPC| exact NC| exact EP| ].
    intros RNG3 st3 m4 r3 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x28' x29' x30' x31' LE3 HA4 SO4 MI4 ST4 KP4.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA4, KP4.
    (* -- window *)
    pose proof (lbl_relA_rems ((oids oP ++ oids oH) ++ oids oR) bl LBL LR) as LR3.
    pose proof (NoDup_bremsA ((oids oP ++ oids oH) ++ oids oR) bl NDB) as ND3.
    assert (OW3 : oslot (bremsA ((oids oP ++ oids oH) ++ oids oR) bl) (lremsA ((oids oP ++ oids oH) ++ oids oR) bl LBL) oW)
      by (apply oslot_rems; assumption).
    assert (BS3 : bmapA (bremsA ((oids oP ++ oids oH) ++ oids oR) bl) (lremsA ((oids oP ++ oids oH) ++ oids oR) bl LBL) iS
                  = Some kS).
    { rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| | exact LR]. intros X. apply AP5. apply in_or_app; left. exact X. }
    eapply (dc_ostepC A_dcStmt.A_DC_RA_FP A_dcStmt.A_DC_RA_FW c_win (mid_fWC FWH) Lay RNGs RNG3 _ st3 LO _ FK m m4
              sp lo pv pd NS oW iS bz kv kS (map ZF [iS]) c v0
              v8 v16 v24 v32 v40 v48 v72 v80 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27);
      [exact GEO| exact SGN| exact FIMG| exact FSTK| exact LE3| exact HA4
      | rewrite ZdEndA4.d_blocks_sdA; exact LR3| rewrite ZdEndA4.d_blocks_sdA; exact OW3
      | rewrite ZdEndA4.d_blocks_sdA; exact BS3
      | exact MI4| exact ST4| exact LOA| exact LOS| exact STOP| exact T4| exact RA4| exact RB4| exact RC4
      | exact INZ| exact Z1| exact Z2| exact IKV| exact KV1| exact KV2| exact ES| exact SSZ
      | exact KP4| exact FRM| exact ZFC| exact OPC| exact NC| exact EW| ].
    intros RNG4 st4 m5 r4 q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17 q28 q29 q30 q31 LE4 HA5 SO5 MI5 ST5 KP5.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite <- bremsA_app in *. rewrite <- lremsA_app in HA5, KP5.
    set (F4 := ((oids oP ++ oids oH) ++ oids oR) ++ oids oW) in *.
    (* -- the state *)
    pose proof (lbl_relA_rems F4 bl LBL LR) as LR4.
    assert (BS4 : bmapA (bremsA F4 bl) (lremsA F4 bl LBL) iS = Some kS)
      by (rewrite LibRepAP.bmapA_rems; [exact BS| exact NDB| exact AP5| exact LR]).
    pose proof (LibRepAP.bmapA_In _ _ _ _ BS4) as INS4.
    destruct (dc_factsC Lay RNGs RNG4 _ LO _ FK m m5 sp lo pv pd NS bz kv kS GEO SGN FIMG FSTK LE4 HA5 LOA LOS STOP INZ
                Z1 Z2 IKV KV1 KV2 INS4 ES SSZ KP5) as (FP4 & SFP4 & ZSV4 & _ & _ & KPV4 & _).
    unfold dc_jms. apply A_zallocA.implMDA_prefix.
    eapply (FSH RNG4 FR fc sp lo pv pd NS NS _ m5 ZF0 0 r4 gp (wz RATP_A) q5 q6 q7 q10 q11 q12 q13 q14 q15 q16 q17
              q28 q29 q30 q31);
      [exact GEO| exact SGN| exact FP4| exact SFP4| exact ST5| exact MI5
      | exact (KPV4 _ _ ZFC ltac:(lia) ltac:(cbn; lia))| exact (KPV4 _ _ OPC ltac:(lia) ltac:(cbn; lia))| exact ZSV4
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; lia
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; reflexivity
      | lia| ].
    apply evtF_done.
    subst NS. unfold HOOK_HDR_A in *.
    cbn [map].
    eapply (ZdEndA1W.ade_hfreeA AI RESV Lay RNG4 _ st4 LO _ FK m5);
      [exact HA5| rewrite ZdEndA4.d_blocks_sdA; exact LR4| rewrite ZdEndA4.d_blocks_sdA; exact BS4| exact MI5| exact ST5
      | exact LOA
      | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_STACK; lia
      | clear - SP16; Z.div_mod_to_equations; lia
      | lia
      | rewrite unsigned_lit by lia; exact T5
      | rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; lia
      | rewrite unsigned_lit by lia; exact RC5
      | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE4| exact FSTK|];
        apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_atop; lia
      | ].
    intros RNG5 st5 m6 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' LE5 HA6 SO6 MI6 ST6 KP6.
    rewrite ?ZdEndA4.d_blocks_sdA, ?ZdEndA4.sd_blocks_sdA in *.
    rewrite ret_pc_even by lia.
    cbn [ZHooksD.replayD]. apply A_zallocA.implMDA_retD. apply evtF_done.
    pose proof (ZdEndA5.apres_stepA AI LO iS (bremsA F4 bl) (lremsA F4 bl LBL) FK (sp - 192) m m5 m6 KP5 KP6) as KPF.
    assert (EF : ofrees oP oH oR oW iS = F4 ++ [iS]) by (unfold ofrees; subst F4; rewrite <- !app_assoc; reflexivity).
    assert (EB : bremsA (ofrees oP oH oR oW iS) bl = blk_remove iS (bremsA F4 bl))
      by (rewrite EF, bremsA_app, bremsA_one; reflexivity).
    assert (EL : lremsA (ofrees oP oH oR oW iS) bl LBL = lremA iS (bremsA F4 bl) (lremsA F4 bl LBL))
      by (rewrite EF, lremsA_app; reflexivity).
    unfold dc_wpostC. cbn [snd]. fold bl. rewrite EB, EL.
    split; [reflexivity|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_trans _ _ _ _ LE4 LE5)|].
    exists m6, (wz A_dcStmt.A_DC_RA_FS), t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6'.
    split; [reflexivity|].
    split; [exact HA6|].
    split; [rewrite SO6, SO5, SO4, SO3, SO2; reflexivity|].
    split; [exact MI6|]. split; [exact ST6|].
    split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsHeapA.rt_cellsA_heap AI _ _ _ _ _ _ _ _ _ _ HA HA6 RT)|].
    exact KPF.
  Qed.

  (* ===================================================================== *)
  (** ** the tail *)

  Hypothesis FAILH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fail.
  Hypothesis FRETH : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fret.

  Theorem fail_tailC : forall (L : alayout) (RNG0 RNG5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (d : DS) (ps0 ps5 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.ModelA.PStateA) (LB LBL : list ablk3)
      (FK : list ablock) (m m5 : mem) (HA : Z -> option Z) (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm) (ds : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.deflate_state)
      (ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
      (lo sp pv pd S : Z) (p0 : aptrA) (A0 szW szH szB : Z) (ow op oh ob : og) (c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dcs) (j0 pdj : list byte)
      (bz kv : ablk3) (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    (* the model: the state granted, some array denied *)
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) = false -> BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ow ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA op ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA oh ->
    BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ob ->
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ow || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA op || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA oh || OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.isnoneA ob)%bool = true ->
    0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d + 5 < 2^31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmSpecA.ids_ok (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.lbl_relA (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d) LBL -> 32 <= szW -> 32 <= szH -> 32 <= szB ->
    (* the frame and the call's geometry; free's unwinder traces;          's statics *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_geo sp lo pv pd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sgeo sp lo pv pd (A0 + 32) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_fp RNG5 sp pv pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_sfp RNG5 S (A0 + 32) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.ATOP + 4096 <= lo -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= lo -> lo + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C <= sp -> sp <= al_top L -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.FP.frm0 fc ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 lo (al_top L - lo) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG0 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) ->
    Forall (fun r => In [AFREE_PC; r] (al_U L)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcKit2C.dc_frasC ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_hookStmt.hook_ciA CI ->
    In bz LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz <= pd -> pd + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr bz + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size bz ->
    (* the source's z_stream in a block of the caller's arena: its two hook words and its footprint across the frees *)
    In kv LB -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv <= pv -> pv + 112 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_addr kv + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.ab3_size kv ->
    (* the state at pending_buf's zalloc return *)
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.midC AI L RNG0 RNG5 ps0 ps5 LB LBL FK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.nl5A ow op oh ob p0 A0 szW szH szB) m m5 sp lo pd ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.VmRepA.aef_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_BLOCK OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.PAEF_EXT m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.adcA_frame sp m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 5896)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 5896)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 132)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 80)))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 132)))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 80))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pv)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 120))))
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz (A0 + 32 + 120))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz S)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz pd))
      ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pd [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 112 pdj] ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 72) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz ZF0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (pv + 80) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 (wz 0)] -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 pv 112 ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m5 (A0 + 32) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.dc_cells c) ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_win c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA ow -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_prv c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA op -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd.A_dcCells.c_hd c = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA oh ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ImplA.implMDA RNG5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (RP (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                   (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdEndWalkU.oZF (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.ob (BITx d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                                                     (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d)))
                  ++ [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.ZF (Z.to_N (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))]))
             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
                             (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcRun14A.dc_res14 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ZHooksD.G0 (BITx d) ds (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d))))
         (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.sd_blocks d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.nb5A ow op oh ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_alloc_n d) p0 szW szH szB ++ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.d_blocks d)))
      ps5
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_postA AI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdRepA.srep_defA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.def_blksA
         OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A12_keepA.keep_def12A 5 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcMidC.DC_STACK_C
         ra (wz sp) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z ds m)
      (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (wz (sp - 192)) gp (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.RTlsA.RATP_A) y5 y6 y7 (wz (A0 + 32)) (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.ZdInitLibA.ovalA ob))
               y11 y12 y13 y14 y15 y16 y17
               (wz (pv + 72)) (wz (pv + 80)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 96))) (wz (A0 + 32 + 5888))
               (wz (A0 + 32 + 112)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 80))) (wz (pv + 64))
               (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (pv + 72))) (wz (A0 + 32 + 96)) (wz (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (A0 + 32 + 112))) y28 y29 y30 y31)
          FR (wz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd.A_dcStmt.A_DC_RA_B) fc None m5 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
  Proof.
    intros L RNG0 RNG5 d ps0 ps5 LB LBL FK m m5 HA z ds ra gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc lo sp pv pd S
      p0 A0 szW szH szB ow op oh ob c j0 pdj bz kv y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31
      B0 B1 B2 B3 B4 ANY AN0 AN1 IDS LREL SZW SZH SZB GEO SGEO FP SFP LOA LOH LOS SPT FRM0 FSTK FIMG TRS HCI IZ Z1 Z2
      IKV KV1 KV2 MID AEF5 BF5 PDJ5 ZFC5 OPC5 ZSV5 NC5 CW CP CH.
    pose proof LOS as LOS0. unfold A_dcMidC.DC_STACK_C in LOS.
    pose proof (@ATOP_lo rc) as ALO. pose proof (@ATOP_hi rc) as AHI.
    destruct (ZdInitLibA.tk_valsA (d_alloc_n d) AN0 AN1) as (TK1 & TK2 & TK3 & TK4 & TK5).
    pose proof GEO as (GL1 & SP16 & SP47 & GHL & PV0 & PV8 & PVR & PVS & PVI & PD0 & PD8 & PDR & PDS & PDI & PVD & LOI).
    pose proof SGEO as (NS0 & NS8 & NSR & NSS & NSI & NSV & NSD).
    change (id (pv + 112 <= lo \/ sp <= pv)) in PVS. change (id (pd + 112 <= lo \/ sp <= pd)) in PDS.
    change (id (pd + 112 <= pv \/ pv + 112 <= pd)) in PVD.
    change (id (A0 + 32 + A_dcStmt.DC_SIZE <= lo \/ sp <= A0 + 32)) in NSS.
    change (id (pv + 112 <= A0 + 32 \/ A0 + 32 + A_dcStmt.DC_SIZE <= pv)) in NSV.
    change (id (pd + 112 <= A0 + 32 \/ A0 + 32 + A_dcStmt.DC_SIZE <= pd)) in NSD.
    pose proof MID as (HP5 & SO5 & LE5 & MI5 & RT5 & ST5 & SZ5 & SHZ5 & KEEP5).
    set (n := d_alloc_n d) in *.
    set (NLl := ZdInitLibA.nl5A ow op oh ob p0 A0 szW szH szB) in *.
    set (NBl := ZdInitLibA.nb5A ow op oh ob n p0 szW szH szB) in *.
    set (LH0 := map to_ablock (NLl ++ LB ++ LBL) ++ FK) in *.
    assert (INL : forall b, In b (NLl ++ LB ++ LBL) -> In (to_ablock b) LH0)
      by (intros b Hb; unfold LH0; apply in_or_app; left; apply in_map; exact Hb).
    destruct (ZdInitLibA.in_nl5A ow op oh ob p0 A0 szW szH szB) as (INS & INW & INP & INH & INB).
    fold NLl in INS, INW, INP, INH, INB.
    (* the copy's block *)
    destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (p0, A0, 32 + 1 * 5968) HP5 (INL _ (in_or_app _ _ _ (or_introl INS))))
      as (KS & _ & TS & MSA & _ & _ & _).
    unfold ab3_addr, ab3_size in KS, TS, MSA. cbn [fst snd] in KS, TS, MSA.
    assert (IB : forall A k, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A k -> AddrAU.img_hi <= A)
      by (intros A k X; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI in X;
          lia).
    apply IB in KS.
    assert (OVR : forall (o : og) sz, 32 <= sz -> (forall p A b, o = Some (p, A, b) -> In (p, A, sz) NLl) ->
                    0 <= ZdInitLibA.ovalA o < 2^64).
    { intros [[[pb Ab] bb]|] sz S32 IN; cbn [ZdInitLibA.ovalA]; [| lia].
      destruct (ZdEndA2.ablk3_factsA AI _ _ _ _ _ (pb, Ab, sz) HP5
                  (INL _ (in_or_app _ _ _ (or_introl (IN pb Ab bb eq_refl)))))
        as (K & _ & T & _).
      unfold ab3_addr, ab3_size in K, T. cbn [fst snd] in K, T. apply IB in K. lia. }
    pose proof (OVR ob szB SZB INB) as OVB. pose proof (OVR ow szW SZW INW) as OVW.
    pose proof (OVR op szW SZW INP) as OVP. pose proof (OVR oh szH SZH INH) as OVH.
    assert (USP : bv_unsigned (wz sp) = sp) by (apply unsigned_lit; lia).
    assert (ATS : ATOP <= sp) by lia.
    (* the copy's zero shadow *)
    destruct (A_dcMidC.blk_rangeC AI L RNG5 _ _ m5 (p0, A0, 32 + 1 * 5968) (A0 + 32) 5968 HP5
                (INL _ (in_or_app _ _ _ (or_introl INS))) ltac:(unfold ab3_addr; cbn; clear; lia)
                ltac:(unfold ab3_addr, ab3_size; cbn; clear; lia) ltac:(lia)
                ltac:(clear - MSA; Z.div_mod_to_equations; lia) ltac:(reflexivity))   (* 5968 mod 8 = 0 (         , as the ASan twin: lia fails here on r2) *)
      as (_ & _ & _ & ZNS & _).
    (* ===== the model: the five frees, then Z_MEM_ERROR ===== *)
    rewrite B1, B2, B3, B4.
    rewrite (ZdInitLibA.frees5A ow op oh ob n szW szH szB).
    unfold A_dcRun14A.dc_res14. rewrite B0. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.anyd. rewrite B1, B2, B3, B4, ANY.
    set (oP := ZdInitLibA.oentA ob (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk4 n) szB) in *.
    set (oH := ZdInitLibA.oentA oh (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk3 n) szH) in *.
    set (oR := ZdInitLibA.oentA op (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk2 n) szW) in *.
    set (oW := ZdInitLibA.oentA ow (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk1 n) szW) in *.
    (* ===== from the memory after the failure store on: both entries of the walk, then the return ===== *)
    assert (TAIL : forall mF : mem,
              munch [(A0 + 32 + 16, A0 + 32 + 24)] m5 mF -> wmono psegs m5 mF -> mem_inv psegs mF ->
              rt_cellsA mF -> stk psegs mF lo (sp - 192) ->
              A_dcStmt.adcA_frame sp mF (C8 (wz (shadow_of (A0 + 32 + 5896)))) (C8 (wz (A0 + 32 + 5896)))
                (C8 (wz (shadow_of (A0 + 32 + 132)))) (C8 (wz (shadow_of (A0 + 32 + 80)))) (C8 (wz (A0 + 32 + 132)))
                (C8 (wz (A0 + 32 + 80))) (C8 (wz pv)) (C8 (wz (shadow_of (A0 + 32 + 120))))
                (C8 (wz (A0 + 32 + 120))) (C8 (wz S)) (C8 (wz pd))
                ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 ->
              rw_cells psegs mF (A0 + 32) (dc_cells (dc_pbuf c (ZdInitLibA.ovalA ob))) ->
              forall (POSTM : _),
              POSTM = (fun ms0 : machine_state =>
                 implMDA RNG5
                   (bindD (RP (map ZF (ofrees oP oH oR oW (Z.to_N n))))
                          (fun _ => bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n)))
                                          (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (@None deflate_state, Z_MEM_ERROR)))
                      (sd_blocks d (NBl ++ d_blocks d)))
                   ps5
                   (A_copyCS.copy_postA AI ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A 5 16384
                      ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z
                      ds m)
                   ms0) ->
              (oval oP <> 0 -> forall (t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
                 POSTM (MS (mkR (wz A_dcStmt.A_DC_RA_FB) (wz (sp - 192)) gp (wz RATP_A) t0 t1 t2 (wz (A0 + 32)) (wz SHB) a0
                                (wz (oval oP)) a2 a3 a4 a5 a6 a7
                                (wz (pv + 72)) (wz (pv + 80)) (wz (shadow_of (A0 + 32 + 96))) (wz (A0 + 32 + 5888))
                                (wz (A0 + 32 + 112)) (wz (shadow_of (pv + 80))) (wz (A0 + 32 + 16))
                                (wz (shadow_of (pv + 72))) (wz (A0 + 32 + 96)) (wz (shadow_of (A0 + 32 + 112)))
                                t3 t4 t5 t6) FR (wz A_FA_ZFREE) fc None mF (seg_rom psegs)))
              /\ (oval oP = 0 -> forall (r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
                    POSTM (dc_jms A_dcStmt.A_DC_RA_FB sp pv (A0 + 32) r1 gp z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17
                             z28 z29 z30 z31 FR fc mF))).
    { intros mF MUF WMF MIF RTF STF BFF NCF POSTM EPM.
      (* the store's interval: the copy's pending_buf *)
      assert (FWF : Forall (ZdHeapKitA.kiv NLl pd sp) [(A0 + 32 + 16, A0 + 32 + 24)]).
      { unfold ZdHeapKitA.kiv.
        apply Forall_cons; [left; exists p0, A0, (32 + 1 * 5968); split; [exact INS| cbn [fst snd]; lia]|].
        apply Forall_nil. }
      assert (HPF : AHEAPa L RNG5 (psa_m ps5) LH0 mF).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m5 mF _ HP5 MUF WMF _).
        apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left.
        exists (to_ablock (p0, A0, 32 + 1 * 5968)).
        split; [apply INL; apply in_or_app; left; exact INS| cbn; lia]. }
      assert (HPF' : AHEAPa L RNG5 (psa_m ps5) (map to_ablock (LB ++ NLl ++ LBL) ++ FK) mF).
      { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HPF).
        unfold LH0. rewrite !map_app. apply Permutation_app_tail. apply Permutation_app_swap_app. }
      (* the source's hook words and dest's bytes at mF: the store is in the copy *)
      assert (DJ : forall X k, (X + k <= A0 + 32 \/ A0 + 32 + 5968 <= X) ->
                     disjoint_from [(A0 + 32 + 16, A0 + 32 + 24)] X k)
        by (intros X k HX; cbn [disjoint_from]; split; [lia| exact I]).
      assert (ZFCF : rw_cells psegs mF (pv + 72) [C8 (wz ZF0)]).
      { eapply rw_cells_transport; [exact ZFC5| exact MUF| exact WMF|]. apply DJ.
        cbn [cells_size csize]. clear - NSV. unfold id, A_dcStmt.DC_SIZE in NSV. lia. }
      assert (OPCF : rw_cells psegs mF (pv + 80) [C8 (wz 0)]).
      { eapply rw_cells_transport; [exact OPC5| exact MUF| exact WMF|]. apply DJ.
        cbn [cells_size csize]. clear - NSV. unfold id, A_dcStmt.DC_SIZE in NSV. lia. }
      assert (PDJF : rw_cells psegs mF pd [CB 112 pdj]).
      { eapply rw_cells_transport; [exact PDJ5| exact MUF| exact WMF|]. apply DJ.
        cbn [cells_size csize]. clear - NSD. unfold id, A_dcStmt.DC_SIZE in NSD. lia. }
      assert (INSL : In (p0, A0, 32 + 1 * 5968) (NLl ++ LBL)) by (apply in_or_app; left; exact INS).
      destruct (ZdInitLibA.oslots5A ow op oh ob n p0 A0 szW szH szB (d_blocks d) LBL AN0 AN1)
        as (OSB & OSH & OSP & OSW & OSS).
      fold NBl NLl oP oH oR oW in OSB, OSH, OSP, OSW, OSS.
      assert (NDN : List.NoDup (map fst (NBl ++ d_blocks d)))
        by exact (ZdInitLibA.nodup_nb5A ow op oh ob n p0 _ _ _ (d_blocks d) AN0 AN1 IDS).
      assert (NDF : List.NoDup (ofrees oP oH oR oW (Z.to_N n))).
      { unfold oP, oH, oR, oW. rewrite (ZdInitLibA.ofrees_nb5A ow op oh ob n p0). fold NBl.
        pose proof (ZdInitLibA.nodup_nb5A ow op oh ob n p0 szW szH szB [] AN0 AN1 (ArmSpecA.ids_ok_nil n)) as X.
        rewrite app_nil_r in X. exact X. }
      (* the footprint at the walk's start *)
      assert (FIMG5 : rng RNG5 AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)) by exact (ITreeAU2.rng_fp_le _ _ _ _ LE5 FIMG).
      assert (FSTK5 : rng RNG5 lo (al_top L - lo)) by exact (ITreeAU2.rng_fp_le _ _ _ _ LE5 FSTK).
      (* the walk's two entries *)
      destruct (dc_owalkC L RNG5 (sd_blocks d (NBl ++ d_blocks d)) ps5 LB (NLl ++ LBL) FK mF sp lo pv pd (A0 + 32)
                  bz kv (p0, A0, 32 + 1 * 5968) (Z.to_N n) oP oH oR oW (dc_pbuf c (ZdInitLibA.ovalA ob))
                  (wz (shadow_of (A0 + 32 + 5896))) (wz (A0 + 32 + 5896)) (wz (shadow_of (A0 + 32 + 132)))
                  (wz (shadow_of (A0 + 32 + 80))) (wz (A0 + 32 + 132)) (wz (A0 + 32 + 80)) (wz pv) (wz S)
                  (wz pd) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 gp FR fc
                  GEO SGEO FIMG5 FSTK5 HPF'
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact (ZdInitLibA.lbl_rel_nb5A ow op oh ob n p0 A0 _ _ _ _ _ LREL))
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact NDN)
                  MIF STF RTF LOA LOS0 SPT TRS IZ Z1 Z2 IKV KV1 KV2
                  ltac:(unfold ab3_addr; cbn [fst snd]; reflexivity)
                  ltac:(unfold ab3_addr, ab3_size; cbn [fst snd]; lia)
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSS) ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSB)
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSH) ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSP)
                  ltac:(rewrite ZdEndA4.d_blocks_sdA; exact OSW) NDF BFF ZFCF OPCF NCF
                  ltac:(unfold oH; rewrite ZdInitLibA.oval_entA; cbn [dc_pbuf dc_set c_hd]; exact CH)
                  ltac:(unfold oR; rewrite ZdInitLibA.oval_entA; cbn [dc_pbuf dc_set c_prv]; exact CP)
                  ltac:(unfold oW; rewrite ZdInitLibA.oval_entA; cbn [dc_pbuf dc_set c_win]; exact CW))
        as [T1 T2].
      (* ===== back at zfree(opaque, copy)'s return: the table and the block list as before the call ===== *)
      assert (CONT : forall (a : unit) (D5 : DS) (st5 : PStateA) (RNG6 : footprint) (ms5 : machine_state),
                dc_wpostC L RNG5 (sd_blocks d (NBl ++ d_blocks d)) ps5 LB (NLl ++ LBL) FK mF sp lo pv (A0 + 32)
                  (ofrees oP oH oR oW (Z.to_N n)) gp FR fc (a, D5) st5 RNG6 ms5 ->
                implMDA RNG6
                  ((fun _ : unit => bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify (fun d0 => sd_alloc_n d0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n)))
                                          (fun _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (@None deflate_state, Z_MEM_ERROR))) a D5)
                  st5
                  (A_copyCS.copy_postA AI ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A 5 16384
                     ra (wz sp) gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG0 d ps0 LB LBL FK HA lo pd z
                     ds m)
                  ms5).
      { intros [] D5 st5 RNG6 ms5 (ED5 & LE6 & m6 & r1 & u5 & u6 & u7 & u10 & u11 & u12 & u13 & u14 & u15 & u16 & u17
                                    & u28 & u29 & u30 & u31 & EMS & HA6 & SO6 & MI6 & ST6 & RT6 & KP6).
        cbn [snd] in ED5. subst D5 ms5. cbv beta.
        rewrite ZdEndA4.d_blocks_sdA in HA6, KP6 |- *.
        unfold oP, oH, oR, oW in HA6, KP6 |- *.
        rewrite (ZdInitLibA.ofrees_nb5A ow op oh ob n p0) in HA6, KP6 |- *.
        fold NBl in HA6, KP6 |- *.
        destruct (ZdInitLibA.front_remsA NBl NLl (d_blocks d) LBL (ZdInitLibA.lbl_rel_nb5A0 ow op oh ob n p0 A0 _ _ _))
          as [EB EL].
        rewrite EL in HA6, KP6. rewrite EB, ZdEndA4.sd_blocks_sdA.
        apply A_zallocA.implMDA_modify_ret.
        (* the frame, dest's state word and its shadow after the frees *)
        pose proof (ZdEndA5.In_LO_heapA LB LBL FK bz IZ) as IZ6. pose proof (ZdEndA5.In_LO_heapA LB LBL FK kv IKV) as IV6.
        assert (BF6 : A_dcStmt.adcA_frame sp m6 (C8 (wz (shadow_of (A0 + 32 + 5896)))) (C8 (wz (A0 + 32 + 5896)))
                        (C8 (wz (shadow_of (A0 + 32 + 132)))) (C8 (wz (shadow_of (A0 + 32 + 80))))
                        (C8 (wz (A0 + 32 + 132))) (C8 (wz (A0 + 32 + 80))) (C8 (wz pv))
                        (C8 (wz (shadow_of (A0 + 32 + 120)))) (C8 (wz (A0 + 32 + 120))) (C8 (wz S))
                        (C8 (wz pd)) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11).
        { unfold A_dcStmt.adcA_frame in BFF |- *.
          eapply (ZdEndA2.rw_cells_pres_stkA AI); [exact KP6| exact BFF| lia| lia| cbn; lia]. }
        assert (PDJ6 : rw_cells psegs m6 pd [CB 112 pdj]).
        { eapply (ZdEndA2.rw_cells_pres_blkA AI); [exact KP6| exact PDJF| exact IZ6| ..];
            clear - Z1 Z2 PD0 PDR; unfold amem_rng, SHB, HIGHMEM_LO in PDR;
            destruct bz as [[pz Az] nz]; unfold ab3_addr, ab3_size in Z1, Z2; cbn in Z1, Z2 |- *; lia. }
        destruct (A_dcKit2C.dst_stateC m6 pd pdj PDJ6 PDI) as (dst0 & DS6).
        destruct (A_dcMidC.blk_rangeC AI L RNG6 _ _ m6 kv pv 112 HA6 IV6 KV1 KV2 ltac:(lia) PV8 ltac:(reflexivity))
          as (RSV6 & WSV6 & _ & _ & _ & _ & _ & SSV6).
        destruct (A_dcMidC.blk_rangeC AI L RNG6 _ _ m6 bz pd 112 HA6 IZ6 Z1 Z2 ltac:(lia) PD8 ltac:(reflexivity))
          as (RSD6 & WSD6 & _ & ZSD6 & _ & _ & _ & SSD6).
        change (112 / 8) with 14 in SSV6, SSD6.
        assert (FP6 : A_dcStmt.adcA_fp RNG6 sp pv pd).
        { destruct FP as (F1 & F2 & _).
          refine (conj _ (conj _ (conj RSV6 (conj SSV6 (conj RSD6 (conj SSD6 (conj WSV6 WSD6))))))).
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F1|].
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_img.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI. lia.
          - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.rng_fpk; [exact LE6| exact F2|].
            apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.zapart_hm.
            unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in GHL |- *. lia. }
        unfold dc_jms.
        eapply (FRETH RNG6 FR fc sp lo pv pd _ m6 dst0 (wz (shadow_of (A0 + 32 + 5896))) (wz (A0 + 32 + 5896))
                  (wz (shadow_of (A0 + 32 + 132))) (wz (shadow_of (A0 + 32 + 80))) (wz (A0 + 32 + 132))
                  (wz (A0 + 32 + 80)) (wz pv) (wz (shadow_of (A0 + 32 + 120))) (wz (A0 + 32 + 120))
                  (wz S) ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11);
          [exact GEO| exact FP6| exact ST6| exact MI6| exact RT6| exact BF6| exact DS6| exact ZSD6| ].
        intros m7 b1 MU7 WM7 MI7 RT7 ST7 ZS7. cbv beta.
        (* ===== the post's facts at m7 ===== *)
        assert (HP7 : AHEAPa L RNG6 (psa_m st5) (map to_ablock (LB ++ LBL) ++ FK) m7).
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_frame AI _ _ _ _ m6 m7 _ HA6 MU7 WM7 _).
          apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. right; left. exists (to_ablock bz).
          split; [exact IZ6|].
          clear - Z1 Z2. destruct bz as [[pz Az] nz]. unfold ab3_addr, ab3_size in Z1, Z2. cbn [fst snd] in Z1, Z2. cbn. lia. }
        assert (AEF7 : aef_cells psegs PAEF_BLOCK PAEF_EXT m7 (sd_alloc_n d (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitModelU.tk5 n))).
        { eapply (ZdHeapKitA.aef_cells_munchI _ m6 m7 _); [| exact MU7| exact WM7|].
          2: { intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I;
               clear - HX PDI; lia. }
          eapply (ZdHeapKitA.aef_cells_presO AI _ _ mF m6 _); [| exact HCI| exact KP6].
          eapply (ZdHeapKitA.aef_cells_munchI _ m5 mF _); [exact AEF5| exact MUF| exact WMF|].
          intros X k HX. unfold PAEF_BLOCK, PAEF_EXT in HX. cbn [disjoint_from]. repeat split; try exact I;
            clear - HX KS; lia. }
        assert (SZ7' : stk_shz0 psegs m7 sp 16384).
        { unfold stk_shz0 in *.
          assert (BF : forall x, SHB <= x < HIGHMEM_LO -> outside [(A0 + 32 + 16, A0 + 32 + 24)] x).
          { intros x Hx. pose proof NSR as NSR'. cbn [outside].
            unfold amem_rng, A_dcStmt.DC_SIZE, SHB, HIGHMEM_LO in NSR', Hx. split; [lia| exact I]. }
          pose proof (A_u32.shz0_munch psegs _ m5 mF (sp - 16384) 16384 ltac:(lia) ltac:(lia) ltac:(lia) BF SZ5 MUF) as SZF.
          assert (SZ6' : shz0 psegs m6 (sp - 16384) 16384).
          { eapply ZiRepLawsA.shz0_keepK; [lia| clear - SP16; Z.div_mod_to_equations; lia| lia| exact SZF|].
            intros a Ha.
            exact (proj1 (KP6 (shadow_of a)
                            ltac:(unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)
                            (ZdHeapKitA.shadow_client2A AI _ _ a ltac:(lia)))). }
          exact (A_u32.shz0_munch psegs [(pd + 56, pd + 64)] m6 m7 (sp - 16384) 16384 ltac:(lia) ltac:(lia) ltac:(lia)
                   ltac:(intros x Hx; pose proof PDR as PDR'; cbn [outside]; unfold amem_rng, SHB, HIGHMEM_LO in PDR', Hx;
                         split; [lia| exact I]) SZ6' MU7). }
        assert (KEEP7 : forall a, 0 <= a < 2^64 ->
                  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aclient_addr CI (map to_ablock (LB ++ LBL) ++ FK) sp a ->
                  ~ A_copyCS.copyX pd a ->
                  m7 (wa a) = m (wa a) /\ (wview psegs m (wa a) <> None -> wview psegs m7 (wa a) <> None)).
        { intros a Ha HC NX. destruct (KEEP5 a Ha HC NX) as [E5 W5].
          assert (NP : ~ (pd <= a < pd + 112)) by (intros X; apply NX; left; exact X).
          destruct (KP6 a Ha (ZdHeapKitA.aclient_lower2A AI _ sp (sp - 192) a ltac:(lia) HC)) as [E6 W6].
          split; [| intros X; apply WM7, W6, WMF, W5, X].
          rewrite (ZdHeapKitA.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m6 m7 _ sp pd a HP5 ATS MU7
                     ltac:(unfold ZdHeapKitA.kiv; apply Forall_cons; [right; left; cbn [fst snd]; lia| apply Forall_nil])
                     Ha HC NP).
          rewrite E6.
          rewrite (ZdHeapKitA.munch_keep_newA AI L RNG5 (psa_m ps5) NLl (LB ++ LBL) FK m5 m5 mF _ sp pd a HP5 ATS MUF FWF
                     Ha HC NP).
          exact E5. }
        (* ===== copy_postA's None branch ===== *)
        unfold A_copyCS.copy_postA. cbv beta iota zeta.
        rewrite USP.
        split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AFpZone.fpk_le_l _ _ _ _ LE5 LE6)|].
        do 14 eexists. exists FR, fc, m7, (@nil (N * (aptrA * Z))), (@nil ablk3).
        split; [reflexivity|].
        split; [exact FRM0|].
        split; [reflexivity|].
        split; [cbn [d_alloc_n sd_alloc_n]; rewrite TK5; lia|].
        split; [intros b []|]. split; [constructor|]. split; [exact I|].
        split; [exact HP7|].
        split; [rewrite SO6; exact SO5|].
        split; [exact AEF7|].
        split; [exact MI7|]. split; [exact RT7|]. split; [exact ST7|]. split; [exact SZ7'|].
        split; [exact KEEP7|].
        split; [cbv [Z_MEM_ERROR]; lia|].
        split; [cbv [Z_MEM_ERROR Z_OK]; lia|].
        split; reflexivity. }
      subst POSTM. split.
      - intros NZ t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
        eapply (A_hookF.implMDA_bindD RNG5); [exact (T1 NZ t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6)| exact CONT].
      - intros Z0 r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31.
        eapply (A_hookF.implMDA_bindD RNG5);
          [exact (T2 Z0 r1 z5 z6 z7 z10 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31)| exact CONT]. }
    (* ===== the failure store, on to the first free ===== *)
    assert (EOP : oval oP = ZdInitLibA.ovalA ob) by (unfold oP; apply ZdInitLibA.oval_entA).
    apply A_zallocA.implMDA_prefix.
    eapply (FAILH RNG5 FR fc sp lo pv pd S (A0 + 32) _ m5 ZF0 0 (ZdInitLibA.ovalA ob) c
              ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              y1 gp (wz RATP_A) y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
      [exact GEO| exact SGEO| exact FP| exact SFP| exact ST5| exact MI5| exact RT5| exact BF5| exact ZFC5| exact OPC5
      | exact ZSV5| exact NC5| exact ZNS
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; lia
      | cbv [ZRepA.hka_zf ZRepA.HKA_FA A_FA_ZFREE]; reflexivity
      | lia| exact OVB| rewrite CW; exact OVW| rewrite CP; exact OVP| rewrite CH; exact OVH
      | rewrite CW, CP, CH; exact (ZdInitLibA.nul_ofA ow op oh ob ANY)| | ].
    - intros NZ mF MUF WMF MIF RTF STF BFF NCF. apply evtF_done.
      destruct (TAIL mF MUF WMF MIF RTF STF BFF NCF _ eq_refl) as [X1 _].
      rewrite <- EOP in NZ |- *.
      (* BOTH (b2): the zfree entry of the both adcA_fail: a0 = opaque, a1 = B, a2 = zfree, a3 = the shadow of NS + 16 *)
      exact (X1 NZ y5 y6 y7 (wz 0) (wz ZF0) (wz (shadow_of (A0 + 32 + 16))) y14 y15 y16 y17 y28 y29 y30 y31).
    - intros Z0 mF a0 MUF WMF MIF RTF STF BFF NCF. apply evtF_done.
      destruct (TAIL mF MUF WMF MIF RTF STF BFF NCF _ eq_refl) as [_ X2].
      rewrite <- EOP in Z0.
      (* BOTH (b2): the NULL exit of the both adcA_fail: a0 = dest, a1 = 0, a2 free (the binder here named a0),
         a3 = the shadow of NS + 16 *)
      exact (X2 Z0 y1 y5 y6 y7 (wz pd) (wz 0) a0 (wz (shadow_of (A0 + 32 + 16))) y14 y15 y16 y17 y28 y29 y30 y31).
  Qed.
End FailTail.
