(*            (shared C5               , rules                ):                           ,                 11-15 text                            (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   STATEMENT (      ,                   ): icopy_okA states the placed AU A_copyCS.copy_call_stmtA (word for
   word) at srep_infTA = ZiRepA.srep_infA /\ InflateTabSame.TABS, the placed DUA r2 text's form, which
            's AU icopy_call_site_r2 ICOPY takes; the 17b AP form at InflateCarReq.CARw is not kept (no user).
   Proof = the 17b proof with TABS (from srep_infTA) in place of CW's CARt at the FORM A premise, and the
   copy's TABS by tabs_keepA; srep_infTA / tabs_fieldsA / tabs_keepA are the DUA text's, on AU paths.
         the two nth_firstn_ltA rewrites' side lias as the DUA twin (         ): `clear - IW` first. *)
(* over D17b/Both/DUA/Zi/A_icL2A.v                                  (the mover's copy that stood in the cut tdc);       's edition s1-e3 = s1-e2                                  + this line only *)
(* DRAFT (              , by its copy of       's                    ): G3 of        gifts (                                      ), taker               
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*                   (17b Both;             's rulings: FORM A and THE ADDITIVE FORM): s1-e2 of the mover's         
   (base: the moved copy                                 ; e2 = e1          with the RESTATED mark on [cpa_in_codesA]).
   THREE places: (1) NEW lemma [cpa_in_codesA] (a code pointer's address lies in codes[] exactly when the pointer is
   dynamic: the Both twin of                                 in the boolean form of the image's one range test);
   (2) [icopy_okA] proves A_copyCS's AP form at the law InflateCarReq.CARw (`copy_call_stmtAP AI RESV
   InflateCarReq.CARw ..`; every other word of its statement stands); (3) in its proof: the premise CW : CARw st is
   introduced, and ONE more bullet at the call of A_icwA.copy_walkA_ok discharges the walk's new premise (FORM A) from
   CW's fourth conjunct InflateCarReq.CARt (first half: lencode is dynamic exactly when distcode is) through the twin's
   core fields (ELC, EDC) and [cpa_in_codesA]. InflateCarTabs / ZiCopyTabsU do not stand in the 17b tree: CARt is read
   by its own two projections (it IS InflateTabSame.TABS spelled out, InflateCarReq's header). *)
(* pc-inflate            (       's ICOPY, layer 2): inflateCopy's whole call on the set-16 dsl ASan image at
   ZiRepA.srep_infA, the instance of A_copyCS.copy_call_stmtA that        's DUA/Sp/A_infcopyA names ICOPY:
     srepS = ZiRepA.srep_infA, blksS = LibRepA.inf_blksA, keepS = A_infcopyA.keep_infA (stated here by its body),
     tk = 2, ent = AddrAU.f_inflateCopy, STK = A_icwStmt.ICOPY_STK_A (4240), TRS = [[AFREE_PC; inflateCopy + 0x210]]
     (ArmStmtA.ATRACES_A's r16 entry).
   From layer 1 (A_icwA.copy_walkA_ok, the walk in bytes) and the byte view (A_icViewA): the source's twin opened into
   the walk's cell runs, the copy's twin closed from the walk's cells and the heap after the call; the copy is the
   source with its two block ids (InflateCarrier.car_self_blk / car_blk_some keep CAR). The twin of                 
   Addresses through AddrA only. NEW.
   ZLIB 1.4 EDITION (            ,           ; after s1's 1.4 DU/Zi/ZiCopyL2U): the row is Api14.inflateCopy14_m and the
   keep is A_infcopyA.keep_infA's body over LibRepA.CARS (what arm 23's ICOPY hypothesis asks, DUA/Sp/A_infcopy23A).
   With a window the model's copy has a window array A (the grant's bytes with the source's first whave over them) and
   the memory's copy another, A' (what the new block holds): the copy's twin is the source's twin with the copy's two
   block ids and A'; InflateIeq.SEQ asks the two arrays for one length and agreement on [0, whave) only. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepAP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_zallocA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ZLiftSplitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_copyCS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icwA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require A_icViewA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShzHeapA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateIeq InflateCarDef InflateCarrier Api14 InflateCarrier14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateTabSame.   (*            the DUA r2 text's srep_infTA *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ArmStmtA.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_i2wKitA.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zt OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
#[local] Abbreviation CPA := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.LENFIX_A OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.ZiRepA.DISTFIX_A).

(** the twin's core fields (SEQ's first conjunct) that the copy reads *)
Lemma seq_copy_factsA : forall s s', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeq.SEQ s s' ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_mode s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_self_blk s /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s.
Proof. intros s s' (E & _). unfold InflateIeq.icoreq in E. injection E. intros. repeat split; assumption. Qed.

(** the copy's twin (s1's                         ). zlib 1.4: the model's copy has a window array A (the grant's bytes
    with the source's first whave over them), the memory's copy another one, A' (what the new block holds): the twin
    is the source's twin with the copy's two block ids and A'. SEQ asks the two arrays for one length and agreement
    on [0, whave) only; WDW of the model's copy needs A's length *)
Lemma seq_copyA : forall s s' b ow A A', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeq.SEQ s s' -> (ow = None <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk s = None) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A -> (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get A' i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get A i) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A = match ow with Some _ => 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits s | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) end ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeq.SEQ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_self_blk s b) ow) A)
                 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_self_blk s' b) ow) A').
Proof.
  intros s s' b ow A A' (CE & C2 & C3 & C4 & C5 & C6 & C7 & C8 & C9 & C10 & C11 & C12 & C13 & C14 & C15 & C16 & C17 & WD & C19)
    HO HL HAG HA.
  unfold InflateIeq.SEQ, InflateIeq.SEQX.
  split.
  { unfold InflateIeq.icoreq in *.
    cbn [is_mode is_last is_wrap is_havedict is_flags is_dmax is_total is_head is_wbits is_wsize is_whave is_wnext
         is_window_blk is_hold is_bits is_lencode is_distcode is_next is_sane is_back is_self_blk is_reqwrap is_reqbits
         iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
    injection CE. intros. congruence. }
  split; [exact C2|]. split; [exact C3|]. split; [exact C4|]. split; [exact C5|]. split; [exact C6|]. split; [exact C7|].
  split; [exact C8|]. split; [exact C9|]. split; [exact C10|]. split; [exact C11|]. split; [exact C12|].
  split; [exact HL|]. split; [exact C14|]. split; [exact C15|]. split; [exact C16|]. split; [exact HAG|].
  split; [| exact C19].
  unfold InflateIeq.WDW in *.
  cbn [is_wbits is_sane is_whave is_wsize is_wnext is_window_blk is_window iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits].
  destruct WD as (W1 & W2 & W3 & W4 & W5 & W6).
  split; [exact W1|]. split; [exact W2|]. split; [exact W3|]. split; [exact W4|]. split; [exact W5|].
  destruct ow as [w|]; destruct (is_window_blk s) as [w0|].
  - destruct W6 as (_ & W6b). split; [exact HA| exact W6b].
  - exfalso. assert (E : @None N = None) by reflexivity. apply (proj2 HO) in E. discriminate.
  - exfalso. assert (E : @None N = None) by reflexivity. apply (proj1 HO) in E. discriminate.
  - destruct W6 as (W6a & W6b). split; [exact W6a| rewrite HA; exact W6b].
Qed.

(** what the model's copy keeps (A_icwStmt.icopy_keepA), in one form: the source with its two block ids and a window
    array A of the right length that agrees with the source's on [0, whave) *)
Lemma icopy_keep_formA : forall st dd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.icopy_keepA st dd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateIeq.WDW st ->
  exists bS ow A, dd = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_window_blk (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iset_self_blk st bS) ow) A
    /\ (ow = None <-> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window_blk st = None)
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len A = match ow with Some _ => 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wbits st | None => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window st) end
    /\ (forall i, 0 <= i < OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get A i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window st) i).
Proof.
  intros st dd (bS & ow & HO & [(EO & ED)|(wb & g & EO & ED)]) WD.
  - exists bS, ow, (is_window st). subst ow dd.
    split; [reflexivity|]. split; [exact HO|]. split; [reflexivity|]. intros i _. reflexivity.
  - exists bS, ow, (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st)). subst ow dd.
    split; [reflexivity|]. split; [exact HO|].
    destruct WD as (WBI & _ & (WH0 & WH1) & _ & _ & WM).
    destruct (is_window_blk st) as [w0|] eqn:EW;
      [| exfalso; assert (E : @None N = None) by reflexivity; apply (proj2 HO) in E; discriminate].
    destruct WM as (WL & WS).
    assert (PW : 0 < 2 ^ is_wbits st) by (apply Z.pow_pos_nonneg; lia).
    assert (AL : arr_len (arr_blit (iarr_u8_of g 0 (shl32 1 (is_wbits st))) 0 (is_window st) 0 (is_whave st))
                 = 2 ^ is_wbits st)
      by (rewrite arr_len_blit; unfold iarr_u8_of; rewrite arr_len_init; apply InflateCarrier.car_shl32; exact WBI).
    split; [exact AL|].
    intros i Hi. rewrite arr_get_blit.
    assert (K : (0 <=? i) && (i <? 0 + Z.max 0 (is_whave st)) && arr_inb (iarr_u8_of g 0 (shl32 1 (is_wbits st))) i = true).
    { unfold arr_inb, iarr_u8_of. rewrite arr_len_init, (InflateCarrier.car_shl32 _ WBI).
      apply andb_true_intro. split; [apply andb_true_intro; split; [apply Z.leb_le; lia| apply Z.ltb_lt; lia]|].
      apply andb_true_intro. split; [apply Z.leb_le; lia| apply Z.ltb_lt; destruct WS as [WS|WS]; lia]. }
    rewrite K. f_equal. lia.
Qed.

(** the first item of a list's tail from i is its i-th *)
Lemma firstn1_skipnA : forall {T} (l : list T) (i : nat) (d : T), (i < length l)%nat ->
  firstn 1 (skipn i l) = [nth i l d].
Proof.
  induction l as [|x l IH]; intros i d H; [cbn in H; lia|].
  destruct i as [|i]; [reflexivity|]. cbn [skipn nth]. apply IH. cbn in H. lia.
Qed.

Lemma nth_firstn_ltA : forall (T : Type) (n i : nat) (l : list T) (d : T), (i < n)%nat ->
  nth i (firstn n l) d = nth i l d.
Proof.
  induction n as [|n IH]; intros i l d H; [lia|].
  destruct l as [|x l]; [destruct i; reflexivity|]. destruct i as [|i]; [reflexivity|]. cbn [firstn nth]. apply IH. lia.
Qed.

(** a run of bytes as one-byte cells (U's ZiSetdictKit.win_cells_of_rw, over DAImg) *)
Lemma cb_cells1A : forall (m : word -> option byte) A n bs, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB n bs] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m A 1 1 (Z.of_nat n) (fun i => bv_unsigned (nth (Z.to_nat i) bs (Z_to_bv 8 0))).
Proof.
  intros m A n bs [[[LEN _] B] _] i Hi. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. cbn [cell_wf] in LEN.
  unfold MemRel.cell.
  pose proof (Mem.bytes_at_rdn psegs m A bs (Z.to_nat i) 1 B ltac:(lia)) as R.
  rewrite Z2Nat.id in R by lia. rewrite Z.mul_1_l.
  etransitivity; [exact R|]. f_equal.
  rewrite (firstn1_skipnA bs (Z.to_nat i) (Z_to_bv 8 0)) by lia.
  cbn [Z_to_le_bytes]. f_equal.
  apply bv_eq. rewrite Z_to_bv_unsigned. symmetry. apply bv_wrap_small. apply bv_unsigned_in_range.
Qed.

(** two one-byte cells at one address hold one value (U's ZiCopyL2U.cell1_det) *)
Lemma cell1_detA : forall (m : word -> option byte) a v1 v2,
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 1 v1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m a 1 v2 -> 0 <= v1 < 256 -> 0 <= v2 < 256 -> v1 = v2.
Proof.
  intros m a v1 v2 C1 C2 R1 R2. unfold MemRel.cell in C1, C2. rewrite C1 in C2.
  cbn [Z_to_le_bytes] in C2.
  assert (E : Z_to_bv 8 v1 = Z_to_bv 8 v2) by congruence.
  apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E. unfold bv_wrap, bv_modulus in E.
  change (2 ^ Z.of_N 8) with 256 in E. rewrite !Z.mod_small in E by lia. exact E.
Qed.

(** two ranges apart pointwise are apart *)
Lemma apart_of_pointwiseA : forall a n b k, 0 < n -> 0 < k -> (forall x, a <= x < a + n -> ~ (b <= x < b + k)) ->
  a + n <= b \/ b + k <= a.
Proof.
  intros a n b k N K H. destruct (Z_le_gt_dec (a + n) b) as [L|L]; [left; exact L|].
  destruct (Z_le_gt_dec (b + k) a) as [L2|L2]; [right; exact L2|]. exfalso. apply (H (Z.max a b)); lia.
Qed.

(** a granule-aligned range inside a heap block has a zero shadow (the block's length may end mid-granule) *)
Lemma shz0_of_ablock2A : forall (m : word -> option byte) (A n P len : Z),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A n -> 0 <= A -> A + n <= 2^60 -> A mod 8 = 0 ->
  A <= P -> P + len <= A + n -> P mod 8 = 0 -> len mod 8 = 0 -> 0 < len ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len.
Proof.
  intros m A n P len SB A0 AN AM PA PL P8 L8 L0.
  pose proof (nshz_pos P len ltac:(lia) L0) as Hn.
  unfold shz0, u8ro, bytes_at, shadow_of. rewrite repeat_length.
  assert (NE : Z.of_nat (nshz P len) = (P + len - 1) / 8 - P / 8 + 1)
    by (unfold nshz; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        rewrite Z2Nat.id by (Z.div_mod_to_equations; lia); reflexivity).
  rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8. unfold SHB.
  split; [Z.div_mod_to_equations; lia|]. split; [Z.div_mod_to_equations; lia|].
  intros i Hi.
  set (g := P / 8 + Z.of_nat i - A / 8).
  assert (G0 : 0 <= g) by (subst g; Z.div_mod_to_equations; lia).
  assert (G8 : 8 * g + 8 <= n) by (subst g; Z.div_mod_to_equations; lia).
  specialize (SB g G0 ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.shad, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa in SB.
  rewrite Z.shiftr_div_pow2 in SB by lia. change (2 ^ 3) with 8 in SB.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mrd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.wa.
  replace (P / 8 + 2147450880 + Z.of_nat i) with (2147450880 + A / 8 + g) by (subst g; lia).
  rewrite SB. rewrite nth_error_repeat by exact Hi.
  replace (8 * g + 8 <=? n) with true by (symmetry; apply Z.leb_le; lia). reflexivity.
Qed.

(**                   (17b Both): a code pointer's address lies in the state's codes[] (S + 1384 .. S + 7156) exactly
    when the pointer is dynamic (as A_icViewA.rebase_cpA's three cases).
    RESTATED (in substance) FROM DU/Zi/ZiCopyTabsU.in_codes_cdyn, which with spec/zmodel/InflateCarTabs does NOT stand
    in the 17b tree: there over ZiCopyU's cp_addr / in_codes / tables_below and InflateTabSame.cdyn, here over the Both
    layout's CPA and AddrAU.img_hi, in the boolean form of the image's one range test. TO BE RE-POINTED (or kept as
    the Both twin beside it) when that library stands at 17b. *)
Lemma cpa_in_codesA : forall S c, (match c with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CDyn ofs => 0 <= ofs < 1444 | _ => True end) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S ->
  ((S + 1384 <=? CPA S c) && (CPA S c <=? S + 7156))
  = (match c with OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.CDyn _ => true | _ => false end).
Proof.
  intros S c OK SI. destruct c as [o| |]; cbn [ISLayout.codeptr_addr].
  - apply andb_true_iff; split; apply Z.leb_le; lia.
  - unfold ZiRepA.LENFIX_A. apply andb_false_iff; left; apply Z.leb_gt; lia.
  - unfold ZiRepA.DISTFIX_A. apply andb_false_iff; left; apply Z.leb_gt; lia.
Qed.

Section L2.
  Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AMallocIface.
  Local Notation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Local Notation CI := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.aci AI).
  Variable RESV : list (Z * Z).

  (** a heap block's placement, alignment and shadow at the memory the heap describes *)
  Lemma blk_factsA : forall L RNG st LB (m : word -> option byte) p A0 n,
    AHEAPa L RNG st LB m -> In (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ArmStmtA.to_ablock (p, A0, n)) LB ->
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk A0 (A0 + n) /\ A0 mod 16 = 0
    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m A0 n.
  Proof.
    intros L RNG st LB m p A0 n HP IN.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A0 n HP IN)
      as (_ & (B & _ & _ & A16) & _ & _ & ASH & _).
    exact (conj B (conj A16 ASH)).
  Qed.

  (**           (AU,                          ): THE STREAM REPRESENTATION THE CALL IS STATED AT, as the placed DUA r2
      Zi/A_icL2A (l.250-252) states it and          's AU icopy_call_site_r2 ICOPY takes it: ZiRepA.srep_infA AND
      InflateTabSame.TABS of the filed state. The call takes the fact with the source (the walk's FORM A premise: its
      first half, where the 17b text read InflateCarReq.CARt from CARw) and gives it back with the copy (tabs_keepA).
      The two lemmas below are the DUA text's, word for word on the AU paths. *)
  Definition srep_infTA (m : word -> option byte) (Lm : N -> option ablk3) (HA : Z -> option Z) (pv : Z)
      (z : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.zstrm)
      (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state) : Prop :=
    ZiRepA.srep_infA m Lm HA pv z st /\ InflateTabSame.TABS st.

  (** the fact reads mode, lencode and distcode only *)
  Lemma tabs_fieldsA : forall s s' : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state,
    is_mode s' = is_mode s -> is_lencode s' = is_lencode s ->
    is_distcode s' = is_distcode s -> InflateTabSame.TABS s -> InflateTabSame.TABS s'.
  Proof.
    intros s s' EM EL ED T. unfold InflateTabSame.TABS, InflateTabSame.tab_same, InflateTabSame.tab_dyn in *.
    rewrite EM, EL, ED. exact T.
  Qed.

  (** the model's copy keeps it: the copy is the source with its two block ids and a window array *)
  Lemma tabs_keepA : forall st dd, A_icwStmt.icopy_keepA st dd -> InflateTabSame.TABS st -> InflateTabSame.TABS dd.
  Proof.
    intros st dd (bS & ow & HO & [(EO & ED)|(wb & g & EO & ED)]) T; subst ow dd;
      (apply (tabs_fieldsA st); [reflexivity| reflexivity| reflexivity| exact T]).
  Qed.

  (** the copy keeps the carrier set (LibRepA.CARS): CAR by InflateCarrier.car_self_blk (no window) or
      InflateCarrier14.car_copy_win14 (a window: the source's first whave bytes over the grant's); CARq and CARw read
      neither the window nor the block ids *)
  Lemma cars_keepA : forall st dd, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.icopy_keepA st dd -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.CARS st -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.CARS dd.
  Proof.
    intros st dd (bS & ow & HO & [(EO & ED)|(wb & g & EO & ED)]) (C & CQ & CW); subst ow dd.
    - split; [| split; [exact CQ| exact CW]].
      assert (EW : is_window_blk st = None) by (apply HO; reflexivity).
      assert (E : iset_window_blk (iset_self_blk st bS) None = iset_self_blk st bS)
        by (unfold iset_window_blk, iset_self_blk; cbn; rewrite EW; reflexivity).
      rewrite E. exact (InflateCarrier.car_self_blk st bS C).
    - split; [| split; [exact CQ| exact CW]].
      destruct (is_window_blk st) as [w0|] eqn:EW;
        [| exfalso; assert (E : @None N = None) by reflexivity; apply (proj2 HO) in E; discriminate].
      exact (InflateCarrier14.car_copy_win14 st bS wb g w0 C EW).
  Qed.

  (**           (AU,                          ): the call statement A_copyCS.copy_call_stmtA (the placed AU contract,
      word for word) at srep_infTA, as the DUA r2 text states it; the 17b text's AP form at InflateCarReq.CARw is not
      kept (no user,                   ) *)
  Theorem icopy_okA : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.A_copyCS.copy_call_stmtA AI RESV srep_infTA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.inf_blksA
      (fun s s' => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s' = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_head s /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.CARS s -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp.LibRepA.CARS s'))
      (fun hk st => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.Api14.inflateCopy14_m hk st) 2 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateCopy OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icwStmt.ICOPY_STK_A
      [[OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AFREE_PC; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.A_IC_RA_ZF]].
  Proof.
    unfold A_copyCS.copy_call_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv pd z st pdj HP RV HCI LREL AEF SCH AN0 AN2 CFG IDS MI RT ST LOA LOH LOS SPT SP16 SZ0 TP RA2 FRM0 U2 U1
      UTRS SR PV0 PVB PDC PD8 PD0 SHD PDR PDI PDS PDB PDAP FSTK FSTKS FIMG FIMGS FPD FPDS FPV FPVS.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    (*            the source's representation and its TABS (srep_infTA) *)
    destruct SR as [SR TBF].
    (* the source's twin, its fields and its bytes *)
    pose proof SR as (st' & (SQ & RQ) & S & W & h & SAt).
    destruct (seq_copy_factsA st st' SQ) as (EMD & EWB & EWN & ELC & EDC & ESF & EHD & EWH).
    (* zlib 1.4: SEQ's window clauses and WDW of the model's state *)
    pose proof SQ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CWL & _ & _ & _ & CWA & WDI & _).
    pose proof SAt as (ZSR & _ & _ & _ & _ & _ & WN & RG & (GS & GW) & _ & APS & IV & (SHZ & SHS & SHW)).
    pose proof ZSR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV8 & PVH).
    pose proof IV as (S16 & SI & SH47 & SM & PVI & PVM & WEQ & WPr & _).
    pose proof RG as (RM1 & _ & _ & _ & _ & _ & _ & _ & RWB & _ & _ & _ & _ & _ & _ & _ & _ & RLC & RDC & _ & _ & _ & _ & _ & _
                      & RNX & _ & _ & _ & _ & _ & _ & RWIN & _).
    unfold HEAD, SYNC in RM1.
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in SHS, SH47, SM, APS.
    destruct (A_icViewA.copy_openA m _ HA pv z st' S W h SAt)
      as (z0 & z1 & b1 & b2 & b2' & b3 & b4 & b5 & wb & ZSC & ISC & WCC).
    (* zlib 1.4: with a window, whave is inside it (WDW of the model's state; the twin has the same core fields) *)
    assert (WHB : W <> 0 -> 0 <= is_whave st' <= 2 ^ is_wbits st').
    { intros WNZ. rewrite EWH, EWB.
      unfold InflateIeq.WDW in WDI. destruct WDI as (WBI & _ & (WH0 & WH1) & _ & _ & WM).
      assert (0 < 2 ^ is_wbits st) by (apply Z.pow_pos_nonneg; lia).
      destruct (is_window_blk st) as [bw|] eqn:EBI.
      - destruct WM as (_ & [WS0|WS0]); lia.
      - exfalso. apply WNZ. apply WEQ. first [exact EWN | rewrite EWN; first [reflexivity | exact EBI]]. }
    (* the source's grants: the state's block and the window's, both in LBL *)
    cbn [ZRepA.hka_hdr ZRepA.HKA_FA] in GS, GW.
    destruct GS as ([[pS AS] nS] & LS & ES & ESZ). cbn [fst snd] in ES, ESZ.
    unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ESZ.
    pose proof (LibRepAP.bmapA_In _ _ _ _ LS) as HSB.
    assert (WBLK : W <> 0 -> exists pW AW nW, In (pW, AW, nW) LBL /\ W = AW + A_hookStmt.HOOK_HDR_A
                                            /\ W + 2 ^ is_wbits st' <= AW + nW).
    { intros WNZ. destruct (WPr WNZ) as (WB0 & WLEN & _).
      unfold ZRepA.ogrant_atA in GW. destruct (is_window_blk st') as [bw|] eqn:EBW; [| exfalso; exact (WNZ GW)].
      destruct GW as ([[pW AW] nW] & LW & EW & RW). cbn [fst snd] in EW, RW.
      exists pW, AW, nW. split; [exact (LibRepAP.bmapA_In _ _ _ _ LW)|]. rewrite WLEN in RW. split; [exact EW| exact RW]. }
    (* layer 1: the walk in bytes *)
    eapply ImplAKit.implMDA_mono.
    { apply (A_icwA.copy_walkA_ok AI RESV L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
               s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv pd S W z st z0 z1 pdj b1 b2 b2' b3 b4 b5 wb 0 (is_mode st')
               (is_wbits st') (is_whave st') (CPA S (is_lencode st')) (CPA S (is_distcode st'))
               (S + 1384 + 4 * is_next st')).
      - exact HP.
      - exact RV.
      - exact HCI.
      - exact LREL.
      - exact AEF.
      - exact SCH.
      - exact AN0.
      - exact AN2.
      - exact CFG.
      - exact IDS.
      - exact MI.
      - exact RT.
      - exact ST.
      - exact LOA.
      - exact LOH.
      - exact LOS.
      - exact SPT.
      - exact SP16.
      - exact SZ0.
      - exact TP.
      - exact RA2.
      - exact FRM0.
      - exact U2.
      - exact U1.
      - exact (Forall_inv UTRS).
      - exact ZSC.
      - exact PV0.
      - exact PV8.
      - exact SHZ.
      - exact PVM.
      - exact PVI.
      - left. destruct PVB as (bP & HbP & PB1 & PB2).
        pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP
                      (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbP)))))) as (_ & _ & B).
        cbn [to_ablock OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ab_size]
          in B.
        unfold ab3_addr, ab3_size in PB1, PB2. clear - B PB2 LOA. lia.
      - lia.
      - exact PVB.
      - exact ISC.
      - exact SHS.
      - exists pS, AS, nS. split; [exact HSB|]. split; [exact ES|]. clear - ESZ. lia.
      - clear - RM1. lia.
      - clear - RLC SI SH47. destruct (is_lencode st'); cbn [ISLayout.codeptr_addr];
          unfold ZiRepA.LENFIX_A, ZiRepA.DISTFIX_A; lia.
      - clear - RDC SI SH47. destruct (is_distcode st'); cbn [ISLayout.codeptr_addr];
          unfold ZiRepA.LENFIX_A, ZiRepA.DISTFIX_A; lia.
      - (*                   (17b, FORM A): the two code pointers lie on one side of codes[]: InflateCarReq.CARt of the
           source (CARw's fourth conjunct), its first half, through the twin's core fields *)
        rewrite (cpa_in_codesA S _ RLC SI), (cpa_in_codesA S _ RDC SI), ELC, EDC.
        (*            TABS's first half (tab_same) is CARt's first half (cdyn spelled out) *)
        exact (proj1 TBF).
      - clear - RNX. lia.
      - destruct (Z.eq_dec W 0) as [E|E]; [lia|].
        destruct (WPr E) as (WB0 & WLEN & W16 & WI & WH & _). assert (0 < 2 ^ is_wbits st') by (apply Z.pow_pos_nonneg; lia).
        clear - WI WH WLEN H. lia.
      - intros WNZ. destruct (WPr WNZ) as (WB0 & WLEN & _).
        split; [exact WB0|]. split; [exact (WCC WNZ)|]. split; [rewrite <- WLEN; exact (SHW WNZ)|].
        split; [destruct (proj2 APS WNZ) as (_ & X); rewrite WLEN in X; unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in X;
                clear - X; lia|].
        split; [exact (WHB WNZ)| exact (WBLK WNZ)].
      - exact PDC.
      - exact PD8.
      - exact PD0.
      - exact SHD.
      - exact PDR.
      - exact PDI.
      - exact PDS.
      - exact PDB.
      - exact (apart_of_pointwiseA pd 112 pv 112 ltac:(lia) ltac:(lia) (fun x Hx => proj1 (PDAP x Hx))).
      - exact FSTK.
      - exact FSTKS.
      - exact FIMG.
      - exact FIMGS.
      - exact FPD.
      - exact FPDS.
      - exact FPV.
      - exact FPVS.
      - unfold Inflate.inflateStateCheck, HEAD, SYNC. rewrite <- EMD.
        apply Bool.orb_false_iff. split; apply Z.ltb_ge; clear - RM1; lia.
      - symmetry. exact EWB.
      - symmetry. exact EWH.
      - rewrite <- EWN. exact WEQ. }
    (* ---- the post: the source's bytes view becomes the copy's representation ---- *)
    intros [[os rcv] d'] s' RNG' ms' H.
    unfold A_copyCS.copy_postA in H |- *. cbv beta iota zeta in H |- *.
    destruct H as (FPLE & t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m'
                   & nb & NL & EMS & FRM' & ED & AN' & NBR & NBD & LNL & HP' & SO' & AEF' & MI' & RT' & ST' & SZ' & KEEP'
                   & RCV & HM).
    split; [exact FPLE|].
    exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', FR', fc', m', nb, NL.
    split; [exact EMS|]. split; [exact FRM'|]. split; [exact ED|]. split; [exact AN'|]. split; [exact NBR|].
    split; [exact NBD|]. split; [exact LNL|]. split; [exact HP'|]. split; [exact SO'|]. split; [exact AEF'|].
    split; [exact MI'|]. split; [exact RT'|]. split; [exact ST'|]. split; [exact SZ'|]. split; [exact KEEP'|].
    split; [exact RCV|].
    destruct os as [dd|]; [| exact HM].
    destruct HM as (RC & PERM & BYTES & KEEPS).
    split; [exact RC|]. split; [exact PERM|].
    pose proof (cars_keepA st dd KEEPS) as CK.
    pose proof (tabs_keepA st dd KEEPS TBF) as TK.   (*            the copy's TABS (srep_infTA) *)
    destruct (icopy_keep_formA st dd KEEPS WDI) as (bS & ow & A & EDD & HO & ALEN & AAG). subst dd.
    destruct BYTES as (blkS & NS & W' & LNS & ENS & NSZ & APN & MW & WE & CSC & PDCC & WB').
    cbn [is_self_blk is_reqwrap is_reqbits is_window_blk iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]
      in LNS, MW.
    destruct blkS as [[pS' AS'] nS']. unfold ab3_addr, ab3_size, A_hookStmt.HOOK_HDR_A in ENS, NSZ. cbn [fst snd] in ENS, NSZ.
    assert (INH : forall blk, In blk (NL ++ LBL) -> In (to_ablock blk) (map to_ablock (LB ++ NL ++ LBL) ++ FK))
      by (intros blk Hb; apply in_or_app; left; apply in_map; apply in_or_app; right; exact Hb).
    destruct (blk_factsA _ _ _ _ _ _ _ _ HP' (INH _ (LibRepAP.bmapA_In _ _ _ _ LNS))) as (ABS & A16S & ASHS).
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABS.
    (* the copy's window grant, when the source has a window *)
    assert (MWX : forall bw, ow = Some bw -> exists pW' AW' nW',
                    LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL) bw = Some (pW', AW', nW')
                    /\ W' = AW' + 32 /\ W' + 2 ^ is_wbits st' <= AW' + nW'
                    /\ (pd + 112 <= W' \/ W' + 2 ^ is_wbits st' <= pd) /\ (NS + 7176 <= W' \/ W' + 2 ^ is_wbits st' <= NS)
                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk AW' (AW' + nW') /\ AW' mod 16 = 0
                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m' AW' nW').
    { intros bw E. subst ow. cbn iota in MW.
      destruct MW as ([[pW' AW'] nW'] & LW & EW' & WSZ & WA1 & WA2). exists pW', AW', nW'.
      unfold ab3_addr, ab3_size, A_hookStmt.HOOK_HDR_A in EW', WSZ. cbn [fst snd] in EW', WSZ.
      destruct (blk_factsA _ _ _ _ _ _ _ _ HP' (INH _ (LibRepAP.bmapA_In _ _ _ _ LW))) as (ABW & A16W & ASHW).
      exact (conj LW (conj EW' (conj WSZ (conj WA1 (conj WA2 (conj ABW (conj A16W ASHW))))))). }
    assert (WO : W' = 0 <-> ow = None).
    { destruct ow as [bw|]; [| split; [intros _; reflexivity| intros _; exact MW]].
      destruct (MWX bw eq_refl) as (pW' & AW' & nW' & _ & EW' & _ & _ & _ & ABW & _).
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
        OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABW.
      split; [intros E; exfalso; clear - E EW' ABW; lia| intros E; discriminate E]. }
    assert (WLN : W' <> 0 -> arr_len (is_window st') = 2 ^ is_wbits st').
    { intros WNZ'. assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
      destruct (WPr WNZ) as (_ & WLEN & _). exact WLEN. }
    assert (WSM : W' <> 0 -> exists pW' AW' nW', ow <> None /\
                    LibRepA.bmapA (nb ++ d_blocks d) (NL ++ LBL) (match ow with Some bw => bw | None => 0%N end)
                      = Some (pW', AW', nW')
                    /\ W' = AW' + 32 /\ W' + 2 ^ is_wbits st' <= AW' + nW'
                    /\ (pd + 112 <= W' \/ W' + 2 ^ is_wbits st' <= pd) /\ (NS + 7176 <= W' \/ W' + 2 ^ is_wbits st' <= NS)
                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk AW' (AW' + nW') /\ AW' mod 16 = 0
                    /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablock_shadow m' AW' nW').
    { intros WNZ'. destruct ow as [bw|]; [| exfalso; apply WNZ'; apply WO; reflexivity].
      destruct (MWX bw eq_refl) as (pW' & AW' & nW' & X). exists pW', AW', nW'. split; [discriminate| exact X]. }
    (* zlib 1.4: the array the copy's window block holds: the source twin's own array without a window; with one, the
       new block's bytes, whose first whave are the source's (the memcpy of whave bytes) *)
    assert (TW : exists A' : arr, arr_len A' = arr_len (is_window st')
               /\ (W' <> 0 -> MemRel.cells psegs m' W' 1 1 (arr_len A') (arr_get A') /\ wr_at psegs m' W' (arr_len A'))
               /\ (forall i, 0 <= i < arr_len A' -> 0 <= arr_get A' i < 256)
               /\ (forall i, 0 <= i < is_whave st -> arr_get A' i = arr_get A i)).
    { destruct (Z.eq_dec W' 0) as [WZ'|WNZ'].
      - exists (is_window st'). split; [reflexivity|]. split; [intros H; exfalso; exact (H WZ')|]. split; [exact RWIN|].
        intros i Hi. rewrite (CWA i Hi). symmetry. apply AAG. exact Hi.
      - assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
        destruct (WPr WNZ) as (WB0 & WLEN & _).
        destruct (WB' WNZ') as (wb' & RWB' & FEQ).
        pose proof (WHB WNZ) as (WH0 & WH1).
        assert (PW : 0 < 2 ^ is_wbits st') by (apply Z.pow_pos_nonneg; lia).
        exists (arr_init (2 ^ is_wbits st') (fun i => bv_unsigned (nth (Z.to_nat i) wb' (Z_to_bv 8 0)))).
        split; [rewrite arr_len_init; symmetry; exact WLEN|].
        split.
        { intros _. rewrite arr_len_init. split.
          - intros i Hi. rewrite arr_get_init. cbv beta.
            assert (IB : 0 <= i < Z.of_nat (Z.to_nat (2 ^ is_wbits st'))) by (rewrite Z2Nat.id by lia; exact Hi).
            exact (cb_cells1A m' W' _ wb' RWB' i IB).
          - pose proof RWB' as [_ WRX]. cbn [cells_size csize Nat.add] in WRX.
            rewrite Nat.add_0_r, Z2Nat.id in WRX by lia. exact WRX. }
        split.
        { intros i Hi. rewrite arr_get_init. cbv beta.
          pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) wb' (Z_to_bv 8 0))) as RB. unfold bv_modulus in RB.
          change (2 ^ Z.of_N 8) with 256 in RB. exact RB. }
        intros i Hi. rewrite arr_get_init. cbv beta.
        assert (IW : 0 <= i < is_whave st') by (rewrite EWH; exact Hi).
        (* the byte at i: the copy's = the source's (the first whave bytes are copied) = the source twin's array's *)
        replace (nth (Z.to_nat i) wb' (Z_to_bv 8 0)) with (nth (Z.to_nat i) wb (Z_to_bv 8 0)).
        (*      (         ): the side lias given the one fact they need (the placed DUA twin's form,          ) *)
        2:{ rewrite <- (nth_firstn_ltA _ (Z.to_nat (is_whave st')) (Z.to_nat i) wb) by first [(clear - IW; lia) | lia].
            rewrite <- (nth_firstn_ltA _ (Z.to_nat (is_whave st')) (Z.to_nat i) wb') by first [(clear - IW; lia) | lia].
            rewrite FEQ. reflexivity. }
        assert (IB : 0 <= i < Z.of_nat (Z.to_nat (2 ^ is_wbits st'))) by (rewrite Z2Nat.id by lia; lia).
        pose proof (cb_cells1A m W _ wb (WCC WNZ) i IB) as C1. cbv beta in C1.
        assert (IB2 : 0 <= i < arr_len (is_window st')) by (rewrite WLEN; lia).
        pose proof (WN WNZ i IB2) as C2.
        assert (EV : bv_unsigned (nth (Z.to_nat i) wb (Z_to_bv 8 0)) = arr_get (is_window st') i).
        { apply (cell1_detA m (W + 1 * i) _ _ C1 C2); [| apply RWIN; exact IB2].
          pose proof (bv_unsigned_in_range 8 (nth (Z.to_nat i) wb (Z_to_bv 8 0))) as RB. unfold bv_modulus in RB.
          change (2 ^ Z.of_N 8) with 256 in RB. exact RB. }
        rewrite EV. rewrite (CWA i Hi). symmetry. apply AAG. exact Hi. }
    destruct TW as (A' & TLEN & TCELL & TBY & TAG).
    split.
    { (*            srep_infTA = the 17b text's srep_infA block below, and TK *)
      unfold srep_infTA. split; [| exact TK].
      unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
      exists (iset_window (iset_window_blk (iset_self_blk st' bS) ow) A'). split.
      { split; [| exact RQ].   (* the copy's twin holds the source's requested pair (zlib's memcpy of the state) *)
        apply seq_copyA; [exact SQ| exact HO| | exact TAG| exact ALEN].
        rewrite TLEN, ALEN. destruct ow as [bw|]; [| exact CWL].
        assert (WNZ' : W' <> 0) by (intros E; apply (proj1 WO) in E; discriminate).
        assert (WNZ : W <> 0) by (intros E; apply WNZ'; apply WE; exact E).
        destruct (WPr WNZ) as (_ & WLEN & _). rewrite WLEN, EWB. reflexivity. }
      exists NS, W', h.
      eapply (A_icViewA.copy_closeA m m' _ _ HA pv pd z st' S W h NS W' bS ow A' z0 z1 b1 b2 b2' b3 b4 b5 SAt ZSC ISC CSC PDCC
                TLEN TCELL TBY WE WO).
      - exists (pS', AS', nS'). split; [exact LNS|]. cbn [fst snd]. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
        cbn [ZRepA.hka_hdr ZRepA.HKA_FA]. unfold A_hookStmt.HOOK_HDR_A. clear - ENS NSZ. split; lia.
      - unfold ZRepA.ogrant_atA. destruct ow as [bw|]; [| exact (proj2 WO eq_refl)].
        destruct (MWX bw eq_refl) as (pW' & AW' & nW' & LW & EW' & WSZ & _).
        assert (WNZ' : W' <> 0) by (intros E; apply WO in E; discriminate E).
        exists (pW', AW', nW'). split; [exact LW|]. cbn [fst snd]. rewrite (WLN WNZ'). unfold A_hookStmt.HOOK_HDR_A.
        clear - EW' WSZ. split; lia.
      - exact PD0.
      - exact PD8.
      - clear - PDR. unfold amem_rng, HIGHMEM_LO, SHB in PDR. lia.
      - exact PDI.
      - exact PDR.
      - rewrite ENS. clear - A16S. Z.div_mod_to_equations. lia.
      - clear - ABS ENS. lia.
      - clear - ABS ENS NSZ AH. lia.
      - unfold amem_rng, HIGHMEM_LO, SHB. clear - ABS ENS NSZ AH. lia.
      - intros WNZ'. destruct (WSM WNZ') as (pW' & AW' & nW' & _ & _ & EW' & WSZ & _ & _ & ABW & A16W & _).
        rewrite (WLN WNZ').
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABW.
        split; [rewrite EW'; clear - A16W; Z.div_mod_to_equations; lia|].
        split; [clear - ABW EW'; lia|]. split; [clear - ABW EW' WSZ AH; lia|].
        unfold amem_rng, HIGHMEM_LO, SHB. clear - ABW EW' WSZ AH. lia.
      - exact APN.
      - intros WNZ'. destruct (WSM WNZ') as (pW' & AW' & nW' & _ & _ & _ & _ & WA1 & WA2 & _).
        rewrite (WLN WNZ'). exact (conj WA1 WA2).
      - destruct PDB as (bD & HbD & DB1 & DB2). destruct bD as [[pD AD] nD]. unfold ab3_addr, ab3_size in DB1, DB2.
        cbn [fst snd] in DB1, DB2.
        destruct (blk_factsA _ _ _ _ _ _ _ _ HP'
                    (in_or_app _ _ _ (or_introl (in_map to_ablock _ _ (in_or_app _ _ _ (or_introl HbD))))))
          as (ABD & A16D & ASHD).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABD.
        eapply (shz0_of_ablock2A m' AD nD pd 112 ASHD); clear - ABD A16D DB1 DB2 PD8 AH; Z.div_mod_to_equations; lia.
      - eapply (shz0_of_ablock2A m' AS' nS' NS 7176 ASHS); clear - ABS A16S ENS NSZ AH; Z.div_mod_to_equations; lia.
      - intros WNZ'. destruct (WSM WNZ') as (pW' & AW' & nW' & _ & _ & EW' & WSZ & _ & _ & ABW & A16W & ASHW).
        rewrite (WLN WNZ').
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.AIMG_HI,
          OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.KLS in ABW.
        assert (0 < 2 ^ is_wbits st') by (apply Z.pow_pos_nonneg; lia).
        eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShzHeapA.shz_of_ablock_any psegs m' AW' nW' W' (2 ^ is_wbits st') ASHW);
          clear - ABW A16W EW' WSZ AH H; Z.div_mod_to_equations; lia. }
    split; [cbn [is_head iset_window iset_window_blk iset_self_blk iset_reqwrap iset_reqbits]; reflexivity|].
    exact CK.
  Qed.
End L2.
