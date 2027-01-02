(*            (shared C5               , rules               ):                            ,                 11-15 text                         (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*               EDITION 2 (          , the     's        /        word; SLOW row                       ): a SPEED edition of
   620c1572. The cut lemma hwj_cutG2's statement (the whole proof context at cut G2, 634 binders) keeps only the binders its own
   proof uses: 364 single-name hypothesis binders its proof never names are dropped (                ), with the same names
   dropped from its intros and from its one call in hwj_cutG1. That is the ONLY change: hwj_cutG2 is an internal helper no other
   text imports; every other closed name (inflate_HW_A, the other five cut lemmas, kfWA_someW, the W facts, nzW) is SAME by a
   kernel compare against 620c1572 (kc_ / eqchk_). The statement's elaboration was 1.75-2.58 s; it is now under the file's
   other sentences. *)
(*               r2,     (PROOF ONLY; no statement change): pruned lias (l.513-area 79 s, the D-split 5.3 s, WSZp 3.3 s,
   ret_pc_even 2.7 s); `clear` of the spent getr / D-facts before both register substs;     (4): kfWA_someW (a named kfWA
   equation: 3.2 s of the Qed), then the Qed of inflate_HW_A (10.7 s) cut into six named lemmas hwj_cutG1 / G2 / D1 .. D4
   (                 +                with Set Printing Implicit +                 each lemma's statement is the proof state at
   its cut point, its proof the original tactics). HOLE        hq4-hq6, dumps hq10. *)
(* g-residue (inflate() G6 case H-W, the composition,           ): inflate_HW_stmtA, case W (A_infwWJ) with a header
   record (hp <> 0):
   - the model: the twin sT (srep_infA) at the header address hp (as A_infwH), the ask on ist, on sT and on the
     head-erased twin iset_head sT 0 (InflatePHead.inflate_p_head), no SYNC entry;
   - the machine to updatewindow's entry: InflA_CallE.inf_entryA, the H-W entry bridge (A_infwHWE, ENT-H without the
     ask), InflA_CallWbh.inflate_call_uwAh over H1's header loop (LOOPHT, T form);
   - the model at updatewindow's entry: A_infwWm.infw_W_modelA (it holds at any record hd) / infw_W_splitA, tied to the
     machine's header run by A_infwHWt.hw_tieA (the record, and the live length Lh);
   - the socket (A_infwUwc.uwc_stmtA), with the continuation per outcome as case W's, plus the record: the srep twin
     carries the record's head id and length Lh; the frame runs case W's wx_frame on the record-patched memories
     (A_infwHJRp.patchA, as A_infwHX); the record crosses the socket byte by byte (A_infwHWr.hrepA_ptW). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateHead GzHeader InflateCarDef.
Import -(notations) ZIface InflateState GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import RTlsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CalleeR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameOccA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZtSyncA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_hookStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_infwStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHWStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHWE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHWm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwHWt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHWr. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHJRe. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHJRp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHX2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwUwc. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwEntry. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwK. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwJSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_ientX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWDm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zi Require A_infwHd0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_allocinjXF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_uwhookA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflFr6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_Lv7a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallB. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameFlagA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require HarnessFacts Prog InflateIeq InflateInvCall InflateCarrier
  InflateHmBridge InflateIeq16 InflatePadOk InflatePadObliv InflateResFacts Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6B InflCtx6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiInflHmU ZiInflHmWU ZiHdKept.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.CkP Require RegsFull BridgeKit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6U Require InflCallC InflInvC.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_En5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LvR5a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallE. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallH. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallWb. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallWbh. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallWm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflHdSA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflHdFrA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflArmT6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflHdLoopATH.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHPA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwHPtop.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require FrameShA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiInflRHU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflatePHead InflateIeqHW InflateInvApi.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require PropExec CatExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX2. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwX3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require A_infwWGm.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require InflateInvC InflateInvW InflateCarInflate InflateInvRun
  FillWinModel InflatePadObliv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zi Require ZiInflDU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LvR6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_CallG. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require InflA_LvR4a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require IbPostA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require IbPostKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowE1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ArmStmtA.   (* LAST *)
Import ListNotations.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).   (*               r2:     (          /                ): the value        's A_infwWX / A_infwWh set globally, now local there *)
#[local] Set Keyed Unification.   (*               r2:     ;        's AsanW/AInstanceF set it Global (l.21), its r2 edition is local *)
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlib.zt DslZlib.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablock.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Local Notation FKBo0 F := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABFake 0) F
                             (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0)).

Section HWJ.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AHEAP AI).
  Variable RESV : list (Z * Z).
  Hypothesis HSM0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameOccA.stack_malloc_occ6a AHEAPa 0.
  (* rH: the header loop with G4's heap fact read through *)
  Hypothesis LOOPHTH : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState,
    @InflHdLoopATH.hloop_stmtATH fx (A_infwHPA.HPI AI).
  Hypothesis ADLER : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState, @InflA_LvR5a.adler32_run6aF_any fx.
  Hypothesis CRC : forall fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState, @Ck6aStmtF.crc32_run6aF fx.
  Hypothesis DISPATCH : InflInvC.dispatch_okc_stmt.
  Hypothesis ENTRYC : InflCallC.entryc_stmt.
  Hypothesis PADC : InflCallC.padc_stmt.
  Hypothesis ENTWH : A_infwHWE.infw_entryHWA AI RESV.
  Hypothesis UWC : A_infwUwc.uwc_stmtA AI RESV.
  (** the heap laws the keep clause's reading and the heap step need (as A_infwJRp / A_infwX) *)
  Hypothesis FFA : FrameFlagA.fake_flag_a AI.
  Hypothesis FBLK : A_infwK.frame_blk_aX AI.
  Hypothesis FSH : A_infwX5.frame_sh_aX AI.
  (** rH:          's laws for HPI at the stack_malloc return memory *)
  Hypothesis FHB : FrameShA.frame_hb_a AI.
  Hypothesis FGEO : FrameShA.frame_geo_a AI.
  Hypothesis FREL : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.FrameA.fake_release_a AHEAPa.
  (** the model's result message is NULL or one of inflate's (A_infwRtop's MSGV) *)
  Hypothesis MSGV : forall (ans : option (Prog.blk * (Z -> Z))) (s : inflate_state) (zc : ZCall) (fl : Z),
    InflateInvC.UIc s -> InflateInvW.WCL s -> InflateInvCall.zcall_ok zc ->
    (zs_msg (zc_strm zc) = MSG_NULL \/ 10 <= zs_msg (zc_strm zc) <= 27) ->
    zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) = MSG_NULL
    \/ 10 <= zs_msg (zr_strm (snd (fst (HarnessFacts.inflate_p ivar_16 ans s zc fl)))) <= 27.

  (** an object in a heap block of the caller lies below ATOP (A_infwJRp's in_blocks_atop) *)
  Lemma in_blocks_atopW : forall L RNG st (LBk : list ablk3) FK m P n,
    AHEAPa L RNG st (map to_ablock LBk ++ FK) m -> in_blocksA LBk P n -> P + n <= ATOP.
  Proof.
    intros L RNG st LBk FK m P n HH (b & Hin & H1 & H2).
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_block_bounds AI L RNG st _ m (to_ablock b) HH
                  (in_or_app _ _ _ (or_introl (in_map _ _ _ Hin)))) as (_ & _ & B).
    unfold to_ablock in B. cbn in B. unfold ab3_addr, ab3_size in *. lia.
  Qed.

  Lemma buf_kept_reflW : forall o, ZtSyncA.buf_keptA o o.
  Proof. intros [l|]; cbn; [exists l; split; reflexivity | exact I]. Qed.

  (** SEQ keeps the head id (icoreq's 8th field) *)
  Lemma SEQ_headW : forall s1 s2, InflateIeq.SEQ s1 s2 -> is_head s1 = is_head s2.
  Proof.
    intros s1 s2 (E & _).
    exact (eq_sym (f_equal (fun t => snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst t)))))))))))))) E)).
  Qed.

  (** the block map: a found id is a listed id; a new head entry leaves the other ids' lookups *)
  Lemma bmapA_id_inW : forall bl (LBL : list ablk3) b blk, LibRepA.bmapA bl LBL b = Some blk -> In b (map fst bl).
  Proof.
    induction bl as [|[b' x] bl IH]; intros LBL b blk H; [discriminate H|]. destruct LBL as [|blk' LBL]; [discriminate H|].
    cbn in H. destruct (N.eqb_spec b' b) as [->|NE]; [left; reflexivity | right; exact (IH LBL b blk H)].
  Qed.
  Lemma bmapA_consW : forall bl (LBL : list ablk3) b0 x y b, b <> b0 ->
    LibRepA.bmapA ((b0, x) :: bl) (y :: LBL) b = LibRepA.bmapA bl LBL b.
  Proof. intros bl LBL b0 x y b NE. cbn. destruct (N.eqb_spec b0 b) as [E|E]; [exfalso; exact (NE (eq_sym E)) | reflexivity]. Qed.
  Lemma grant_consW : forall hdr bl (LBL : list ablk3) b0 x y b P n, b <> b0 ->
    ZRepA.grant_atA hdr (LibRepA.bmapA bl LBL) b P n ->
    ZRepA.grant_atA hdr (LibRepA.bmapA ((b0, x) :: bl) (y :: LBL)) b P n.
  Proof.
    intros hdr bl LBL b0 x y b P n NE (blk & E & H). exists blk. rewrite bmapA_consW by exact NE.
    split; [exact E | exact H].
  Qed.

  Lemma m32_smallW : forall x, 0 <= x < 2^32 -> DslBytes.m32 x = x.
  Proof.
    intros x Hx. unfold DslBytes.m32, DslBytes.ones32. change 4294967295 with (Z.ones 32).
    rewrite Z.land_ones by lia. apply Z.mod_small. lia.
  Qed.

  (** a saved register read back: Dsv at (q, o), then the two getr_mkR facts (A_infwJRp's sv) *)
  Local Ltac svW Dsv q o g r :=
    pose proof (Dsv q o ltac:(unfold InflCtx6a.ia_saved; cbn [In]; repeat (first [left; reflexivity | right]))) as SV;
    match type of g with ?gg _ ?k = _ =>
      let KK := fresh "KK" in assert (KK : Z_to_bv 5 q = k) by (apply bv_eq; reflexivity);
      rewrite KK in SV; clear KK; rewrite <- g, <- r; exact SV end.

  (** the footprint grows: IAFP and the flag pointer's facts carry over *)
  Lemma iafpA_le : forall (v : InflCtx6a.icvA) (RNG RNG' : footprint),
    InflCtx6a.IAFP v RNG -> ITreeAU2.fp_le RNG RNG' -> InflCtx6a.IAFP v RNG'.
  Proof.
    intros v RNG RNG' [H1 H2 H3 H4 H5 H6 H7 H8 H9] Hle. constructor.
    - intros P L0 HI. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H1 P L0 HI)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H2 H)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H3 H)).
    - intros H. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H4 H)).
    - exact (ITreeAU2.rng_fp_le _ _ _ _ Hle H5).
    - intros P L0 HI. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H6 P L0 HI)).
    - exact (ITreeAU2.rng_fp_le _ _ _ _ Hle H7).
    - (* IAFP r11 (       ): the window-shadow fields *)
      intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H8 P n A B D)).
    - intros P n A B D. exact (ITreeAU2.rng_fp_le _ _ _ _ Hle (H9 P n A B D)).
  Qed.

  Lemma fkpA_le : forall (v : InflCtx6a.icvA) (RNG RNG' : footprint) (flagp : Z),
    InflA_CallB.fkpA v RNG flagp -> ITreeAU2.fp_le RNG RNG' -> InflA_CallB.fkpA v RNG' flagp.
  Proof.
    intros v RNG RNG' flagp (A & B & C' & D & E) Hle.
    split; [exact A|]. split; [exact B|]. split; [exact C'|]. split; [exact D|].
    exact (ITreeAU2.rng_fp_le _ _ _ _ Hle E).
  Qed.

  (** the socket's heap-block form of an object's place (A_infwX6.inblk_of_grant / inblk_of_blocks) *)
  Lemma hb_of_grantW : forall bl (LB LBL : list ablk3) (FK : list ablock) F hdr b P n,
    ZRepA.grant_atA hdr (LibRepA.bmapA bl LBL) b P n -> 0 <= hdr ->
    exists p A0 k, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A0 k)
                       (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) /\ A0 <= P /\ P + n <= A0 + k.
  Proof.
    intros bl LB LBL FK F hdr b P n (blk & Eb & EP & EN) H0.
    exists (fst (fst blk)), (snd (fst blk)), (snd blk). split.
    - right. apply in_or_app. left. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap (fst (fst blk))) (snd (fst blk)) (snd blk))
        with (to_ablock blk). apply in_map. apply in_or_app. right. exact (A_infwX6.bmapA_InX _ _ _ _ Eb).
    - unfold ab3_addr, ab3_size in *. lia.
  Qed.

  Lemma hb_of_blocksW : forall (LB LBL : list ablk3) (FK : list ablock) F P n,
    in_blocksA (LB ++ LBL) P n ->
    exists p A0 k, In (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                         (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p) A0 k)
                       (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) /\ A0 <= P /\ P + n <= A0 + k.
  Proof.
    intros LB LBL FK F P n (b & Hb & B1 & B2).
    exists (fst (fst b)), (snd (fst b)), (snd b). split.
    - right. apply in_or_app. left. change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap (fst (fst b))) (snd (fst b)) (snd b))
        with (to_ablock b). apply in_map. exact Hb.
    - unfold ab3_addr, ab3_size in *. lia.
  Qed.

  (** a nonzero fact lia does not see: two disequalities in the context make every lia below split twice *)
  Definition nzW (x : Z) : Prop := x <> 0.

  Lemma iset_head_idW : forall s, iset_head (iset_head s 0) (is_head s) = s.
  Proof. intros []; reflexivity. Qed.

  (** the window through the head / length setters, as rewrite rules: a conversion through them makes the kernel
      reduce the state they are applied to *)
  Lemma is_window_headW : forall s h, is_window (iset_head s h) = is_window s.
  Proof. reflexivity. Qed.
  Lemma is_window_lenW : forall s l, is_window (iset_length s l) = is_window s.
  Proof. reflexivity. Qed.
  Lemma win_fields_headW : forall s h,
    is_window_blk (iset_head s h) = is_window_blk s /\ is_window (iset_head s h) = is_window s
    /\ is_wbits (iset_head s h) = is_wbits s /\ is_wsize (iset_head s h) = is_wsize s.
  Proof. intros s h. repeat split. Qed.
  Lemma isk_invA_lenW : forall s l S W pv, ZiRepA.isk_invA (iset_length s l) S W pv = ZiRepA.isk_invA s S W pv.
  Proof. reflexivity. Qed.
  Lemma isk_invA_headW : forall s h S W pv, ZiRepA.isk_invA (iset_head s h) S W pv = ZiRepA.isk_invA s S W pv.
  Proof. reflexivity. Qed.
  Lemma isk_invA_modeW : forall s md S W pv, ZiRepA.isk_invA (iset_mode s md) S W pv = ZiRepA.isk_invA s S W pv.
  Proof. reflexivity. Qed.

  (**      (              r2): kfWA at a granted state, by its definition (A_infwWm l.49-54). Rewriting with this named
      equation keeps the kernel from reducing HB.lv_fin / HB.lv_so while it checks the grant's live-length fact (that one
      conversion was 3.2 s of inflate_HW_A's Qed: HOLE        hq4 / hq5). Proof only. *)
  Lemma kfWA_someW : forall flush wh hd1 t (garb : Z -> Z -> Z) s,
    fst (A_infwWm.kfWA flush wh hd1 t garb (Some s))
    = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateHmBridge.lv_fin flush wh
        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateHmBridge.lv_so flush wh (Some (Z.to_N t, garb t))).
  Proof. reflexivity. Qed.

  (**               (    (4), proof only): the part of inflate_HW_A from cut point 2 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hwj_cutG2 :
      forall (L : ABase.alayout),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (LB LBL : list ablk3),
      forall (FK : list ablock),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo pv flush inp outp out_cap hp : Z),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      forall (hd : gz_header),
      forall (junk : list byte),
      let L0 : list ablock := @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK in
      forall (OIMG : AddrA.img_hi <= outp),
      forall (OAM : amem_rng outp out_cap),
      forall (OPOS : 0 < out_cap → amem_rng outp out_cap ∧ in_blocksA (LB ++ LBL) outp out_cap ∧ A_irwStmt.slice_okIA RNG m outp out_cap),
      forall (HAT : HA (is_head ist) = @Some Z hp),
      forall (HREP : hp ≠ 0 → hrepA m HA (is_head ist) hd),
      let RGE : list (Z * Z) := ZtRepA.head_rangesA HA (is_head ist, hd) in
      forall (HP0 : nzW hp),
      forall (sz : Z),
      forall (sT : inflate_state),
      forall (SQP : ZiSeqR.SEQr ist sT),
      forall (S W : Z),
      forall (GA : ZRepA.gzh_addrA HA (is_head sT) hp),
      forall (EhT : is_head sT = is_head ist),
      forall (ATL : @ATOP rc + 4096 <= lo),
      forall (HML : HIGHMEM_LO <= lo),
      forall (STZ : stk_shz0 psegs m (@bv_unsigned 64 sp) 17152),
      forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (m' : mem),
      forall (F : Z),
      forall (R : bvmap 5 word),
      forall (GR : ∀ x : word, m x ≠ @None byte → m' x ≠ @None byte),
      forall (FBK : @ABase.ablk rc F (F + 64)),
      let flagp : Z := AFake_iface.fflag L 0 F in
      forall (KP : FrameA.fk_keep L0 m m'),
      forall (hb : InflHdSA.hbufsA),
      forall (HBOF : A_infwHWE.hb_ofA HA (is_head ist) hd hb),
      let v : InflCtx6a.icvA := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp in
      let vB : InflCtx6a.icvA := A_infwK.icv_lbA v (FKBo0 F :: L0) in
      forall (sJ0 : inflate_state),
      forall (cJ0 : icall),
      forall (rJ0 : iregs),
      let r1 : iregs := InflCallC.rpad rJ0 in
      let wJ : iw := {| w_s := sJ0; w_c := InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0); w_r := r1 |} in
      forall (x' : InflateHead.hw),
      forall (Lh : Z),
      let sl : inflate_state := InflA_CallG.slA (InflatePHead.whd x'.1 0) in
      forall (HWB : W = 0),
      let put1 : Z := ir_put r1 in
      forall (n0 rt : Z),
      forall (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word),
      forall (M4 : mem),
      let cl : icall := InflA_CallG.clA vB (InflatePHead.whd x'.1 0) in
      let rU : iregs := irset_ret (irset_next r1 n0) rt in
      forall (HRP : InflHdSA.hrepA6 M4 (InflCtx6a.ca_hd vB) hb x'.2),
      forall (HREL : ZiHdKept.hrel hd x'.2),
      forall (wp : iw),
      forall (wh : iw),
      forall (hd1 : gz_header),
      forall (EALL : ∀ g : zghost, @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd g = @Prog.MRet (inflate_state * ZRet * gz_header * zghost) (A_infwWm.HB.lv_fin flush wh (A_infwWm.HB.lv_so flush wh (A_infwWm.HW.hk_ans G0 g)), hd1, A_infwWm.HW.hk_after req_fa (shl32 1 (is_wbits sl)) 1 g)),
      forall (HDx : hd1 = x'.2),
      forall (LRG : 0 <= Lh < 2 ^ 32),
      forall (AN0 : 0 <= @d_alloc_n aptrA zt zobj d),
      forall (AN1 : @d_alloc_n aptrA zt zobj d + 1 < 2 ^ 31),
      forall (BKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (IV : ZiRepA.isk_invA sT S W pv),
      forall (SIMG : AddrA.img_hi <= S),
      forall (S47 : S + 7176 <= 2 ^ 47),
      forall (SAM : amem_rng S 7176),
      forall (PAM : amem_rng pv 112),
      forall (FLB : @ABase.ablk rc flagp (flagp + 1)),
      forall (ALo : 140735332483072 <= @ATOP rc),
      forall (FG : @A_infwX1.fgeoA rc L),
      forall (XL : A_infwX1.xlayA L (@bv_unsigned 64 sp) F flagp),
      forall (FAT : F + 64 <= @ATOP rc),
      forall (PU : 0 <= put1 <= out_cap),
      forall (LOSP' : lo + 17152 <= @bv_unsigned 64 sp),
      forall (SPH : @bv_unsigned 64 sp <= 2 ^ 47),
      forall (SUBR : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → MemRel.in_franges RGE x),
      let MP : mem := A_infwHJRp.patchA hp hb x'.2 m' M4 in
      forall (GR4P : ∀ x : word, m' x ≠ @None byte → MP x ≠ @None byte),
      forall (KA : MemRel.agree_out (A_infwX1.xbigA L (@bv_unsigned 64 sp) (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) S pv outp put1 W (@arr_len Z (is_window sT))) m MP),
      forall (FAB1 : @bv_unsigned 64 sp - 640 - 31 <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= @bv_unsigned 64 sp - 640),
      forall (WMA4 : wmono psegs m M4),
      forall (sU1 : inflate_state),
      forall (d' : DS),
      forall (st' : PStateA),
      forall (RNG' : footprint),
      forall (m3 : mem),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FPL : ITreeAU2.fp_le RNG RNG'),
      forall (b0 : N),
      forall (p0 : aptrA),
      let WSZ : Z := 2 ^ is_wbits sl in
      forall (ED : d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d ([(b0, (p0, req_fa WSZ 1))] ++ @d_blocks aptrA zt zobj d)) (m32 (@d_alloc_n aptrA zt zobj d + 1))),
      forall (A0 : Z),
      forall (SO3 : psa_so st' = psa_so s),
      forall (AEF3 : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m3 d'),
      forall (FR3 : ∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (FKBo0 F :: L0) (InflCtx6a.ca_CSP vB) a → ¬ A_hookStmt.hook_XA a → ¬ InflCtx6a.ca_S vB + 68 <= a < InflCtx6a.ca_S vB + 96 → ¬ shadow_of (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.ca_CSP vB) → A_infwUwc.eqonUA M4 m3 a),
      forall (s'' : inflate_state),
      forall (Eb0 : b0 = Z.to_N (@d_alloc_n aptrA zt zobj d)),
      forall (gU : Z → Z),
      let vG : InflCtx6a.icvA := A_infwUwc.icv_setwA vB (A0 + A_hookStmt.HOOK_HDR_A) WSZ in
      forall (HBL : @A_infwX4.hblA rc L0 F flagp),
      forall (FLagb : AddrA.img_hi <= flagp < 2 ^ 63),
      forall (RECB : ∀ a : Z, hfpA HA (is_head ist) hd a → 0 <= a < 2 ^ 64 ∧ ABase.in_block (FKBo0 F :: L0) a ∧ AddrA.img_hi <= a ∧ ¬ S <= a < S + 7176 ∧ ¬ MemRel.in_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] a ∧ ¬ shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) <= a < shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      let RL : bvmap 5 word := mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 0) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6' in
      forall (RD : bvmap 5 word),
      let m2 : mem := InflA_Lv7a.lv_memEF m3 (InflCtx6a.ca_NF vG) (shadow_of (InflCtx6a.ca_NF vG)) flagp in
      forall (MSD : mstepsF Segs6a.s6a_segs RNG' (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} RL (SymEx2Expr.zw InflA_Lv5a.lv5_RU) m3 Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} RD (SymEx2Expr.zw (Z.land (@bv_unsigned 64 (PropExec.getr (InflCtx6a.ca_R0 vG) (Z_to_bv 5 1))) (-2))) m2 Segs6a.s6a_rom)),
      forall (D2 : PropExec.getr RD 2 = SymEx2Expr.zw (InflCtx6a.ca_sp vG)),
      forall (D10 : PropExec.getr RD 10 = SymEx2Expr.zw (InflA_LvR4a.retvA vG (irset_next r1 n0))),
      forall (Dsv : ∀ q o : Z, @In (Z * Z) (q, o) InflCtx6a.ia_saved → PropExec.getr RD (Z_to_bv 5 q) = PropExec.getr (InflCtx6a.ca_R0 vG) (Z_to_bv 5 q)),
      forall (D3 : PropExec.getr RD 3 = PropExec.getr RL 3),
      forall (D4 : PropExec.getr RD 4 = PropExec.getr RL 4),
      forall (HI : ir_in rJ0 = InflCtx6.cv_NI (InflFr6a.iaU vB) - 4),
      forall (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32),
      forall (EGRTs : ∀ (b : Prog.blk) (g0 : Z → Z), (HarnessFacts.inflate_p ivar_16 (@Some (Prog.blk * (Z → Z)) (b, g0)) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1 = HarnessFacts.leave_tail flush (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) b g0) (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ic_next_out (Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0)))) (Infl6B.cR cJ0 rJ0) rJ0),
      forall (istX : inflate_state),
      forall (zrX : ZRet),
      forall (EX : A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 (@Some inflate_state sU1) = (istX, zrX, hd1)),
      forall (SQ1 : InflateIeq.SEQ istX (iset_head s'' (is_head sT))),
      forall (CARG : InflateCarDef.CAR istX),
      forall (Rrc : - 2 ^ 31 <= zr_rc zrX < 2 ^ 31),
      forall (Rcons : -4 <= zr_consumed zrX <= @zlength Z inb),
      forall (Rolen : 0 <= @zlength Z (zr_output zrX) <= out_cap),
      forall (Rbytes : @Forall Z (λ b : Z, 0 <= b < 256) (zr_output zrX)),
      forall (Xg : inflate_state),
      forall (EXg : Xg = HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6C.sL (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0) (Z.to_N (@d_alloc_n aptrA zt zobj d)) gU) (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ir_put rJ0) (ir_out rJ0 - ir_left rJ0)),
      forall (EU1h : iset_head s'' (is_head sT) = iset_length Xg Lh),
      forall (CAR2 : InflateCarDef.CAR Xg),
      forall (XB2 : is_window_blk Xg = @Some Prog.blk (Z.to_N (@d_alloc_n aptrA zt zobj d))),
      forall (RG2 : ZiRepA.isk_rangesA Xg),
      forall (EZc : zrX = zret_of_icall (InflCallC.cunpad cl) (InflA_LvR4a.retvA vG (irset_next r1 n0))),
      forall (UB2 : is_window_blk s'' = @Some Prog.blk b0),
      forall (ESB0 : is_self_blk sT = is_self_blk ist),
      forall (ESELF : is_self_blk s'' = is_self_blk ist),
      forall (NSELF : is_self_blk ist ≠ b0),
      forall (RF : 8 * (shadow_of F - 2147450880) <= F < 8 * (shadow_of F - 2147450880) + 8),
      forall (FB : 0 <= F ∧ F + 8 <= 2 ^ 64 ∧ 0 <= shadow_of F ∧ shadow_of F + 8 <= 2 ^ 64 ∧ 0 <= flagp ∧ flagp + 1 <= 2 ^ 64),
      forall (AG3 : MemRel.agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] m3 m2),
      forall (WM2 : wmono psegs m3 m2),
      forall (WXS0 : ∀ a : Z, MemRel.in_franges [] a → S <= a < S + 7176),
      forall (Lout3 : MemRel.cells Segs6a.s6a_segs m3 (InflCtx6a.ca_P0 (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 1 1 (ir_put rU) (@arr_get Z (ic_outbuf cl))),
      forall (LmapS3 : MemRel.mapped m3 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 7176),
      forall (LmapP3 : MemRel.mapped m3 (InflCtx6a.ca_P0 (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) (InflCtx6a.ca_NO (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp))),
      forall (LmapW3 : WSZ ≠ 0 → MemRel.mapped m3 (A0 + A_hookStmt.HOOK_HDR_A) WSZ),
      forall (Sstk3 : shz0 Segs6a.s6a_segs m3 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (qa : Z),
      forall (RA : 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384 < 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) + 8),
      forall (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384) = 2048),
      forall (ZC3 : shz0 psegs m2 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (OAMp : 0 < put1 → amem_rng outp put1),
      forall (WAM : 0 < @arr_len Z (is_window sT) → amem_rng W (@arr_len Z (is_window sT))),
      forall (RGSH : ∀ P n : Z, amem_rng P n → 0 < n → MemRel.disj_franges RGE (shadow_of P) (Z.of_nat (nshz P n))),
      forall (AMCS : amem_rng (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Z4P : stk_shz0 psegs MP (@bv_unsigned 64 sp) 17152),
      forall (Z4 : stk_shz0 psegs M4 (@bv_unsigned 64 sp) 17152),
      forall (MI2 : mem_inv psegs m2),
      forall (RT2 : RtCellsA.rt_cellsA m2),
      forall (STK2 : stk psegs m2 lo (@bv_unsigned 64 sp)),
      forall (KEEPX : FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, out_cap); (W, @arr_len Z (is_window sT)); (F, 64); (shadow_of F, 8)] L0 m' MP),
      forall (HCIr : ∀ iv : Z * Z, @In (Z * Z) iv (@AMalloc_iface.aci rc AI) → 0 <= iv.1 ∧ iv.2 <= ABase.AIMG_HI),
      forall (OBJ : ∀ a : Z, S <= a < S + 7176 ∨ pv <= a < pv + 112 ∨ outp <= a < outp + out_cap ∨ W <= a < W + @arr_len Z (is_window sT) ∨ A_hookStmt.hook_XA a → infXA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv ist outp out_cap hp x'.2 a),
      forall (HP2 : AHEAPa L RNG' (psa_m st') ({| ABase.ab_kind := ABase.ABHeap p0; ABase.ab_addr := A0; ABase.ab_size := req_fa WSZ 1 |} :: L0) m2),
      forall (OWG : 0 < WSZ → AddrA.img_hi <= A0 + 32),
      forall (DZW : SymAux.sep pv 112 (A0 + 32) WSZ),
      forall (DSW : SymAux.sep S 7176 (A0 + 32) WSZ),
      forall (WSZp : 256 <= WSZ <= 32768),
      forall (EWL2 : @arr_len Z (is_window s'') = WSZ),
      forall (EH1 : is_head sT = is_head istX),
      forall (EWB1 : is_window_blk s'' = is_window_blk istX),
      forall (ESB1 : is_self_blk s'' = is_self_blk istX),
      forall (EWi : is_window_blk ist = @None Prog.blk),
      forall (wf : iw),
      forall (rcf : Z),
      forall (NAif : ic_next_in cl + ic_avail_in cl = @zlength Z inb + 4),
      forall (Nof : 0 <= ic_next_out cl),
      forall (NAof : ic_next_out cl + ic_avail_out cl = out_cap),
      forall (NPutf : ic_next_out cl = ir_put (w_r wf)),
      forall (ERWf : w_r wf = w_r wJ),
      forall (APO : 0 < out_cap → (outp + out_cap <= F ∨ F + 64 <= outp) ∧ (outp + out_cap <= flagp ∨ flagp + 1 <= outp)),
      forall (F47 : 0 <= F ∧ F + 64 <= 2 ^ 47),
      forall (AMW' : amem_rng (A0 + 32) WSZ),
      forall (W16 : (A0 + 32) mod 16 = 0),
      forall (A0p : 0 < A0 + 32),
      forall (AWhi : A0 + 32 + WSZ <= 2 ^ 47),
      forall (WRZ : wr_at psegs m2 pv 112),
      forall (ZS2 : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m2 pv S {| CkZAgree.ZI.zs_total_in := ic_total_in cl; CkZAgree.ZI.zs_total_out := ic_total_out cl; CkZAgree.ZI.zs_adler := ic_adler cl; CkZAgree.ZI.zs_data_type := ic_data_type cl; CkZAgree.ZI.zs_msg := ic_msg cl |}),
      forall (CUR2 : zi_cursorsA m2 pv (inp - 4 + ic_next_in cl) (ic_avail_in cl) (outp + ic_next_out cl) (ic_avail_out cl)),
      forall (APs : ZiRepA.isk_apartA pv S W sT),
      forall (ZS3 : shz0 psegs m2 pv 112),
      forall (SS3 : shz0 psegs m2 S 7176),
      forall (SW3 : 0 < WSZ → shz psegs m2 (A0 + 32) WSZ),
      forall (SC2 : ISLayout.isl_scalars psegs AddrA.d_lenfix AddrA.d_distfix m2 S {| ISLayout.q_strm := pv; ISLayout.q_window := A0 + 32 |} (iset_head s'' hp)),
      forall (CL2 : MemRel.cells psegs m2 (S + 168) 2 2 320 (@arr_get Z (is_lens (iset_head s'' hp)))),
      forall (CW2 : MemRel.cells psegs m2 (S + 808) 2 2 288 (@arr_get Z (is_work (iset_head s'' hp)))),
      forall (CC2 : MemRel.cells psegs m2 (S + 1384) 4 4 1444 (@arr_get Z (is_codes (iset_head s'' hp)))),
      forall (WC2 : WSZ ≠ 0 → MemRel.cells psegs m2 (A0 + 32) 1 1 WSZ (@arr_get Z (is_window (iset_head s'' hp)))),
      evtF psegs RNG' (@infw_postA rc AI ra sp gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap hp inb ist hd m (istX, zrX, hd1, d') st' RNG') (MS RL FR (wz InflA_Lv5a.lv5_RU) fc (@None word) m3 (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk L0 OIMG OAM OPOS HAT HREP RGE HP0 sz sT SQP S W GA EhT ATL HML STZ RAE FRM0 m' F R GR FBK flagp KP hb HBOF v vB sJ0 cJ0 rJ0 r1 wJ x' Lh sl HWB put1 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 cl rU HRP HREL wp wh hd1 EALL HDx LRG AN0 AN1 BKS IV SIMG S47 SAM PAM FLB ALo FG XL FAT PU LOSP' SPH SUBR MP GR4P KA FAB1 WMA4 sU1 d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL b0 p0 WSZ ED A0 SO3 AEF3 FR3 s'' Eb0 gU vG HBL FLagb RECB RL RD m2 MSD D2 D10 Dsv D3 D4 HI HO EGRTs istX zrX EX SQ1 CARG Rrc Rcons Rolen Rbytes Xg EXg EU1h CAR2 XB2 RG2 EZc UB2 ESB0 ESELF NSELF RF FB AG3 WM2 WXS0 Lout3 LmapS3 LmapP3 LmapW3 Sstk3 qa RA E2048 ZC3 OAMp WAM RGSH AMCS Z4P Z4 MI2 RT2 STK2 KEEPX HCIr OBJ HP2 OWG DZW DSW WSZp EWL2 EH1 EWB1 ESB1 EWi wf rcf NAif Nof NAof NPutf ERWf APO F47 AMW' W16 A0p AWhi WRZ ZS2 CUR2 APs ZS3 SS3 SW3 SC2 CL2 CW2 CC2 WC2.
        exists (@PropExec.mkst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.mkFP FR fc) RD
                  (SymEx2Expr.zw (Z.land (bv_unsigned (getr (InflCtx6a.ca_R0 vG) 1)) (-2))) m2 Segs6a.s6a_rom).
        split; [exact MSD|].
        (* ---- the post ---- *)
        unfold infw_postA. cbn beta iota.
        split; [exact FPL|].
        pose proof (RegsFull.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG' _ _ MSD)
                      ltac:(unfold RL; apply RegsFull.rfull_mkR)) as HRD.
        cbn [ms_regs PropExec.mkst] in HRD.
        destruct HRD as (z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18
                         & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ERD).
        subst RD.
        (* the exit registers: the saved ones read back, sp, gp / tp, a0 = updatewindow's 0 through inflate's ret *)
        destruct (BridgeKit.getr_mkR z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23
                    z24 z25 z26 z27 z28 z29 z30 z31)
          as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
              & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
        destruct (BridgeKit.getr_mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19
              & h20 & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
        change (InflCtx6a.ca_R0 vG) with (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) in Dsv.
        assert (E1 : z1 = ra) by (svW Dsv 1 632 g1 h1).
        assert (E8 : z8 = s0) by (svW Dsv 8 624 g8 h8).
        assert (E9 : z9 = s1) by (svW Dsv 9 616 g9 h9).
        assert (E18 : z18 = s2) by (svW Dsv 18 608 g18 h18).
        assert (E19 : z19 = s3) by (svW Dsv 19 600 g19 h19).
        assert (E20 : z20 = s4) by (svW Dsv 20 592 g20 h20).
        assert (E21 : z21 = s5) by (svW Dsv 21 584 g21 h21).
        assert (E22 : z22 = s6) by (svW Dsv 22 576 g22 h22).
        assert (E23 : z23 = s7) by (svW Dsv 23 568 g23 h23).
        assert (E24 : z24 = s8) by (svW Dsv 24 560 g24 h24).
        assert (E25 : z25 = s9) by (svW Dsv 25 552 g25 h25).
        assert (E26 : z26 = s10) by (svW Dsv 26 544 g26 h26).
        assert (E27 : z27 = s11) by (svW Dsv 27 536 g27 h27).
        assert (E2 : z2 = sp)
          by (rewrite <- g2, D2; change (SymEx2Expr.zw (InflCtx6a.ca_sp vG)) with (Z_to_bv 64 (bv_unsigned sp));
              apply Z_to_bv_bv_unsigned).
        unfold RL in D3, D4.
        (* zlib 1.4: the registers at lv5_RU are read off the goal (no register is named here) *)
        lazymatch eval unfold RL in RL with
        | mkR ?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9 ?q10 ?q11 ?q12 ?q13 ?q14 ?q15 ?q16 ?q17 ?q18 ?q19 ?q20 ?q21
              ?q22 ?q23 ?q24 ?q25 ?q26 ?q27 ?q28 ?q29 ?q30 ?q31 =>
            destruct (BridgeKit.getr_mkR q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22
                        q23 q24 q25 q26 q27 q28 q29 q30 q31) as (_ & _ & l3 & l4 & _)
        end.
        assert (E3 : z3 = gp) by (rewrite <- g3, D3, l3; exact h3).
        assert (E4 : z4 = wz RATP_A) by (rewrite <- g4, D4, l4; exact h4).
        assert (EZR : zr_rc zrX = InflA_LvR4a.retvA vG (irset_next r1 n0)) by (rewrite EZc; reflexivity).
        assert (E10 : z10 = wz (zr_rc zrX)) by (rewrite <- g10, D10, EZR; reflexivity).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
        (*      (as A_infwHJRp): the getr / D-facts are spent; the subst then rewrites RUN only (smaller Qed) *)
        clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31
              Dsv D2 D3 D4 D10.
        subst z1 z2 z3 z4 z8 z9 z10 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27.
        exists z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR, fc, m2,
          [(b0, (p0, req_fa WSZ 1))], [(p0, A0, req_fa WSZ 1)].
        split.
        { replace (getr (InflCtx6a.ca_R0 vG) 1) with ra by (symmetry; exact h1).
          rewrite (InflA_Lv7a.land_m2_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE), ERP.
          change (SymEx2Expr.zw (bv_unsigned ra)) with (Z_to_bv 64 (bv_unsigned ra)). rewrite Z_to_bv_bv_unsigned. reflexivity. }
        split; [exact FRM0|].
        (* the D-state: the window's id prepended, the counter advanced *)
        split; [rewrite ED; destruct d; reflexivity|].
        split; [rewrite ED; cbn [d_alloc_n sd_alloc_n sd_blocks]; rewrite m32_smallW by (clear - AN0 AN1; lia);
                clear - AN0 AN1; lia|].
        split.
        { cbn [map fst]. intros b [<- | []]. rewrite ED. cbn [d_alloc_n sd_alloc_n sd_blocks].
          rewrite m32_smallW by (clear - AN0 AN1; lia). rewrite Eb0, Z2N.id by (clear - AN0; lia). clear - AN0. lia. }
        split; [cbn [map fst]; constructor; [intros [] | constructor]|].
        split; [cbn [LibRepA.lbl_relA]; exact (conj eq_refl (conj eq_refl I))|].
        (* the heap: the hbuf frame released, the window's block joined *)
        split.
        { refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ _ HP2).
          unfold L0. rewrite !map_app. cbn [map]. rewrite <- !app_assoc. cbn [app]. apply Permutation_middle. }
        split; [exact SO3|].
        split.
        { apply (A_uwhookA.aef_cells_eqonU m3 m2 d' AEF3). intros a Ha. unfold A_uwhookA.eqonU.
          split; [| exact (WM2 (Mem.wa a))].
          apply AG3. rewrite Mem.wa_unsigned by (clear - Ha; lia). cbn [MemRel.in_franges].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FBK.
          clear - Ha FBK RF FLagb. lia. }
        split; [exact MI2|]. split; [exact RT2|]. split; [exact STK2|].
        split.
        { unfold INFW_STACK_A. change (768 + 16384) with 17152.
          exact (A_infwWX.wx_stz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) L0 L M4 m3 m2 (bv_unsigned sp)
                   lo F flagp S [] Z4 XL FG ATL HML LOSP' FBK FLB SAM FR3 AG3 WXS0 ZC3). }
        split.
        { (* the frame: case W's wx_frame at the record-patched memories MP / m3p / m2p (as A_infwHX at the exit),
             then off the final record, which infXA spares *)
          intros a Ha Hcl Hx. rewrite HDx in Hx.
          pose proof (ZiHdKept.hrel_short hd (snd x') HREL (InflHdFrA.hshort_of_hrepA6 M4 hp hb (snd x') HRP)) as KEPT.
          set (m3p := A_infwHJRp.patchA hp hb (snd x') m' m3).
          set (m2p := InflA_Lv7a.lv_memEF m3p F (shadow_of F) flagp).
          pose proof (A_infwX1.lv_memEF_agree m3p F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                        ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3P.
          pose proof (A_infwX1.lv_memEF_grows m3p F (shadow_of F) flagp) as GR3P.
          change (InflA_Lv7a.lv_memEF m3p F (shadow_of F) flagp) with m2p in AG3P, GR3P.
          assert (WM2P : wmono psegs m3p m2p) by exact (ShadowKitA.wmono_grow psegs m3p m2p GR3P).
          assert (WMAP : wmono psegs m MP) by exact (ShadowKitA.wmono_grow psegs m MP (fun x H => GR4P x (GR x H))).
          assert (AG3m : MemRel.agree_out RGE m3 m3p).
          { intros x Hx'. unfold m3p. apply A_infwHX2.patchA_off. intros B. exact (Hx' (SUBR _ B)). }
          assert (ZC3P : shz0 psegs m2p (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
          { apply (ShadowE1.shz0_agree psegs _ m3p m2p _ _ AG3P);
              [| exact (ShadowE1.shz0_agree psegs _ m3 m3p _ _ AG3m (RGSH _ _ AMCS ltac:(clear; lia)) Sstk3)].
            intros y Hy D. rewrite E2048 in Hy. cbn [MemRel.in_franges] in D.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FBK, FLB.
            clear - Hy D RA RF FBK FLB FAT ATL LOSP' FAB1 SPH ALo. lia. }
          destruct (A_infwWX.wx_frame (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) L0 L m m' MP m3p m2p _
                      (bv_unsigned sp) lo F flagp S pv outp out_cap put1 W (arr_len (is_window sT)) [] KA KP KEEPX
                      WMAP STZ Z4P XL FG ATL HML LOSP' FBK FLB HBL HCIr SAM PAM (fun H => proj1 (OPOS H)) WAM PU OBJ
                      (fun a0 Ha0 Hc0 H10 H20 H30 =>
                         A_infwHWr.eqon_patchW M4 m3 m' hp hb (snd x') a0 Ha0 (FR3 a0 Ha0 Hc0 H10 H20 H30))
                      AG3P WXS0 WM2P ZC3P a Ha Hcl Hx) as (E1 & E2).
          assert (NR : ~ InflHdSA.hfpA6 hp hb (snd x') (bv_unsigned (Mem.wa a))).
          { rewrite (Mem.wa_unsigned a Ha). intros B. apply Hx. unfold infXA. right; right; right; left.
            split; [exact HP0 | exact (A_infwHX2.hfpA6_dslA HA (is_head ist) hp hb hd (snd x') a HAT HBOF KEPT B)]. }
          assert (E3 : m2 (Mem.wa a) = m2p (Mem.wa a))
            by exact (A_infwHX2.lv_memEF_pt m3 m3p F (shadow_of F) flagp (Mem.wa a)
                        (eq_sym (A_infwHX2.patchA_off hp hb (snd x') m' m3 _ NR))).
          split; [rewrite E3; exact E1|]. rewrite (A_infwHWr.wview_ptW _ _ _ E3). exact E2. }
        split; [exact Rrc|].
        (* the blocks: the window's id joined, the state's own kept *)
        split.
        { unfold LibRepA.inf_blksA. cbn [map fst app].
          rewrite <- ESB1, <- EWB1, ESELF, UB2, EWi. cbn [LibRepA.oblkA app]. apply perm_swap. }
        (* 6. srep at the return: the twin is the socket's s'', with its window at A0 + 32 *)
        split.
        { cbn [app]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
          (* zlib 1.4: SEQr = SEQ and the same requested pair (as A_infwWJ; the head and the length stores keep it) *)
          assert (RQ1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.rqp (iset_head s'' (is_head sT))
                        = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.rqp istX).
          { refine (eq_trans (f_equal OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.rqp EU1h) _).
            refine (eq_trans (ZiKeepRq.rqp_set_length _ _) _).
            rewrite EXg.   (* Xg is the remembered granted state (l.804) *)
            refine (eq_trans (A_infwWGm.w_grant_rqpA (InflFr6a.iaU vB) sT (mkZCall inb out_cap z) flush
                                (iset_head sJ0 (is_head sT)) cJ0 rJ0 (d_alloc_n d) gU HI HO EGRTs) _).
            refine (eq_trans (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.seqr_rqp _ _ SQP) _).
            symmetry.
            pose proof (A_infwWGm.w_grant_rqpmA req_fa G0 ist (mkZCall inb out_cap z) flush hd wh hd1 _ (d_alloc_n d) sU1
                          EALL) as K.
            cbv zeta in K. rewrite EX in K. exact K. }
          exists (iset_head s'' (is_head sT)). split; [exact (conj SQ1 RQ1)|]. exists S, (A0 + 32), hp.
          unfold ZiRepA.srep_infA_at_hz. rewrite EZc.
          change (is_window (iset_head s'' (is_head sT))) with (is_window s'').
          change (is_window_blk (iset_head s'' (is_head sT))) with (is_window_blk s'').
          change (is_self_blk (iset_head s'' (is_head sT))) with (is_self_blk s'').
          split; [exact ZS2|].
          split; [exact GA|].
          split; [exact SC2|].
          split; [exact CL2|]. split; [exact CW2|]. split; [exact CC2|].
          split; [intros _; rewrite EWL2; exact (WC2 ltac:(clear - WSZp; lia))|].
          split; [rewrite EU1h; apply A_infwHWm.isk_rangesA_lenH; [exact RG2 | exact LRG]|].
          split.
          { unfold ZiRepA.isk_blocksA. cbn [iset_head is_self_blk is_reqwrap is_reqbits is_window_blk is_window].
            rewrite ESELF, UB2, EWL2. cbn [ZRepA.ogrant_atA].
            split.
            - apply grant_consW; [exact NSELF|]. rewrite <- ESB0. exact BKS.
            - exists (p0, A0, req_fa WSZ 1). cbn [LibRepA.bmapA]. rewrite N.eqb_refl.
              split; [reflexivity|]. cbn [fst snd]. split; [reflexivity|]. unfold req_fa. clear; lia. }
          split.
          { unfold ZiRepA.isk_wrA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [iset_head is_window]. rewrite EWL2.
            split; [exact (wr_at_transport psegs m3 m2 S 7176
                             (A_infwWX.wr_at_of_mapped m3 S 7176 LmapS3 ltac:(clear - SIMG; lia) ltac:(clear - S47; lia))
                             WM2)|].
            split; [| exact WRZ].
            intros _. exact (wr_at_transport psegs m3 m2 (A0 + 32) WSZ
                               (A_infwWX.wr_at_of_mapped m3 (A0 + 32) WSZ (LmapW3 ltac:(clear - WSZp; lia))
                                  (OWG ltac:(clear - WSZp; lia)) ltac:(clear - AWhi; lia)) WM2). }
          split.
          { unfold ZiRepA.isk_apartA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [iset_head is_window]. rewrite EWL2.
            red in DZW, DSW.
            split; [exact (proj1 APs)|]. intros _. split; [clear - DZW; lia | clear - DSW; lia]. }
          split.
          { assert (IV0 : ZiRepA.isk_invA sT S 0 pv) by (rewrite <- HWB; exact IV).
            assert (EWLX : arr_len (is_window Xg) = WSZ).
            { rewrite <- EWL2, <- (is_window_headW s'' (is_head sT)), EU1h, is_window_lenW. try rewrite <- EXg.
              reflexivity. }
            change (ZiRepA.isk_invA (iset_head s'' (is_head sT)) S (A0 + 32) pv).
            rewrite EU1h, isk_invA_lenW. try rewrite <- EXg.
            apply (A_infwWGm.isk_invA_winW Xg sT S (A0 + 32) pv (Z.to_N (d_alloc_n d)) CAR2 IV0 XB2).
            - clear - A0p. lia.
            - exact W16.
            - exact (OWG ltac:(clear - WSZp; lia)).
            - rewrite EWLX. exact AWhi.
            - rewrite EWLX. exact AMW'. }
          unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE. cbn [iset_head is_window].
          split; [exact ZS3|]. split; [exact SS3|].
          intros _. rewrite EWL2. exact (SW3 ltac:(clear - WSZp; lia)). }
        (* 7. the cursors *)
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          replace (inp + (ic_next_in cl - 4)) with (inp - 4 + ic_next_in cl) by ring.
          replace (zlength inb - (ic_next_in cl - 4)) with (ic_avail_in cl) by (clear - NAif; lia).
          rewrite IbPostKitA.zlength_slice0A by exact Nof.
          replace (out_cap - ic_next_out cl) with (ic_avail_out cl) by (clear - NAof; lia).
          exact CUR2. }
        (* 8. the output *)
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          assert (NP1 : ic_next_out cl = put1) by (rewrite NPutf, ERWf; reflexivity).
          rewrite NP1.
          assert (WRO : wr_at psegs m2 outp out_cap)
            by exact (wr_at_transport psegs m3 m2 outp out_cap
                        (A_infwWX.wr_at_of_mapped m3 outp out_cap LmapP3 OIMG ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia))
                        WM2).
          assert (DO : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] outp put1).
          { destruct (Z_lt_le_dec 0 put1) as [HP|HP].
            - assert (HOc : 0 < out_cap) by (clear - HP PU; lia). destruct (APO HOc) as (A1 & A2).
              apply (A_infwX3.obj_disj outp put1 F flagp (OAMp HP)); [clear - A1 PU; lia | clear - A2 PU; lia | apply F47 | apply F47].
            - intros x Hx. clear - Hx HP. lia. }
          change (ir_put rU) with put1 in Lout3.
          exact (A_infwX3.x_out m3 m2 F flagp outp out_cap put1 (ic_outbuf cl) WRO OIMG
                   ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia) PU Lout3 AG3 DO). }
        split; [exact Rcons|]. split; [exact (proj2 Rolen)|]. split; [exact Rbytes|].
        (* the record at the return: hrepA at M4 (A_infwHX1.hrepA_of6A over the header run's hrepA6), carried to m2
           byte by byte: the socket keeps client bytes (FR3), the epilogue's stores are apart (RECB) *)
        split.
        { intros HPN. rewrite HDx.
          pose proof (ZiHdKept.hrel_short hd (snd x') HREL (InflHdFrA.hshort_of_hrepA6 M4 hp hb (snd x') HRP)) as KEPT.
          apply (A_infwHWr.hrepA_ptW M4 m2 HA (is_head ist) (snd x')
                   (A_infwHX1.hrepA_of6A m M4 HA (is_head ist) hp hd (snd x') hb (HREP HPN) HAT WMA4 HBOF HRP HREL)).
          intros a _ Hf.
          destruct (RECB a (A_infwHWr.hfpA_keptW HA (is_head ist) hd (snd x') a KEPT Hf))
            as (Ha & IBa & IMa & NSa & NEa & NKa).
          transitivity (m3 (Mem.wa a)).
          - apply AG3. rewrite Mem.wa_unsigned by exact Ha. exact NEa.
          - refine (proj1 (FR3 a Ha _ _ _ _)).
            + right; right; left. exact IBa.
            + intros HXk. apply A_uwhookA.hook_XA_imgU in HXk. clear - HXk IMa. lia.
            + intros HS. apply NSa. try (change (InflCtx6a.ca_S vB) with S in HS). clear - HS. lia.
            + intros HS. apply NKa. exact HS. }
        split; [exact CARG|]. split; [rewrite <- EH1; exact EhT|].
        (* bufs_keptA: hrel, through hrepA6's buffer bound (as A_infwHX) *)
        rewrite HDx. exact (ZiHdKept.hrel_short hd (snd x') HREL (InflHdFrA.hshort_of_hrepA6 M4 hp hb (snd x') HRP)).
  Qed.

  (**               (    (4), proof only): the part of inflate_HW_A from cut point 6 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hwj_cutD4 :
      forall (L : ABase.alayout),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (LB LBL : list ablk3),
      forall (FK : list ablock),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo pv flush inp outp out_cap hp : Z),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      forall (hd : gz_header),
      forall (junk : list byte),
      forall (PRE : @A_irwStmt.zi_hook_preA rc AI RESV L RNG d s LB LBL FK m ra sp (wz RATP_A) fc lo INFW_STACK_A),
      forall (SPL : @bv_unsigned 64 sp < 2 ^ 47),
      forall (TR1 : @In (list Z) [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L)),
      forall (TR2 : @In (list Z) [ABase.AMALLOC_PC] (ABase.al_U L)),
      forall (UAR : uar_on psegs m),
      forall (SHBo : shbase_ok psegs m),
      let L0 : list ablock := @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK in
      forall (SMF : FrameOccA.sm_free L L0 0),
      forall (AFK : AFake_iface.afake_rng L RNG),
      forall (FKA : @ABase.ablk rc (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
      forall (SREP : ZiRepA.srep_infA m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z ist),
      forall (PV8 : pv mod 8 = 0),
      forall (PVB : in_blocksA (LB ++ LBL) pv 112),
      forall (ZAP : A_irwStmt.zi_apartA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist lo sp),
      forall (ZFP : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist),
      forall (CARi : InflateCarDef.CAR ist),
      forall (CUR : zi_cursorsA m pv inp (@zlength Z inb) outp out_cap),
      forall (INB : bytes_at psegs m inp (Stdio.to_bytes inb)),
      forall (INBB : @Forall Z (λ b : Z, 0 <= b < 256) inb),
      forall (INL : @zlength Z inb + 4 < 2 ^ 31),
      forall (PAD : bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0])),
      forall (IMGI : AddrA.img_hi <= inp - 4),
      forall (AMI : amem_rng (inp - 4) (@zlength Z inb + 4)),
      forall (INBK : in_blocksA (LB ++ LBL) (inp - 4) (@zlength Z inb + 4)),
      forall (INAP : inp + @zlength Z inb <= lo ∨ @bv_unsigned 64 sp <= inp - 4),
      forall (INSL : A_irwStmt.slice_okIA RNG m (inp - 4) (@zlength Z inb + 4)),
      forall (INDJ : ∀ a : Z, inp - 4 <= a < inp + @zlength Z inb → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a),
      forall (OUTC : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk]),
      forall (OCAP : 0 <= out_cap < 2 ^ 31),
      forall (OUT0 : 0 < outp),
      forall (OIMG : AddrA.img_hi <= outp),
      forall (OAP : outp + out_cap <= lo ∨ @bv_unsigned 64 sp <= outp),
      forall (ORNG : rng RNG outp out_cap),
      forall (OAM : amem_rng outp out_cap),
      forall (OPOS : 0 < out_cap → amem_rng outp out_cap ∧ in_blocksA (LB ++ LBL) outp out_cap ∧ A_irwStmt.slice_okIA RNG m outp out_cap),
      forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb ∧ (hp ≠ 0 → ¬ hfpA HA (is_head ist) hd a) ∧ ¬ A_hookStmt.hook_XA a),
      forall (ODJ0 : out_cap = 0 → ¬ pv < outp < pv + 112 ∧ ¬ inp - 4 < outp < inp + @zlength Z inb ∧ ¬ ∃ (b : N) (blk : ablk3), @In N b (LibRepA.inf_blksA ist) ∧ LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL b = @Some ablk3 blk ∧ ab3_addr blk < outp < ab3_addr blk + ab3_size blk),
      forall (FLR : Z_NO_FLUSH <= flush <= Z_TREES),
      forall (HAT : HA (is_head ist) = @Some Z hp),
      forall (HREP : hp ≠ 0 → hrepA m HA (is_head ist) hd),
      forall (HFIT : is_head ist ≠ 0 → hfitA hd),
      let RGE : list (Z * Z) := ZtRepA.head_rangesA HA (is_head ist, hd) in
      forall (HRNG : is_head ist ≠ 0 → ∀ r : Z * Z, @In (Z * Z) r RGE → in_blocksA (LB ++ LBL) r.1 r.2 ∧ amem_rng r.1 r.2 ∧ AddrA.img_hi <= r.1 ∧ (r.1 + r.2 <= lo ∨ @bv_unsigned 64 sp <= r.1) ∧ A_irwStmt.slice_okIA RNG m r.1 r.2),
      forall (HAPT : is_head ist ≠ 0 → ZtRepA.ranges_apartA RGE),
      forall (HDJ : is_head ist ≠ 0 → ∀ a : Z, hfpA HA (is_head ist) hd a → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb),
      forall (TLF : shz0 psegs m INF_LENFIX_A 2048),
      forall (TDF : shz0 psegs m INF_DISTFIX_A 128),
      forall (TOR : shz psegs m INF_ORDER_A 38),
      forall (TCK : Ck6aStmt.ck_tabs_shz0 m),
      forall (TLB : shz psegs m AddrA.d_inflate_table__lbase 62),
      forall (TLE : shz psegs m AddrA.d_inflate_table__lext 62),
      forall (TDB : shz0 psegs m AddrA.d_inflate_table__dbase 64),
      forall (TDE : shz0 psegs m AddrA.d_inflate_table__dext 64),
      forall (HP0 : nzW hp),
      forall (sz : Z),
      forall (EASKi : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (sT : inflate_state),
      forall (SQP : ZiSeqR.SEQr ist sT),
      forall (S W : Z),
      forall (SAt : ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z sT S W hp),
      forall (SQ : InflateIeq.SEQ ist sT),
      forall (ZS : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m pv S z),
      forall (GA : ZRepA.gzh_addrA HA (is_head sT) hp),
      forall (EhT : is_head sT = is_head ist),
      forall (HAT0 : head_atA HA ist hp),
      forall (HI0 : nzW (is_head ist)),
      forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
      forall (N4' : @zlength Z (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
      forall (NSY : is_mode ist ≠ SYNC),
      forall (EASK : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2),
      forall (ZEQ : InflateIeqApi.zret_dteq (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2),
      forall (SQR : InflateIeq.SEQ (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1),
      forall (EDT : zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2) = zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2)),
      forall (EASKT : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (EHP : HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush = (let '(s', z, a) := HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush in (iset_head s' 0, z, a))),
      forall (EASKJ : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (RGT : ZiRepA.isk_rangesA sT),
      forall (CART : InflateCarDef.CAR sT),
      forall (CART0 : InflateCarDef.CAR (iset_head sT 0)),
      forall (HEAP : AHEAPa L RNG (psa_m s) L0 m),
      forall (MI : mem_inv psegs m),
      forall (RT : RtCellsA.rt_cellsA m),
      forall (STK : stk psegs m lo (@bv_unsigned 64 sp)),
      forall (ATL : @ATOP rc + 4096 <= lo),
      forall (HML : HIGHMEM_LO <= lo),
      forall (LOSP : lo + (768 + 16384) <= @bv_unsigned 64 sp),
      forall (SPT : @bv_unsigned 64 sp <= ABase.al_top L),
      forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
      forall (STZ : stk_shz0 psegs m (@bv_unsigned 64 sp) 17152),
      forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (RLO : rng RNG lo (ABase.al_top L - lo)),
      forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
      forall (PVA : pv + 112 <= @ATOP rc),
      forall (AHI : @ATOP rc <= 140737479966720),
      forall (PV0 : 0 < pv),
      forall (UPV : @bv_unsigned 64 (wz pv) < 2 ^ 63),
      forall (UFL : @bv_unsigned 64 (wz flush) <= 6),
      forall (ILO : AddrA.img_hi <= lo),
      forall (m' : mem),
      forall (F : Z),
      forall (R : bvmap 5 word),
      forall (HRF : RegsFull.rfull R),
      forall (R1 : PropExec.getr R 1 = SymEx2Expr.zw InflA_En1a.en_SMRET),
      forall (R2 : PropExec.getr R 2 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R8 : PropExec.getr R 8 = SymEx2Expr.zw (@bv_unsigned 64 sp)),
      forall (R9 : PropExec.getr R 9 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R10 : PropExec.getr R 10 = SymEx2Expr.zw F),
      forall (R18 : PropExec.getr R 18 = wz pv),
      forall (R21 : PropExec.getr R 22 = wz flush),
      forall (R25 : PropExec.getr R 21 = SymEx2Expr.zw SHB),
      forall (R3 : PropExec.getr R 3 = gp),
      forall (R4 : PropExec.getr R 4 = wz RATP_A),
      forall (Csv : ∀ r o : Z, @In (Z * Z) (r, o) InflCtx6a.ia_saved → MemRel.cell Segs6a.s6a_segs m' (@bv_unsigned 64 sp - InflCtx6a.IA_SAVE + o) 8 (@bv_unsigned 64 (PropExec.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r)))),
      forall (AG : MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m'),
      forall (GR : ∀ x : word, m x ≠ @None byte → m' x ≠ @None byte),
      forall (MI' : mem_inv psegs m'),
      forall (RT' : RtCellsA.rt_cellsA m'),
      forall (STK' : stk psegs m' lo (@bv_unsigned 64 sp)),
      forall (STZ' : stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK),
      forall (F0 : 0 < F),
      forall (F64 : F mod 64 = 0),
      forall (FBK : @ABase.ablk rc F (F + 64)),
      forall (FLO : ABase.al_fake L <= F),
      forall (FHI : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (HEAP' : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m'),
      forall (SHZ : shz0 psegs m' F 64),
      forall (SHW : ShadowWrA.shw psegs m' F 64),
      let flagp : Z := AFake_iface.fflag L 0 F in
      forall (RWF : ∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz flagp)]),
      forall (KP : FrameA.fk_keep L0 m m'),
      forall (FOK : @A_infwEntry.infw_fkokA rc L F),
      forall (EN : ∀ (m' : mem) (F : Z), MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m' → FrameA.fk_keep L0 m m' → (∀ x : word, m x ≠ @None byte → m' x ≠ @None byte) → mem_inv psegs m' → RtCellsA.rt_cellsA m' → stk psegs m' lo (@bv_unsigned 64 sp) → stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK → @A_infwEntry.infw_fkokA rc L F → AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m' → shz0 psegs m' F 64 → ShadowWrA.shw psegs m' F 64 → (∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]) → ∃ hb : InflHdSA.hbufsA, A_infwHWE.hb_ofA HA (is_head ist) hd hb ∧ InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd ∧ ZiHdKept.hfit hd ∧ InflHdSA.hrepA6 m' hp hb hd ∧ InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG ∧ InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m' ∧ InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) ∧ HEAD <= is_mode sT <= MEM ∧ InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG (AFake_iface.fflag L 0 F) ∧ (∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 (AFake_iface.fflag L 0 F) ∧ Ck6aStmt.ck_tabs_shz0 M2) ∧ @arr_len Z (is_window sT) <= 2 ^ 15 ∧ (0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))) ∧ (∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n) ∧ (outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp) ∧ InflateInvC.UIc (iset_head sT 0) ∧ InflateInvW.WCL (iset_head sT 0) ∧ ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      forall (hb : InflHdSA.hbufsA),
      forall (HBOF : A_infwHWE.hb_ofA HA (is_head ist) hd hb),
      forall (HCX : InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd),
      forall (HFT : ZiHdKept.hfit hd),
      forall (HR6 : InflHdSA.hrepA6 m' hp hb hd),
      forall (C : InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)),
      forall (FP : InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG),
      forall (HM : InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m'),
      forall (HX : InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (Hmode : HEAD <= is_mode sT <= MEM),
      forall (FKP : InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG flagp),
      forall (KEEP : ∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 flagp ∧ Ck6aStmt.ck_tabs_shz0 M2),
      forall (W15 : @arr_len Z (is_window sT) <= 2 ^ 15),
      forall (WSW : 0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))),
      forall (WSO : ∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n),
      forall (HPC : outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp),
      forall (UIs : InflateInvC.UIc (iset_head sT 0)),
      forall (WCLs : InflateInvW.WCL (iset_head sT 0)),
      forall (WSH : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      let v : InflCtx6a.icvA := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp in
      let vB : InflCtx6a.icvA := A_infwK.icv_lbA v (FKBo0 F :: L0) in
      forall (CM : InflA_CallH.callmA vB (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} [0; 0; 0; 0]),
      forall (rhF8 : ABase.al_fake L mod 8 = 0),
      forall (rhBKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (rhBKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (rhIV : ZiRepA.isk_invA sT S W pv),
      forall (rhH0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (rhSZ : stk_shz0 Segs6a.s6a_segs m' (InflCtx6a.ca_CSP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) InflCtx6a.IA_CSTK),
      forall (rhHPm : @A_infwHPA.HPI rc AI vB RNG m'),
      forall (rhPUT : 0 <= ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))),
      forall (rhHFB : @Forall (Z * Z) (λ iv : Z * Z, A_infwHPA.inblkI (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) iv.1 (iv.2 - iv.1)) (A_infwHPA.hfp_ivlsA hp hb hd)),
      forall (rhHPK : InflA_CallAh.hpkAH vB (@A_infwHPA.HPI rc AI) hb RNG m' hd (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))))),
      forall (sJ0 : inflate_state),
      forall (cJ0 : icall),
      forall (rJ0 : iregs),
      let r1 : iregs := InflCallC.rpad rJ0 in
      let wJ : iw := {| w_s := sJ0; w_c := InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0); w_r := r1 |} in
      forall (ELU : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sJ0; w_c := cJ0; w_r := rJ0 |})),
      forall (ELJ : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, wJ)),
      forall (Esz : sz = mul32 (shl32 1 (is_wbits sJ0)) 1),
      forall (EDEN : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = (iset_mode (Infl6B.sR sJ0 rJ0) MEM, zret_of_icall (Infl6B.cR cJ0 rJ0) Z_MEM_ERROR)),
      forall (EGRT : ∀ (b : Prog.blk) (g0 : Z → Z), (HarnessFacts.inflate_p ivar_16 (@Some (Prog.blk * (Z → Z)) (b, g0)) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = HarnessFacts.leave_tail (InflCtx6a.ca_flush vB) (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR sJ0 rJ0) b g0) (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ic_next_out (Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0)))) (Infl6B.cR cJ0 rJ0) rJ0),
      forall (LRJ : InflateInv.LRNGq (InflCtx6a.ca_NI vB) (InflCtx6a.ca_NO vB) (InflCtx6a.ca_WN vB) (InflCtx6a.ca_TOT0 vB) wJ),
      forall (SIJ : InflateInv.sinv sJ0),
      forall (x' : InflateHead.hw),
      forall (EQH : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) hp, hd) = (InflateArms.SLeave, x')),
      forall (Lh : Z),
      forall (EWL : InflatePHead.whd x'.1 0 = InflateHmBridge.wl wJ Lh),
      forall (HLen : Lh = is_length sJ0 ∨ InflateHmBridge.live_mode (is_mode sJ0) = false ∧ 0 <= Lh < 2 ^ 32),
      forall (HLXJ : InflCtx6a.LXA vB (InflatePHead.whd x'.1 0)),
      forall (HLSJ : InflCtx6a.same_blocksA (w_s (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) (w_s (InflatePHead.whd x'.1 0))),
      let sl : inflate_state := InflA_CallG.slA (InflatePHead.whd x'.1 0) in
      forall (EWBJ : is_window_blk sl = @None Prog.blk),
      forall (HWB : W = 0),
      forall (HWN : @arr_len Z (is_window sT) = 0),
      forall (EWS : is_wsize sl = 0),
      forall (EWH : is_whave sl = 0),
      forall (EWX : is_wnext sl = 0),
      forall (EWL0 : @arr_len Z (is_window sl) = 0),
      forall (W815 : 8 <= is_wbits sl <= 15),
      forall (WDWJ : InflateIeq.WDW sl),
      forall (CP1 : 0 <= ir_out r1 - ir_left r1 < 2 ^ 31),
      let put1 : Z := ir_put r1 in
      forall (CP2 : ir_out r1 - ir_left r1 <= put1),
      forall (CP3 : 0 <= put1 <= out_cap),
      forall (n0 rt : Z),
      forall (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word),
      forall (M4 : mem),
      forall (MSU : mstepsF Segs6a.s6a_segs RNG (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} R (SymEx2Expr.zw InflA_En1a.en_SMRET) m' Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR (SymEx2Expr.zw InflA_Lv5a.lv5_RU) (SymEx2Expr.zw (InflCtx6a.ca_CSP vB)) (PropExec.getr (InflCtx6a.ca_R0 vB) 3) (PropExec.getr (InflCtx6a.ca_R0 vB) 4) y5 y6 y7 (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) (SymEx2Expr.zw (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (InflCtx6a.ca_P0 vB + put1)) (SymEx2Expr.zw (ir_out r1 - ir_left r1)) y13 y14 y15 y16 y17 (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) y28 y29 y30 y31) (SymEx2Expr.zw AddrA.f_updatewindow) M4 Segs6a.s6a_rom)),
      let cl : icall := InflA_CallG.clA vB (InflatePHead.whd x'.1 0) in
      let rU : iregs := irset_ret (irset_next r1 n0) rt in
      forall (HM4 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} M4),
      forall (BK4 : ∀ x : word, ¬ InflA_CallAh.bodyXAH vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M4 x = m' x),
      forall (GR4 : ∀ x : word, m' x ≠ @None byte → M4 x ≠ @None byte),
      forall (FKF4 : InflA_CallB.fkfA vB M4 flagp),
      forall (CKT4 : Ck6aStmt.ck_tabs_shz0 M4),
      forall (BK04 : ∀ x : word, ¬ InflA_CallAh.bodyXAH0 vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → InflCtx6a.scr_keepA vB (@bv_unsigned 64 x) → M4 x = m' x),
      forall (HHD : is_head (w_s x'.1) = InflCtx6a.ca_hd vB),
      forall (HRP : InflHdSA.hrepA6 M4 (InflCtx6a.ca_hd vB) hb x'.2),
      forall (HREL : ZiHdKept.hrel hd x'.2),
      forall (EW1h : InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) (is_head sT)),
      forall (ELUs : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := iset_head sJ0 (is_head sT); w_c := cJ0; w_r := rJ0 |})),
      forall (EWRJ : is_window_blk (Infl6B.sR sJ0 rJ0) = @None Prog.blk),
      forall (LNWJ : HarnessFacts.leave_need (InflCtx6a.ca_flush vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0 = true),
      forall (Ui : InflateInvC.UIc (iset_head ist 0)),
      forall (WCi : InflateInvW.WCL ist),
      forall (wp : iw),
      forall (GRG : InflateHmBridge.RG wp),
      forall (Esz' : sz = mul32 (shl32 1 (is_wbits sl)) 1),
      forall (wh : iw),
      forall (hd1 : gz_header),
      forall (ELi : InflateArms.inf_loop ivar_16 flush (A_infwWm.HB.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
      forall (SRL : A_infwWm.HB.srel wh wp),
      forall (NNi : HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true),
      forall (WNi : is_window_blk (w_s (RESTORE wp)) = @None Prog.blk),
      forall (EALL : ∀ g : zghost, @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd g = @Prog.MRet (inflate_state * ZRet * gz_header * zghost) (A_infwWm.HB.lv_fin flush wh (A_infwWm.HB.lv_so flush wh (A_infwWm.HW.hk_ans G0 g)), hd1, A_infwWm.HW.hk_after req_fa (shl32 1 (is_wbits sl)) 1 g)),
      forall (EP : @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd (A_infwWm.g0A d) = @sbind zghost (option inflate_state) (inflate_state * ZRet * gz_header) (@Inflate.updatewindow zghost (hooksD req_fa G0) sl (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)) (λ so : option inflate_state, @sret zghost (inflate_state * ZRet * gz_header) (A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 so)) (A_infwWm.g0A d)),
      forall (EW1 : InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (HcI0 : Inflate.inflateStateCheck ist = false),
      forall (HDx : hd1 = x'.2),
      forall (HLT : ∀ a : option (Prog.blk * (Z → Z)), let s := (A_infwHWt.HB.lv_fin flush wh (A_infwHWt.HB.lv_so flush wh a)).1 in InflateIeq.live_length s = true ∨ InflateIeq.hlen_live (is_mode s) = true → is_length s = is_length (w_s x'.1)),
      forall (LXh : is_length (w_s x'.1) = Lh),
      forall (LRG : 0 <= Lh < 2 ^ 32),
      forall (RSV : AMalloc_iface.aresv_ok L RESV),
      forall (HCI : A_hookStmt.hook_ciA (@AMalloc_iface.aci rc AI)),
      forall (AEF : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SCH : 0 <= @d_sched32 aptrA zt zobj d < 2 ^ 32),
      forall (AN0 : 0 <= @d_alloc_n aptrA zt zobj d),
      forall (AN1 : @d_alloc_n aptrA zt zobj d + 1 < 2 ^ 31),
      forall (CFG : @Forall Z (λ b : Z, 0 <= b < 256) (@d_cfg aptrA zt zobj d)),
      forall (BKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (BKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (IV : ZiRepA.isk_invA sT S W pv),
      forall (S16 : S mod 16 = 0),
      forall (SIMG : AddrA.img_hi <= S),
      forall (S47 : S + 7176 <= 2 ^ 47),
      forall (SAM : amem_rng S 7176),
      forall (PIMG : AddrA.img_hi <= pv),
      forall (PAM : amem_rng pv 112),
      forall (WIFF : W = 0 ↔ is_window_blk sT = @None Prog.blk),
      forall (WFACT : W ≠ 0 → 0 <= is_wbits sT <= 23 ∧ @arr_len Z (is_window sT) = 2 ^ is_wbits sT ∧ W mod 16 = 0 ∧ AddrA.img_hi <= W ∧ W + @arr_len Z (is_window sT) <= 2 ^ 47 ∧ amem_rng W (@arr_len Z (is_window sT))),
      forall (FLB : @ABase.ablk rc flagp (flagp + 1)),
      forall (FLT : flagp + 1 <= @ATOP rc),
      forall (FLR1 : ABase.al_fake L + 4096 <= flagp < ABase.al_fake L + 36864),
      forall (FFL : ABase.al_fake L + 36864 <= F),
      forall (FFH : F + AFake_iface.fk_fsize 0 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (ALF : ABase.AIMG_HI <= ABase.al_fake L),
      forall (AFT : ABase.al_fake L + 11571200 <= @ATOP rc),
      forall (ALo : 140735332483072 <= @ATOP rc),
      forall (EKS : AFake_iface.FAKESZ = 11571200),
      forall (FG : @A_infwX1.fgeoA rc L),
      forall (XL : A_infwX1.xlayA L (@bv_unsigned 64 sp) F flagp),
      forall (FAT : F + 64 <= @ATOP rc),
      forall (CWB : 0 <= InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) < 2 ^ 63 ∧ (InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∨ 0 < InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) <= 2 ^ 23 ∧ 0 < InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) mod 16 = 0)),
      forall (PU : 0 <= put1 <= out_cap),
      forall (WN0 : 0 <= @arr_len Z (is_window sT)),
      forall (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (BS : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) S ZiRepA.IS_SIZE_A),
      forall (BP : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) pv 112),
      forall (BO : 0 < out_cap → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) outp out_cap),
      forall (BW : 0 < @arr_len Z (is_window sT) → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) W (@arr_len Z (is_window sT))),
      forall (LOSP' : lo + 17152 <= @bv_unsigned 64 sp),
      forall (SPH : @bv_unsigned 64 sp <= 2 ^ 47),
      forall (APART : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 → ¬ S <= a < S + 7176 ∧ ¬ pv <= a < pv + 112 ∧ ¬ outp <= a < outp + out_cap ∧ ¬ W <= a < W + @arr_len Z (is_window sT)),
      forall (SUBR : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → MemRel.in_franges RGE x),
      forall (RECAP : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → ¬ ABase.al_fake L + 88 <= x < ABase.al_fake L + 36864),
      let MP : mem := A_infwHJRp.patchA hp hb x'.2 m' M4 in
      forall (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L L0 put1 m' MP),
      forall (HDS0 : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → MP (wa a) = m' (wa a)),
      forall (FLS0 : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → MP (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (HDS : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → M4 (wa a) = m' (wa a)),
      forall (FLS : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → M4 (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (IMGR : ∀ a : Z, a < AddrA.img_hi → ¬ MemRel.in_franges RGE a),
      forall (GR4P : ∀ x : word, m' x ≠ @None byte → MP x ≠ @None byte),
      forall (GRPM : ∀ x : word, MP x ≠ @None byte → M4 x ≠ @None byte),
      forall (FRMP : ∀ x : word, ¬ InflA_CallF.bodyXA vB 0 put1 (@bv_unsigned 64 x) → ¬ W <= @bv_unsigned 64 x < W + @arr_len Z (is_window sT) → MP x = m' x),
      forall (TBh : ∀ b : ablk3, @In ablk3 b (LB ++ LBL) → @In ablock (to_ablock b) L0),
      forall (HEAP4P : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) MP),
      forall (HEAP4 : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) M4),
      forall (GRM : ∀ x : word, m x ≠ @None byte → M4 x ≠ @None byte),
      forall (STK4 : stk psegs M4 lo (@bv_unsigned 64 sp)),
      forall (KA : MemRel.agree_out (A_infwX1.xbigA L (@bv_unsigned 64 sp) (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) S pv outp put1 W (@arr_len Z (is_window sT))) m MP),
      forall (FAB1 : @bv_unsigned 64 sp - 640 - 31 <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= @bv_unsigned 64 sp - 640),
      forall (FAB2 : InflCtx6a.fa_ofA (@bv_unsigned 64 sp) mod 32 = 0),
      forall (WMA4 : wmono psegs m M4),
      forall (WIMG : 0 < @arr_len Z (is_window sT) → AddrA.img_hi <= W),
      forall (d' : DS),
      forall (st' : PStateA),
      forall (RNG' : footprint),
      forall (m3 : mem),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FPL : ITreeAU2.fp_le RNG RNG'),
      forall (ED : d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d ([] ++ @d_blocks aptrA zt zobj d)) (m32 (@d_alloc_n aptrA zt zobj d + 1))),
      forall (HEAP3 : AHEAPa L RNG' (psa_m st') (FKBo0 F :: L0) m3),
      forall (SO3 : psa_so st' = psa_so s),
      forall (AEF3 : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m3 d'),
      forall (MI3 : mem_inv psegs m3),
      forall (RT3 : RtCellsA.rt_cellsA m3),
      forall (STK3 : stk psegs m3 lo (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (FR3 : ∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (FKBo0 F :: L0) (InflCtx6a.ca_CSP vB) a → ¬ A_hookStmt.hook_XA a → ¬ InflCtx6a.ca_S vB + 68 <= a < InflCtx6a.ca_S vB + 96 → ¬ shadow_of (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.ca_CSP vB) → A_infwUwc.eqonUA M4 m3 a),
      forall (HM3 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} m3),
      forall (FP' : InflCtx6a.IAFP vB RNG'),
      forall (FKP' : InflA_CallB.fkpA vB RNG' flagp),
      forall (HBL : @A_infwX4.hblA rc L0 F flagp),
      forall (APS : S + 7176 <= F ∨ F + 64 <= S),
      forall (FLagb : AddrA.img_hi <= flagp < 2 ^ 63),
      forall (FKF3 : InflA_CallB.fkfA vB m3 flagp),
      forall (RECB : ∀ a : Z, hfpA HA (is_head ist) hd a → 0 <= a < 2 ^ 64 ∧ ABase.in_block (FKBo0 F :: L0) a ∧ AddrA.img_hi <= a ∧ ¬ S <= a < S + 7176 ∧ ¬ MemRel.in_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] a ∧ ¬ shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) <= a < shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      let RL : bvmap 5 word := mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6' in
      forall (RLf0 : 0 <= ir_left r1),
      forall (RLo : ir_left r1 <= ir_out r1),
      forall (RoN : ir_out r1 <= InflCtx6a.ca_NO vB),
      forall (Hlft : 0 <= ir_left rU < 2 ^ 31),
      let M5 : mem := CatExec.wbytes m3 (SymEx2Expr.zw (InflCtx6a.ca_S vB + 8)) (Z_to_le_bytes 4 MEM) in
      let m2 : mem := InflA_Lv7a.lv_memEF M5 (InflCtx6a.ca_NF vB) (shadow_of (InflCtx6a.ca_NF vB)) flagp in
      forall (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
      forall (zrX : ZRet),
      forall (MSD : mstepsF Segs6a.s6a_segs RNG' (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} RL (SymEx2Expr.zw InflA_Lv5a.lv5_RU) m3 Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR ra sp gp (wz RATP_A) z5 z6 z7 s0 s1 (wz (zr_rc zrX)) z11 z12 z13 z14 z15 z16 z17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) (SymEx2Expr.zw (Z.land (@bv_unsigned 64 (PropExec.getr (InflCtx6a.ca_R0 vB) (Z_to_bv 5 1))) (-2))) m2 Segs6a.s6a_rom)),
      forall (HM5 : InflCtx6a.LMEMA vB {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |} M5),
      forall (HI : ir_in rJ0 = InflCtx6.cv_NI (InflFr6a.iaU vB) - 4),
      forall (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32),
      forall (istX : inflate_state),
      forall (EX : A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 (@None inflate_state) = (istX, zrX, hd1)),
      forall (EXs : istX = iset_mode (A_infwWDm.HB.lv_pre wh).1 MEM),
      forall (EXz : zrX = zret_of_icall (A_infwWDm.HB.lv_pre wh).2 Z_MEM_ERROR),
      forall (SQX : InflateIeq.SEQ istX (iset_mode (iset_head (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) (is_head sT)) MEM)),
      forall (EZX : zrX = zret_of_icall (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Z_MEM_ERROR),
      forall (HcI : Inflate.inflateStateCheck ist = false),
      forall (CARX : InflateCarDef.CAR (iset_mode (A_infwHWm.HB.lv_pre wh).1 MEM)),
      forall (Rti : 0 <= zs_total_in (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rto : 0 <= zs_total_out (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rad : 0 <= zs_adler (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rdt : - 2 ^ 31 <= zs_data_type (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 31),
      forall (Rcons : -4 <= zr_consumed (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR) <= @zlength Z inb),
      forall (Rolen : 0 <= @zlength Z (zr_output (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) <= out_cap),
      forall (Rbytes : @Forall Z (λ b : Z, 0 <= b < 256) (zr_output (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR))),
      forall (IBX : ZiInflHmU.ibw (iset_mode (A_infwHWm.HB.lv_pre wh).1 MEM) = ZiInflHmU.ibw ist),
      forall (h1 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 1 = ra),
      forall (h2 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 2 = sp),
      forall (h3 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 3 = gp),
      forall (h4 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 4 = wz RATP_A),
      forall (h5 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 5 = t0),
      forall (h6 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 6 = t1),
      forall (h7 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 7 = t2),
      forall (h8 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 8 = s0),
      forall (h9 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 9 = s1),
      forall (h10 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 10 = wz pv),
      forall (h11 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 11 = wz flush),
      forall (h12 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 12 = a2),
      forall (h13 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 13 = a3),
      forall (h14 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 14 = a4),
      forall (h15 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 15 = a5),
      forall (h16 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 16 = a6),
      forall (h17 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 17 = a7),
      forall (h18 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 18 = s2),
      forall (h19 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 19 = s3),
      forall (h20 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 20 = s4),
      forall (h21 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 21 = s5),
      forall (h22 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 22 = s6),
      forall (h23 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 23 = s7),
      forall (h24 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 24 = s8),
      forall (h25 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 25 = s9),
      forall (h26 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 26 = s10),
      forall (h27 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 27 = s11),
      forall (h28 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 28 = t3),
      forall (h29 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 29 = t4),
      forall (h30 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 30 = t5),
      forall (h31 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 31 = t6),
      forall (l3 : BridgeKit.OP.getr (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') 3 = getr (InflCtx6a.ca_R0 vB) 3),
      forall (l4 : BridgeKit.OP.getr (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') 4 = getr (InflCtx6a.ca_R0 vB) 4),
      forall (EZR : zr_rc zrX = Z_MEM_ERROR),
      forall (RR : 0 <= @bv_unsigned 64 ra < 2 ^ 64),
      forall (ERP : ret_pc ra = ra),
      forall (RF : 8 * (shadow_of F - 2147450880) <= F < 8 * (shadow_of F - 2147450880) + 8),
      forall (FB : 0 <= F ∧ F + 8 <= 2 ^ 64 ∧ 0 <= shadow_of F ∧ shadow_of F + 8 <= 2 ^ 64 ∧ 0 <= flagp ∧ flagp + 1 <= 2 ^ 64),
      forall (AG5 : MemRel.agree_out [(S + 8, 4)] m3 M5),
      forall (G5 : ∀ x : word, m3 x ≠ @None byte → M5 x ≠ @None byte),
      forall (AG3 : MemRel.agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M5 m2),
      forall (GR3 : ∀ x : word, M5 x ≠ @None byte → m2 x ≠ @None byte),
      forall (FL0 : m2 (wz flagp) = @Some byte (Z_to_bv 8 0)),
      forall (AG2 : MemRel.agree_out ([(S + 8, 4)] ++ [(F, 8); (shadow_of F, 8); (flagp, 1)]) m3 m2),
      forall (WM2 : wmono psegs m3 m2),
      forall (WXS : ∀ a : Z, MemRel.in_franges [(S + 8, 4)] a → S <= a < S + 7176),
      forall (Lrod5 : IbCtx6a.roda_clear M5),
      forall (Lsc5 : ISLayout.isl_scalars Segs6a.s6a_segs InflCtx6a.IA_LENFIX InflCtx6a.IA_DISTFIX M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) {| ISLayout.q_strm := InflCtx6a.ca_ZP (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp); ISLayout.q_window := InflCtx6a.ca_WB (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) |} (iset_head (iset_mode sl MEM) (InflCtx6a.ca_hd (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)))),
      forall (Llens5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + 168) 2 2 320 (@arr_get Z (is_lens (iset_mode sl MEM)))),
      forall (Lwork5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + 808) 2 2 288 (@arr_get Z (is_work (iset_mode sl MEM)))),
      forall (Lcodes5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + 1384) 4 4 1444 (@arr_get Z (is_codes (iset_mode sl MEM)))),
      forall (Lwin5 : InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ≠ 0 → MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_WB (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 1 1 (InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) (@arr_get Z (is_window (iset_mode sl MEM)))),
      forall (Lin5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_I0 vB) 1 1 (InflCtx6a.ca_NI vB) (@arr_get Z (ic_input (w_c {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lout5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_P0 (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 1 1 (ir_put rU) (@arr_get Z (ic_outbuf cl))),
      forall (Z0 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 0) 8 (InflCtx6a.ca_I0 (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + ic_next_in cl)),
      forall (Z8 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 8) 4 (ic_avail_in cl)),
      forall (Z16 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 16) 8 (ic_total_in cl)),
      forall (Z24 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 24) 8 (InflCtx6a.ca_P0 (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + ic_next_out cl)),
      forall (Z32 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 32) 4 (ic_avail_out cl)),
      forall (Z40 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 40) 8 (ic_total_out cl)),
      forall (Z48 : ∃ ma : Z, MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 48) 8 ma ∧ MsgA.msgA_ok (ic_msg cl) ma),
      forall (Z56 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 56) 8 (InflCtx6a.ca_S (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z64 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 64) 8 (InflCtx6a.ca_fa (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z72 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 72) 8 (InflCtx6a.ca_ff (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z80 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 80) 8 (InflCtx6a.ca_opq (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z96 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 96) 8 (ic_adler cl)),
      forall (Z88 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 88) 4 (ic_data_type cl)),
      forall (Lfr5 : InflCtx6a.iframeA vB M5),
      forall (Lputc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 424) 8 (InflCtx6a.ca_P0 vB + ir_put (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lnextc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 496) 8 (InflCtx6a.ca_I0 vB + ir_next (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Loutc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 432) 8 (ir_out (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lretc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 288) 8 (ir_ret (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lsh5 : InflCtx6a.iashA vB M5),
      forall (Lrt5 : RtCellsA.rt_cellsA M5),
      forall (Linv5 : mem_inv Segs6a.s6a_segs M5),
      forall (Lawin5 : (0 < InflCtx6a.ca_WN vB → Callee6a.asan_win M5 (InflCtx6a.ca_WB vB) (InflCtx6a.ca_WN vB)) ∧ (0 < InflCtx6a.ca_NI vB → Callee6a.asan_win M5 (InflCtx6a.ca_I0 vB) (InflCtx6a.ca_NI vB)) ∧ (0 < InflCtx6a.ca_NO vB → Callee6a.asan_win M5 (InflCtx6a.ca_P0 vB) (InflCtx6a.ca_NO vB))),
      forall (LmapF5 : MemRel.mapped M5 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) (@bv_unsigned 64 sp - InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (LmapN5 : MemRel.mapped M5 F 64),
      forall (LmapZ5 : MemRel.mapped M5 (InflCtx6a.ca_ZP (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 112),
      forall (LmapS5 : MemRel.mapped M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 7176),
      forall (LmapP5 : MemRel.mapped M5 (InflCtx6a.ca_P0 (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) (InflCtx6a.ca_NO (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp))),
      forall (LmapW5 : InflCtx6a.ca_WN vB ≠ 0 → MemRel.mapped M5 (InflCtx6a.ca_WB vB) (InflCtx6a.ca_WN vB)),
      forall (Lmapcs5 : MemRel.mapped M5 (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) InflCtx6a.IA_CSTK),
      forall (Ss5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 7176),
      forall (Sz5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 112),
      forall (Si5 : 0 < InflCtx6a.ca_NI vB → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_I0 vB) (InflCtx6a.ca_NI vB)),
      forall (Sp5 : 0 < InflCtx6a.ca_NO vB → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_P0 vB) (InflCtx6a.ca_NO vB)),
      forall (Sw5 : 0 < InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_WB (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) (InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp))),
      forall (Slf5 : shz0 Segs6a.s6a_segs M5 InflCtx6a.IA_LENFIX 2048),
      forall (Sdf5 : shz0 Segs6a.s6a_segs M5 InflCtx6a.IA_DISTFIX 128),
      forall (Sor5 : shz Segs6a.s6a_segs M5 InflCtx6a.IA_ORDER 38),
      forall (Shb5 : u8ro Segs6a.s6a_segs M5 (shadow_of (InflCtx6a.ca_NF vB)) InflCtx6a.ia_hbuf_sh),
      forall (Sstk5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Lsh4 : InflCtx6a.iashA vB M4),
      forall (Sstk4 : shz0 Segs6a.s6a_segs M4 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (qa : Z),
      forall (Eqa : InflCtx6a.fa_ofA (@bv_unsigned 64 sp) = 32 * qa),
      forall (RA : 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384 < 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) + 8),
      forall (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384) = 2048),
      forall (ZC5 : shz0 psegs m2 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (OAMp : 0 < put1 → amem_rng outp put1),
      forall (WAM : 0 < @arr_len Z (is_window sT) → amem_rng W (@arr_len Z (is_window sT))),
      forall (AGP : MemRel.agree_out RGE M4 MP),
      forall (AGP' : MemRel.agree_out RGE MP M4),
      forall (RGAM : ∀ r : Z * Z, @In (Z * Z) r RGE → amem_rng r.1 r.2),
      forall (RGSH : ∀ P n : Z, amem_rng P n → 0 < n → MemRel.disj_franges RGE (shadow_of P) (Z.of_nat (nshz P n))),
      forall (AMCS : amem_rng (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Sstk4P : shz0 psegs MP (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Z4P : stk_shz0 psegs MP (@bv_unsigned 64 sp) 17152),
      forall (AMST : amem_rng (@bv_unsigned 64 sp - 17152) 17152),
      forall (Z4 : stk_shz0 psegs M4 (@bv_unsigned 64 sp) 17152),
      forall (FN3 : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m3 x ≠ @None byte),
      forall (FL3 : ∀ x : word, @bv_unsigned 64 x = flagp → m3 x ≠ @None byte),
      forall (STK5 : stk psegs M5 lo (@bv_unsigned 64 sp)),
      forall (MI2 : mem_inv psegs m2),
      forall (RT2 : RtCellsA.rt_cellsA m2),
      forall (STK2 : stk psegs m2 lo (@bv_unsigned 64 sp)),
      forall (KEEPX : FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, out_cap); (W, @arr_len Z (is_window sT)); (F, 64); (shadow_of F, 8)] L0 m' MP),
      forall (HCIr : ∀ iv : Z * Z, @In (Z * Z) iv (@AMalloc_iface.aci rc AI) → 0 <= iv.1 ∧ iv.2 <= ABase.AIMG_HI),
      forall (OBJ : ∀ a : Z, S <= a < S + 7176 ∨ pv <= a < pv + 112 ∨ outp <= a < outp + out_cap ∨ W <= a < W + @arr_len Z (is_window sT) ∨ A_hookStmt.hook_XA a → infXA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv ist outp out_cap hp x'.2 a),
      forall (AF0 : 0 <= ABase.al_fake L ∧ ABase.al_fake L + 36864 <= 2 ^ 64),
      forall (ESL : sl = iset_length (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Lh),
      forall (ECL : cl = InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0))),
      forall (EZc : zrX = zret_of_icall (InflCallC.cunpad cl) Z_MEM_ERROR),
      forall (wf : iw),
      forall (rcf : Z),
      forall (EF : InflA_CallG.finA vB InflateArms.SLeave wJ = (wf, rcf)),
      forall (Ni : 0 <= ic_next_in cl),
      forall (Ai : 0 <= ic_avail_in cl),
      forall (NAi : ic_next_in cl + ic_avail_in cl = @zlength Z inb + 4),
      forall (No : 0 <= ic_next_out cl),
      forall (Ao : 0 <= ic_avail_out cl),
      forall (NAo : ic_next_out cl + ic_avail_out cl = out_cap),
      forall (NPut : ic_next_out cl = ir_put (w_r wf)),
      forall (ERW : w_r wf = w_r wJ),
      forall (EOB : ic_outbuf cl = ic_outbuf (w_c wJ)),
      forall (EIN : ic_input cl = ic_input (w_c wJ)),
      forall (EMS : ic_msg cl = ic_msg (w_c wJ)),
      forall (EWC : w_c wf = cl),
      forall (MV : zs_msg (zr_strm zrX) = MSG_NULL ∨ 10 <= zs_msg (zr_strm zrX) <= 27),
      forall (Cd : InflateCarDef.CAR (iset_mode (Infl6B.sR sJ0 rJ0) MEM)),
      forall (CIJ : InflateInv.CINV (InflCtx6a.ca_NI vB) (InflCtx6a.ca_NO vB) (InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0))),
      forall (CART2 : InflateCarDef.CAR (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM)),
      forall (SBJ : is_self_blk sl = is_self_blk sT),
      forall (WBJ : is_window_blk sl = is_window_blk sT),
      forall (LNJ : @arr_len Z (is_window sl) = @arr_len Z (is_window sT)),
      forall (SQ2 : InflateIeq.SEQ istX (iset_head (iset_mode sl MEM) (is_head sT))),
      forall (APB : ∀ P n : Z, (∃ b : ablock, @In ablock b L0 ∧ ABase.ab_addr b <= P ∧ P + n <= ABase.ab_addr b + ABase.ab_size b) → (P + n <= F ∨ F + 64 <= P) ∧ (P + n <= flagp ∨ flagp + 1 <= P)),
      forall (TB : ∀ b : ablk3, @In ablk3 b (LB ++ LBL) → @In ablock (to_ablock b) L0),
      forall (APP : (pv + 112 <= F ∨ F + 64 <= pv) ∧ (pv + 112 <= flagp ∨ flagp + 1 <= pv)),
      forall (APS2 : (S + 7176 <= F ∨ F + 64 <= S) ∧ (S + 7176 <= flagp ∨ flagp + 1 <= S)),
      forall (APO : 0 < out_cap → (outp + out_cap <= F ∨ F + 64 <= outp) ∧ (outp + out_cap <= flagp ∨ flagp + 1 <= outp)),
      forall (F47 : 0 <= F ∧ F + 64 <= 2 ^ 47),
      forall (DZ : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] pv 112),
      forall (DS : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] S 7176),
      forall (PV0' : 0 < pv),
      forall (PV64 : pv + 2 ^ 8 <= 2 ^ 64),
      forall (WM5 : wmono psegs M5 m2),
      forall (WRZ : wr_at psegs m2 pv 112),
      forall (Rti' : 0 <= ic_total_in cl < 2 ^ 64),
      forall (Rto' : 0 <= ic_total_out cl < 2 ^ 64),
      forall (Rad' : 0 <= ic_adler cl < 2 ^ 64),
      forall (Rdt' : - 2 ^ 31 <= ic_data_type cl < 2 ^ 31),
      forall (MV' : ic_msg cl = MSG_NULL ∨ 10 <= ic_msg cl <= 27),
      forall (ZS2 : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m2 pv S {| CkZAgree.ZI.zs_total_in := ic_total_in cl; CkZAgree.ZI.zs_total_out := ic_total_out cl; CkZAgree.ZI.zs_adler := ic_adler cl; CkZAgree.ZI.zs_data_type := ic_data_type cl; CkZAgree.ZI.zs_msg := ic_msg cl |}),
      forall (CUR2 : zi_cursorsA m2 pv (inp - 4 + ic_next_in cl) (ic_avail_in cl) (outp + ic_next_out cl) (ic_avail_out cl)),
      forall (APs : ZiRepA.isk_apartA pv S W sT),
      forall (SHPz : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] (shadow_of pv) (Z.of_nat (nshz pv 112))),
      forall (S8 : S mod 8 = 0),
      forall (SHSz : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] (shadow_of S) (Z.of_nat (nshz S 7176))),
      ZiRepA.srep_infA m2 (LibRepA.bmapA ([] ++ @d_blocks aptrA zt zobj d) ([] ++ LBL)) HA pv (zr_strm zrX) istX ∧ zi_cursorsA m2 pv (inp + zr_consumed zrX) (@zlength Z inb - zr_consumed zrX) (outp + @zlength Z (zr_output zrX)) (out_cap - @zlength Z (zr_output zrX)) ∧ (∃ junk' : list byte, rw_cells psegs m2 outp [CB (@length Z (zr_output zrX)) (Stdio.to_bytes (zr_output zrX)); CB (Z.to_nat (out_cap - @zlength Z (zr_output zrX))) junk']) ∧ -4 <= zr_consumed zrX <= @zlength Z inb ∧ @zlength Z (zr_output zrX) <= out_cap ∧ @Forall Z (λ b : Z, 0 <= b < 256) (zr_output zrX) ∧ (hp ≠ 0 → hrepA m2 HA (is_head ist) hd1) ∧ InflateCarDef.CAR istX ∧ is_head istX = is_head ist ∧ ZtSyncA.bufs_keptA hd hd1.
  Proof.
    intros L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo L0 SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT RGE HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW flagp RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH v vB CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 r1 wJ ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ sl EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 put1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU cl rU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi wp GRG Esz' wh hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP MP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB1 FAB2 WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 HM3 FP' FKP' HBL APS FLagb FKF3 RECB RL RLf0 RLo RoN Hlft M5 m2 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 zrX MSD HM5 HI HO istX EX EXs EXz SQX EZX HcI CARX Rti Rto Rad Rdt Rcons Rolen Rbytes IBX h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 l3 l4 EZR RR ERP RF FB AG5 G5 AG3 GR3 FL0 AG2 WM2 WXS Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lsh5 Lrt5 Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5 Ss5 Sz5 Si5 Sp5 Sw5 Slf5 Sdf5 Sor5 Shb5 Sstk5 Lsh4 Sstk4 qa Eqa RA E2048 ZC5 OAMp WAM AGP AGP' RGAM RGSH AMCS Sstk4P Z4P AMST Z4 FN3 FL3 STK5 MI2 RT2 STK2 KEEPX HCIr OBJ AF0 ESL ECL EZc wf rcf EF Ni Ai NAi No Ao NAo NPut ERW EOB EIN EMS EWC MV Cd CIJ CART2 SBJ WBJ LNJ SQ2 APB TB APP APS2 APO F47 DZ DS PV0' PV64 WM5 WRZ Rti' Rto' Rad' Rdt' MV' ZS2 CUR2 APs SHPz S8 SHSz.
        split.
        { cbn [app]. unfold ZiRepA.srep_infA, ZiRepA.srep_infA_hz, ZiRepA.srep_infA_x_hz.
          (* zlib 1.4: SEQr = SEQ and the same requested pair (as A_infwWJ; the head and the length stores keep it) *)
          assert (RQ2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.rqp (iset_head (iset_mode sl MEM) (is_head sT))
                        = OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.rqp istX).
          { pose proof (A_infwWDm.w_deny_rqpA (InflFr6a.iaU vB) sT (mkZCall inb out_cap z) flush
                          (iset_head sJ0 (is_head sT)) cJ0 rJ0 ELUs HI HO) as K.
            rewrite A_infwHWm.sR_headH, A_infwHWm.sL_headH, ZiKeepRq.rqp_set_mode, ZiKeepRq.rqp_set_head in K.
            rewrite ZiKeepRq.rqp_set_head, ZiKeepRq.rqp_set_mode, ESL, ZiKeepRq.rqp_set_length, K,
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.seqr_rqp _ _ SQP), EXs.
            symmetry. exact (A_infwWDm.w_deny_rqpmA ist (mkZCall inb out_cap z) flush wh wp ELi SRL). }
          exists (iset_head (iset_mode sl MEM) (is_head sT)). split; [exact (conj SQ2 RQ2)|]. exists S, W, hp.
          unfold ZiRepA.srep_infA_at_hz. rewrite EZc.
          destruct (A_infwX3.x_state M5 m2 F flagp pv S W (arr_len (is_window sT))
                      (iset_head (iset_mode sl MEM) hp) AG3 DS
                      (fun HW => ltac:(exfalso; clear - HW HWN; lia)) ltac:(clear - SIMG; lia) ltac:(clear - S47; lia)
                      ltac:(clear - HWB; lia) ltac:(clear - HWB HWN; lia) Lsc5 Llens5 Lwork5 Lcodes5
                      ltac:(intros HW; exfalso; clear - HW HWN; lia)) as (SC2 & CL2 & CW2 & CC2 & WC2).
          change (is_self_blk (iset_head (iset_mode sl MEM) (is_head sT))) with (is_self_blk (iset_mode sl MEM)).
          change (is_window_blk (iset_head (iset_mode sl MEM) (is_head sT))) with (is_window_blk (iset_mode sl MEM)).
          change (is_window (iset_head (iset_mode sl MEM) (is_head sT))) with (is_window (iset_mode sl MEM)).
          split; [exact ZS2|].
          split; [exact GA|].
          split; [exact SC2|].
          split; [exact CL2|]. split; [exact CW2|]. split; [exact CC2|].
          split; [intros HW; exfalso; clear - HW HWB; lia|].
          split; [rewrite ESL;
                  apply (A_infwHWm.isk_rangesA_lenH
                           (iset_head (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM) (is_head sT))
                           Lh); [exact (A_infwX6.isk_rangesA_of_car _ CART2) | exact LRG]|].
          split; [unfold ZiRepA.isk_blocksA; cbn [iset_head iset_mode is_self_blk is_reqwrap is_reqbits is_window_blk is_window]; rewrite SBJ, WBJ, LNJ; exact (conj BKS BKW)|].
          split.
          { unfold ZiRepA.isk_wrA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
            split; [exact (wr_at_transport psegs M5 m2 S 7176
                             (A_infwWX.wr_at_of_mapped M5 S 7176 LmapS5 ltac:(clear - SIMG; lia) ltac:(clear - S47; lia))
                             WM5)|].
            split; [intros HW; exfalso; clear - HW HWB; lia | exact WRZ]. }
          split; [unfold ZiRepA.isk_apartA; cbn [iset_head iset_mode is_window]; rewrite LNJ; exact APs|].
          split; [rewrite ESL in WBJ, LNJ; rewrite isk_invA_headW, ESL, isk_invA_modeW, isk_invA_lenW, <- (isk_invA_modeW _ MEM);
                  exact (A_infwX6.isk_invA_of_car _ sT S W pv CART2 IV WBJ LNJ)|].
          unfold ZiRepA.isk_shA, ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE.
          split; [exact (ShadowE1.shz0_agree psegs _ M5 m2 _ _ AG3 SHPz Sz5)|].
          split; [exact (ShadowE1.shz0_agree psegs _ M5 m2 _ _ AG3 SHSz Ss5)|].
          intros HW; exfalso; clear - HW HWB; lia. }
        (* 7. the cursors *)
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          replace (inp + (ic_next_in cl - 4)) with (inp - 4 + ic_next_in cl) by ring.
          replace (zlength inb - (ic_next_in cl - 4)) with (ic_avail_in cl) by (clear - NAi; lia).
          rewrite IbPostKitA.zlength_slice0A by exact No.
          replace (out_cap - ic_next_out cl) with (ic_avail_out cl) by (clear - NAo; lia).
          exact CUR2. }
        (* 8. the output *)
        split.
        { rewrite EZc. cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg].
          assert (NP1 : ic_next_out cl = put1) by (rewrite NPut, ERW; reflexivity).
          rewrite NP1.
          assert (WRO : wr_at psegs m2 outp out_cap)
            by exact (wr_at_transport psegs M5 m2 outp out_cap
                        (A_infwWX.wr_at_of_mapped M5 outp out_cap LmapP5 OIMG ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia))
                        WM5).
          assert (DO : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] outp put1).
          { destruct (Z_lt_le_dec 0 put1) as [HP|HP].
            - assert (HOc : 0 < out_cap) by (clear - HP PU; lia). destruct (APO HOc) as (A1 & A2).
              apply (A_infwX3.obj_disj outp put1 F flagp (OAMp HP)); [clear - A1 PU; lia | clear - A2 PU; lia | apply F47 | apply F47].
            - intros x Hx. clear - Hx HP. lia. }
          change (ir_put rU) with put1 in Lout5.
          exact (A_infwX3.x_out M5 m2 F flagp outp out_cap put1 (ic_outbuf cl) WRO OIMG
                   ltac:(clear - OAM; unfold amem_rng, SHB, HIGHMEM_LO in OAM; lia) PU Lout5 AG3 DO). }
        split; [rewrite EXz; exact Rcons|]. split; [rewrite EXz; exact (proj2 Rolen)|]. split; [rewrite EXz; exact Rbytes|].
        (* the record at the return (as case G; the MEM store at S + 8 is in the state's block) *)
        split.
        { intros HPN. rewrite HDx.
          pose proof (ZiHdKept.hrel_short hd (snd x') HREL (InflHdFrA.hshort_of_hrepA6 M4 hp hb (snd x') HRP)) as KEPT.
          apply (A_infwHWr.hrepA_ptW M4 m2 HA (is_head ist) (snd x')
                   (A_infwHX1.hrepA_of6A m M4 HA (is_head ist) hp hd (snd x') hb (HREP HPN) HAT WMA4 HBOF HRP HREL)).
          intros a _ Hf.
          destruct (RECB a (A_infwHWr.hfpA_keptW HA (is_head ist) hd (snd x') a KEPT Hf))
            as (Ha & IBa & IMa & NSa & NEa & NKa).
          transitivity (m3 (Mem.wa a)).
          - apply AG2. rewrite Mem.wa_unsigned by exact Ha. rewrite A_infwHJRp.in_franges_app.
            intros [X|X]; [cbn [MemRel.in_franges] in X; apply NSa; clear - X; lia | exact (NEa X)].
          - refine (proj1 (FR3 a Ha _ _ _ _)).
            + right; right; left. exact IBa.
            + intros HXk. apply A_uwhookA.hook_XA_imgU in HXk. clear - HXk IMa. lia.
            + intros HS. apply NSa. try (change (InflCtx6a.ca_S vB) with S in HS). clear - HS. lia.
            + intros HS. apply NKa. exact HS. }
        split; [rewrite EXs; exact CARX|].
        split; [rewrite (SEQ_headW _ _ SQ2); exact EhT|].
        (* bufs_keptA (as case G) *)
        rewrite HDx. exact (ZiHdKept.hrel_short hd (snd x') HREL (InflHdFrA.hshort_of_hrepA6 M4 hp hb (snd x') HRP)).
  Qed.

  (**               (    (4), proof only): the part of inflate_HW_A from cut point 1 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hwj_cutG1 :
      forall (L : ABase.alayout),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (LB LBL : list ablk3),
      forall (FK : list ablock),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo pv flush inp outp out_cap hp : Z),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      forall (hd : gz_header),
      forall (junk : list byte),
      forall (PRE : @A_irwStmt.zi_hook_preA rc AI RESV L RNG d s LB LBL FK m ra sp (wz RATP_A) fc lo INFW_STACK_A),
      forall (SPL : @bv_unsigned 64 sp < 2 ^ 47),
      forall (TR1 : @In (list Z) [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L)),
      forall (TR2 : @In (list Z) [ABase.AMALLOC_PC] (ABase.al_U L)),
      forall (UAR : uar_on psegs m),
      forall (SHBo : shbase_ok psegs m),
      let L0 : list ablock := @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK in
      forall (SMF : FrameOccA.sm_free L L0 0),
      forall (AFK : AFake_iface.afake_rng L RNG),
      forall (FKA : @ABase.ablk rc (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
      forall (SREP : ZiRepA.srep_infA m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z ist),
      forall (PV8 : pv mod 8 = 0),
      forall (PVB : in_blocksA (LB ++ LBL) pv 112),
      forall (ZAP : A_irwStmt.zi_apartA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist lo sp),
      forall (ZFP : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist),
      forall (CARi : InflateCarDef.CAR ist),
      forall (CUR : zi_cursorsA m pv inp (@zlength Z inb) outp out_cap),
      forall (INB : bytes_at psegs m inp (Stdio.to_bytes inb)),
      forall (INBB : @Forall Z (λ b : Z, 0 <= b < 256) inb),
      forall (INL : @zlength Z inb + 4 < 2 ^ 31),
      forall (PAD : bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0])),
      forall (IMGI : AddrA.img_hi <= inp - 4),
      forall (AMI : amem_rng (inp - 4) (@zlength Z inb + 4)),
      forall (INBK : in_blocksA (LB ++ LBL) (inp - 4) (@zlength Z inb + 4)),
      forall (INAP : inp + @zlength Z inb <= lo ∨ @bv_unsigned 64 sp <= inp - 4),
      forall (INSL : A_irwStmt.slice_okIA RNG m (inp - 4) (@zlength Z inb + 4)),
      forall (INDJ : ∀ a : Z, inp - 4 <= a < inp + @zlength Z inb → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a),
      forall (OUTC : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk]),
      forall (OCAP : 0 <= out_cap < 2 ^ 31),
      forall (OUT0 : 0 < outp),
      forall (OIMG : AddrA.img_hi <= outp),
      forall (OAP : outp + out_cap <= lo ∨ @bv_unsigned 64 sp <= outp),
      forall (ORNG : rng RNG outp out_cap),
      forall (OAM : amem_rng outp out_cap),
      forall (OPOS : 0 < out_cap → amem_rng outp out_cap ∧ in_blocksA (LB ++ LBL) outp out_cap ∧ A_irwStmt.slice_okIA RNG m outp out_cap),
      forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb ∧ (hp ≠ 0 → ¬ hfpA HA (is_head ist) hd a) ∧ ¬ A_hookStmt.hook_XA a),
      forall (ODJ0 : out_cap = 0 → ¬ pv < outp < pv + 112 ∧ ¬ inp - 4 < outp < inp + @zlength Z inb ∧ ¬ ∃ (b : N) (blk : ablk3), @In N b (LibRepA.inf_blksA ist) ∧ LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL b = @Some ablk3 blk ∧ ab3_addr blk < outp < ab3_addr blk + ab3_size blk),
      forall (FLR : Z_NO_FLUSH <= flush <= Z_TREES),
      forall (HAT : HA (is_head ist) = @Some Z hp),
      forall (HREP : hp ≠ 0 → hrepA m HA (is_head ist) hd),
      forall (HFIT : is_head ist ≠ 0 → hfitA hd),
      let RGE : list (Z * Z) := ZtRepA.head_rangesA HA (is_head ist, hd) in
      forall (HRNG : is_head ist ≠ 0 → ∀ r : Z * Z, @In (Z * Z) r RGE → in_blocksA (LB ++ LBL) r.1 r.2 ∧ amem_rng r.1 r.2 ∧ AddrA.img_hi <= r.1 ∧ (r.1 + r.2 <= lo ∨ @bv_unsigned 64 sp <= r.1) ∧ A_irwStmt.slice_okIA RNG m r.1 r.2),
      forall (HAPT : is_head ist ≠ 0 → ZtRepA.ranges_apartA RGE),
      forall (HDJ : is_head ist ≠ 0 → ∀ a : Z, hfpA HA (is_head ist) hd a → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb),
      forall (TLF : shz0 psegs m INF_LENFIX_A 2048),
      forall (TDF : shz0 psegs m INF_DISTFIX_A 128),
      forall (TOR : shz psegs m INF_ORDER_A 38),
      forall (TCK : Ck6aStmt.ck_tabs_shz0 m),
      forall (TLB : shz psegs m AddrA.d_inflate_table__lbase 62),
      forall (TLE : shz psegs m AddrA.d_inflate_table__lext 62),
      forall (TDB : shz0 psegs m AddrA.d_inflate_table__dbase 64),
      forall (TDE : shz0 psegs m AddrA.d_inflate_table__dext 64),
      forall (HP0 : nzW hp),
      forall (sz : Z),
      forall (EASKi : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (sT : inflate_state),
      forall (SQP : ZiSeqR.SEQr ist sT),
      forall (S W : Z),
      forall (SAt : ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z sT S W hp),
      forall (SQ : InflateIeq.SEQ ist sT),
      forall (ZS : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m pv S z),
      forall (GA : ZRepA.gzh_addrA HA (is_head sT) hp),
      forall (EhT : is_head sT = is_head ist),
      forall (HAT0 : head_atA HA ist hp),
      forall (HI0 : nzW (is_head ist)),
      forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
      forall (N4' : @zlength Z (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
      forall (NSY : is_mode ist ≠ SYNC),
      forall (EASK : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2),
      forall (ZEQ : InflateIeqApi.zret_dteq (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2),
      forall (SQR : InflateIeq.SEQ (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1),
      forall (EDT : zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2) = zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2)),
      forall (EASKT : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (EHP : HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush = (let '(s', z, a) := HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush in (iset_head s' 0, z, a))),
      forall (EASKJ : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (RGT : ZiRepA.isk_rangesA sT),
      forall (CART : InflateCarDef.CAR sT),
      forall (CART0 : InflateCarDef.CAR (iset_head sT 0)),
      forall (HEAP : AHEAPa L RNG (psa_m s) L0 m),
      forall (MI : mem_inv psegs m),
      forall (RT : RtCellsA.rt_cellsA m),
      forall (STK : stk psegs m lo (@bv_unsigned 64 sp)),
      forall (ATL : @ATOP rc + 4096 <= lo),
      forall (HML : HIGHMEM_LO <= lo),
      forall (LOSP : lo + (768 + 16384) <= @bv_unsigned 64 sp),
      forall (SPT : @bv_unsigned 64 sp <= ABase.al_top L),
      forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
      forall (STZ : stk_shz0 psegs m (@bv_unsigned 64 sp) (768 + 16384)),
      forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (RLO : rng RNG lo (ABase.al_top L - lo)),
      forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
      forall (PVA : pv + 112 <= @ATOP rc),
      forall (AHI : @ATOP rc <= 140737479966720),
      forall (PV0 : 0 < pv),
      forall (UPV : @bv_unsigned 64 (wz pv) < 2 ^ 63),
      forall (UFL : @bv_unsigned 64 (wz flush) <= 6),
      forall (ILO : AddrA.img_hi <= lo),
      forall (m' : mem),
      forall (F : Z),
      forall (R : bvmap 5 word),
      forall (HRF : RegsFull.rfull R),
      forall (R1 : PropExec.getr R 1 = SymEx2Expr.zw InflA_En1a.en_SMRET),
      forall (R2 : PropExec.getr R 2 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R8 : PropExec.getr R 8 = SymEx2Expr.zw (@bv_unsigned 64 sp)),
      forall (R9 : PropExec.getr R 9 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R10 : PropExec.getr R 10 = SymEx2Expr.zw F),
      forall (R18 : PropExec.getr R 18 = wz pv),
      forall (R21 : PropExec.getr R 22 = wz flush),
      forall (R25 : PropExec.getr R 21 = SymEx2Expr.zw SHB),
      forall (R3 : PropExec.getr R 3 = gp),
      forall (R4 : PropExec.getr R 4 = wz RATP_A),
      forall (Csv : ∀ r o : Z, @In (Z * Z) (r, o) InflCtx6a.ia_saved → MemRel.cell Segs6a.s6a_segs m' (@bv_unsigned 64 sp - InflCtx6a.IA_SAVE + o) 8 (@bv_unsigned 64 (PropExec.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r)))),
      forall (AG : MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m'),
      forall (GR : ∀ x : word, m x ≠ @None byte → m' x ≠ @None byte),
      forall (MI' : mem_inv psegs m'),
      forall (RT' : RtCellsA.rt_cellsA m'),
      forall (STK' : stk psegs m' lo (@bv_unsigned 64 sp)),
      forall (STZ' : stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK),
      forall (F0 : 0 < F),
      forall (F64 : F mod 64 = 0),
      forall (FBK : @ABase.ablk rc F (F + 64)),
      forall (FLO : ABase.al_fake L <= F),
      forall (FHI : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (HEAP' : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m'),
      forall (SHZ : shz0 psegs m' F 64),
      forall (SHW : ShadowWrA.shw psegs m' F 64),
      let flagp : Z := AFake_iface.fflag L 0 F in
      forall (RWF : ∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz flagp)]),
      forall (KP : FrameA.fk_keep L0 m m'),
      forall (FOK : @A_infwEntry.infw_fkokA rc L F),
      forall (EN : ∀ (m' : mem) (F : Z), MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m' → FrameA.fk_keep L0 m m' → (∀ x : word, m x ≠ @None byte → m' x ≠ @None byte) → mem_inv psegs m' → RtCellsA.rt_cellsA m' → stk psegs m' lo (@bv_unsigned 64 sp) → stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK → @A_infwEntry.infw_fkokA rc L F → AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m' → shz0 psegs m' F 64 → ShadowWrA.shw psegs m' F 64 → (∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]) → ∃ hb : InflHdSA.hbufsA, A_infwHWE.hb_ofA HA (is_head ist) hd hb ∧ InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd ∧ ZiHdKept.hfit hd ∧ InflHdSA.hrepA6 m' hp hb hd ∧ InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG ∧ InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m' ∧ InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) ∧ HEAD <= is_mode sT <= MEM ∧ InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG (AFake_iface.fflag L 0 F) ∧ (∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 (AFake_iface.fflag L 0 F) ∧ Ck6aStmt.ck_tabs_shz0 M2) ∧ @arr_len Z (is_window sT) <= 2 ^ 15 ∧ (0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))) ∧ (∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n) ∧ (outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp) ∧ InflateInvC.UIc (iset_head sT 0) ∧ InflateInvW.WCL (iset_head sT 0) ∧ ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      forall (hb : InflHdSA.hbufsA),
      forall (HBOF : A_infwHWE.hb_ofA HA (is_head ist) hd hb),
      forall (HCX : InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd),
      forall (HFT : ZiHdKept.hfit hd),
      forall (HR6 : InflHdSA.hrepA6 m' hp hb hd),
      forall (C : InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)),
      forall (FP : InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG),
      forall (HM : InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m'),
      forall (HX : InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (Hmode : HEAD <= is_mode sT <= MEM),
      forall (FKP : InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG flagp),
      forall (KEEP : ∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 flagp ∧ Ck6aStmt.ck_tabs_shz0 M2),
      forall (W15 : @arr_len Z (is_window sT) <= 2 ^ 15),
      forall (WSW : 0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))),
      forall (WSO : ∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n),
      forall (HPC : outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp),
      forall (UIs : InflateInvC.UIc (iset_head sT 0)),
      forall (WCLs : InflateInvW.WCL (iset_head sT 0)),
      forall (WSH : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      let v : InflCtx6a.icvA := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp in
      let vB : InflCtx6a.icvA := A_infwK.icv_lbA v (FKBo0 F :: L0) in
      forall (CM : InflA_CallH.callmA vB (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} [0; 0; 0; 0]),
      forall (rhF8 : ABase.al_fake L mod 8 = 0),
      forall (rhBKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (rhBKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (rhIV : ZiRepA.isk_invA sT S W pv),
      forall (rhH0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (rhSZ : stk_shz0 Segs6a.s6a_segs m' (InflCtx6a.ca_CSP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) InflCtx6a.IA_CSTK),
      forall (rhHPm : @A_infwHPA.HPI rc AI vB RNG m'),
      forall (rhPUT : 0 <= ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))),
      forall (rhHFB : @Forall (Z * Z) (λ iv : Z * Z, A_infwHPA.inblkI (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) iv.1 (iv.2 - iv.1)) (A_infwHPA.hfp_ivlsA hp hb hd)),
      forall (rhHPK : InflA_CallAh.hpkAH vB (@A_infwHPA.HPI rc AI) hb RNG m' hd (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))))),
      forall (sJ0 : inflate_state),
      forall (cJ0 : icall),
      forall (rJ0 : iregs),
      let r1 : iregs := InflCallC.rpad rJ0 in
      let wJ : iw := {| w_s := sJ0; w_c := InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0); w_r := r1 |} in
      forall (ELU : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sJ0; w_c := cJ0; w_r := rJ0 |})),
      forall (ELJ : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, wJ)),
      forall (Esz : sz = mul32 (shl32 1 (is_wbits sJ0)) 1),
      forall (EDEN : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = (iset_mode (Infl6B.sR sJ0 rJ0) MEM, zret_of_icall (Infl6B.cR cJ0 rJ0) Z_MEM_ERROR)),
      forall (EGRT : ∀ (b : Prog.blk) (g0 : Z → Z), (HarnessFacts.inflate_p ivar_16 (@Some (Prog.blk * (Z → Z)) (b, g0)) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = HarnessFacts.leave_tail (InflCtx6a.ca_flush vB) (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR sJ0 rJ0) b g0) (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ic_next_out (Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0)))) (Infl6B.cR cJ0 rJ0) rJ0),
      forall (LRJ : InflateInv.LRNGq (InflCtx6a.ca_NI vB) (InflCtx6a.ca_NO vB) (InflCtx6a.ca_WN vB) (InflCtx6a.ca_TOT0 vB) wJ),
      forall (SIJ : InflateInv.sinv sJ0),
      forall (x' : InflateHead.hw),
      forall (EQH : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) hp, hd) = (InflateArms.SLeave, x')),
      forall (Lh : Z),
      forall (EWL : InflatePHead.whd x'.1 0 = InflateHmBridge.wl wJ Lh),
      forall (HLen : Lh = is_length sJ0 ∨ InflateHmBridge.live_mode (is_mode sJ0) = false ∧ 0 <= Lh < 2 ^ 32),
      forall (HLXJ : InflCtx6a.LXA vB (InflatePHead.whd x'.1 0)),
      forall (HLSJ : InflCtx6a.same_blocksA (w_s (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) (w_s (InflatePHead.whd x'.1 0))),
      let sl : inflate_state := InflA_CallG.slA (InflatePHead.whd x'.1 0) in
      forall (EWBJ : is_window_blk sl = @None Prog.blk),
      forall (HWB : W = 0),
      forall (HWN : @arr_len Z (is_window sT) = 0),
      forall (EWS : is_wsize sl = 0),
      forall (EWH : is_whave sl = 0),
      forall (EWX : is_wnext sl = 0),
      forall (EWL0 : @arr_len Z (is_window sl) = 0),
      forall (W815 : 8 <= is_wbits sl <= 15),
      forall (WDWJ : InflateIeq.WDW sl),
      forall (CP1 : 0 <= ir_out r1 - ir_left r1 < 2 ^ 31),
      let put1 : Z := ir_put r1 in
      forall (CP2 : ir_out r1 - ir_left r1 <= put1),
      forall (CP3 : 0 <= put1 <= out_cap),
      forall (n0 rt : Z),
      forall (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word),
      forall (M4 : mem),
      forall (MSU : mstepsF Segs6a.s6a_segs RNG (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} R (SymEx2Expr.zw InflA_En1a.en_SMRET) m' Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR (SymEx2Expr.zw InflA_Lv5a.lv5_RU) (SymEx2Expr.zw (InflCtx6a.ca_CSP vB)) (PropExec.getr (InflCtx6a.ca_R0 vB) 3) (PropExec.getr (InflCtx6a.ca_R0 vB) 4) y5 y6 y7 (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) (SymEx2Expr.zw (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (InflCtx6a.ca_P0 vB + put1)) (SymEx2Expr.zw (ir_out r1 - ir_left r1)) y13 y14 y15 y16 y17 (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) y28 y29 y30 y31) (SymEx2Expr.zw AddrA.f_updatewindow) M4 Segs6a.s6a_rom)),
      let cl : icall := InflA_CallG.clA vB (InflatePHead.whd x'.1 0) in
      let rU : iregs := irset_ret (irset_next r1 n0) rt in
      forall (HM4 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} M4),
      forall (BK4 : ∀ x : word, ¬ InflA_CallAh.bodyXAH vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M4 x = m' x),
      forall (GR4 : ∀ x : word, m' x ≠ @None byte → M4 x ≠ @None byte),
      forall (FKF4 : InflA_CallB.fkfA vB M4 flagp),
      forall (CKT4 : Ck6aStmt.ck_tabs_shz0 M4),
      forall (BK04 : ∀ x : word, ¬ InflA_CallAh.bodyXAH0 vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → InflCtx6a.scr_keepA vB (@bv_unsigned 64 x) → M4 x = m' x),
      forall (HHD : is_head (w_s x'.1) = InflCtx6a.ca_hd vB),
      forall (HRP : InflHdSA.hrepA6 M4 (InflCtx6a.ca_hd vB) hb x'.2),
      forall (HREL : ZiHdKept.hrel hd x'.2),
      forall (EW1h : InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) (is_head sT)),
      forall (ELUs : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := iset_head sJ0 (is_head sT); w_c := cJ0; w_r := rJ0 |})),
      forall (EWRJ : is_window_blk (Infl6B.sR sJ0 rJ0) = @None Prog.blk),
      forall (LNWJ : HarnessFacts.leave_need (InflCtx6a.ca_flush vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0 = true),
      forall (Ui : InflateInvC.UIc (iset_head ist 0)),
      forall (WCi : InflateInvW.WCL ist),
      forall (GRG : InflateHmBridge.RG (InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})).2),
      forall (Esz' : sz = mul32 (shl32 1 (is_wbits sl)) 1),
      forall (wh wp : iw),
      forall (hd1 : gz_header),
      forall (ELi : InflateArms.inf_loop ivar_16 flush (A_infwWm.HB.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
      forall (SRL : A_infwWm.HB.srel wh wp),
      forall (NNi : HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true),
      forall (WNi : is_window_blk (w_s (RESTORE wp)) = @None Prog.blk),
      forall (EALL : ∀ g : zghost, @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd g = @Prog.MRet (inflate_state * ZRet * gz_header * zghost) (A_infwWm.HB.lv_fin flush wh (A_infwWm.HB.lv_so flush wh (A_infwWm.HW.hk_ans G0 g)), hd1, A_infwWm.HW.hk_after req_fa (shl32 1 (is_wbits sl)) 1 g)),
      forall (EP : @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd (A_infwWm.g0A d) = @sbind zghost (option inflate_state) (inflate_state * ZRet * gz_header) (@Inflate.updatewindow zghost (hooksD req_fa G0) sl (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)) (λ so : option inflate_state, @sret zghost (inflate_state * ZRet * gz_header) (A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 so)) (A_infwWm.g0A d)),
      forall (EW1 : InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (HcI0 : Inflate.inflateStateCheck ist = false),
      forall (HDx : hd1 = x'.2),
      forall (HLT : ∀ a : option (Prog.blk * (Z → Z)), let s := (A_infwHWt.HB.lv_fin flush wh (A_infwHWt.HB.lv_so flush wh a)).1 in InflateIeq.live_length s = true ∨ InflateIeq.hlen_live (is_mode s) = true → is_length s = is_length (w_s x'.1)),
      forall (LXh : is_length (w_s x'.1) = Lh),
      forall (LRG : 0 <= Lh < 2 ^ 32),
      forall (RSV : AMalloc_iface.aresv_ok L RESV),
      forall (HCI : A_hookStmt.hook_ciA (@AMalloc_iface.aci rc AI)),
      forall (AEF : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SCH : 0 <= @d_sched32 aptrA zt zobj d < 2 ^ 32),
      forall (AN0 : 0 <= @d_alloc_n aptrA zt zobj d),
      forall (AN1 : @d_alloc_n aptrA zt zobj d + 1 < 2 ^ 31),
      forall (CFG : @Forall Z (λ b : Z, 0 <= b < 256) (@d_cfg aptrA zt zobj d)),
      forall (BKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (BKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (IV : ZiRepA.isk_invA sT S W pv),
      forall (S16 : S mod 16 = 0),
      forall (SIMG : AddrA.img_hi <= S),
      forall (S47 : S + 7176 <= 2 ^ 47),
      forall (SAM : amem_rng S 7176),
      forall (PIMG : AddrA.img_hi <= pv),
      forall (PAM : amem_rng pv 112),
      forall (WIFF : W = 0 ↔ is_window_blk sT = @None Prog.blk),
      forall (WFACT : W ≠ 0 → 0 <= is_wbits sT <= 23 ∧ @arr_len Z (is_window sT) = 2 ^ is_wbits sT ∧ W mod 16 = 0 ∧ AddrA.img_hi <= W ∧ W + @arr_len Z (is_window sT) <= 2 ^ 47 ∧ amem_rng W (@arr_len Z (is_window sT))),
      forall (FLB : @ABase.ablk rc flagp (flagp + 1)),
      forall (FLT : flagp + 1 <= @ATOP rc),
      forall (FLR1 : ABase.al_fake L + 4096 <= flagp < ABase.al_fake L + 36864),
      forall (FFL : ABase.al_fake L + 36864 <= F),
      forall (FFH : F + AFake_iface.fk_fsize 0 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (ALF : ABase.AIMG_HI <= ABase.al_fake L),
      forall (AFT : ABase.al_fake L + 11571200 <= @ATOP rc),
      forall (ALo : 140735332483072 <= @ATOP rc),
      forall (EKS : AFake_iface.FAKESZ = 11571200),
      forall (FG : @A_infwX1.fgeoA rc L),
      forall (XL : A_infwX1.xlayA L (@bv_unsigned 64 sp) F flagp),
      forall (FAT : F + 64 <= @ATOP rc),
      forall (CWB : 0 <= InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) < 2 ^ 63 ∧ (InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∨ 0 < InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) <= 2 ^ 23 ∧ 0 < InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) mod 16 = 0)),
      forall (PU : 0 <= put1 <= out_cap),
      forall (WN0 : 0 <= @arr_len Z (is_window sT)),
      forall (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (BS : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) S ZiRepA.IS_SIZE_A),
      forall (BP : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) pv 112),
      forall (BO : 0 < out_cap → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) outp out_cap),
      forall (BW : 0 < @arr_len Z (is_window sT) → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) W (@arr_len Z (is_window sT))),
      forall (LOSP' : lo + 17152 <= @bv_unsigned 64 sp),
      forall (SPH : @bv_unsigned 64 sp <= 2 ^ 47),
      forall (APART : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 → ¬ S <= a < S + 7176 ∧ ¬ pv <= a < pv + 112 ∧ ¬ outp <= a < outp + out_cap ∧ ¬ W <= a < W + @arr_len Z (is_window sT)),
      forall (SUBR : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → MemRel.in_franges RGE x),
      forall (RECAP : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → ¬ ABase.al_fake L + 88 <= x < ABase.al_fake L + 36864),
      let MP : mem := A_infwHJRp.patchA hp hb x'.2 m' M4 in
      forall (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L L0 put1 m' MP),
      forall (HDS0 : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → MP (wa a) = m' (wa a)),
      forall (FLS0 : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → MP (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (HDS : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → M4 (wa a) = m' (wa a)),
      forall (FLS : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → M4 (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (IMGR : ∀ a : Z, a < AddrA.img_hi → ¬ MemRel.in_franges RGE a),
      forall (GR4P : ∀ x : word, m' x ≠ @None byte → MP x ≠ @None byte),
      forall (GRPM : ∀ x : word, MP x ≠ @None byte → M4 x ≠ @None byte),
      forall (FRMP : ∀ x : word, ¬ InflA_CallF.bodyXA vB 0 put1 (@bv_unsigned 64 x) → ¬ W <= @bv_unsigned 64 x < W + @arr_len Z (is_window sT) → MP x = m' x),
      forall (TBh : ∀ b : ablk3, @In ablk3 b (LB ++ LBL) → @In ablock (to_ablock b) L0),
      forall (HEAP4P : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) MP),
      forall (HEAP4 : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) M4),
      forall (GRM : ∀ x : word, m x ≠ @None byte → M4 x ≠ @None byte),
      forall (STK4 : stk psegs M4 lo (@bv_unsigned 64 sp)),
      forall (KA : MemRel.agree_out (A_infwX1.xbigA L (@bv_unsigned 64 sp) (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) S pv outp put1 W (@arr_len Z (is_window sT))) m MP),
      forall (FAB : @bv_unsigned 64 sp - 640 - 31 <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= @bv_unsigned 64 sp - 640 ∧ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) mod 32 = 0),
      forall (WMA4 : wmono psegs m M4),
      forall (WIMG : 0 < @arr_len Z (is_window sT) → AddrA.img_hi <= W),
      forall (sU1 : inflate_state),
      forall (d' : DS),
      forall (st' : PStateA),
      forall (RNG' : footprint),
      forall (m3 : mem),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (nb : list (N * (aptrA * Z))),
      forall (NL : list ablock),
      forall (FPL : ITreeAU2.fp_le RNG RNG'),
      forall (ED : d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d (nb ++ @d_blocks aptrA zt zobj d)) (m32 (@d_alloc_n aptrA zt zobj d + 1))),
      forall (HEAP3 : AHEAPa L RNG' (psa_m st') (NL ++ FKBo0 F :: L0) m3),
      forall (SO3 : psa_so st' = psa_so s),
      forall (AEF3 : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m3 d'),
      forall (MI3 : mem_inv psegs m3),
      forall (RT3 : RtCellsA.rt_cellsA m3),
      forall (STK3 : stk psegs m3 lo (InflCtx6a.ca_CSP vB)),
      forall (FR3 : ∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (FKBo0 F :: L0) (InflCtx6a.ca_CSP vB) a → ¬ A_hookStmt.hook_XA a → ¬ InflCtx6a.ca_S vB + 68 <= a < InflCtx6a.ca_S vB + 96 → ¬ shadow_of (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.ca_CSP vB) → A_infwUwc.eqonUA M4 m3 a),
      forall (CASE : ∃ (b : N) (p : aptrA) (A0 : Z) (s'' : inflate_state), b = Z.to_N (@d_alloc_n aptrA zt zobj d) ∧ (∃ g' : Z → Z, s'' = HarnessFacts.uw_core (HarnessFacts.uw_fresh sl b g') (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)) ∧ nb = [(b, (p, req_fa (2 ^ is_wbits sl) 1))] ∧ NL = [{| ABase.ab_kind := ABase.ABHeap p; ABase.ab_addr := A0; ABase.ab_size := req_fa (2 ^ is_wbits sl) 1 |}] ∧ InflateIeq.SEQ sU1 s'' ∧ InflCtx6a.ictxA (A_infwUwc.icv_setwA vB (A0 + A_hookStmt.HOOK_HDR_A) (2 ^ is_wbits sl)) ∧ InflCtx6a.IAFP (A_infwUwc.icv_setwA vB (A0 + A_hookStmt.HOOK_HDR_A) (2 ^ is_wbits sl)) RNG' ∧ InflCtx6a.LMEMA (A_infwUwc.icv_setwA vB (A0 + A_hookStmt.HOOK_HDR_A) (2 ^ is_wbits sl)) {| w_s := s''; w_c := cl; w_r := rU |} m3),
      forall (FP' : InflCtx6a.IAFP vB RNG'),
      forall (FKP' : InflA_CallB.fkpA vB RNG' flagp),
      forall (HBL : @A_infwX4.hblA rc L0 F flagp),
      forall (APS : S + 7176 <= F ∨ F + 64 <= S),
      forall (FLagb : AddrA.img_hi <= flagp < 2 ^ 63),
      forall (FKF3 : InflA_CallB.fkfA vB m3 flagp),
      forall (RECB : ∀ a : Z, hfpA HA (is_head ist) hd a → 0 <= a < 2 ^ 64 ∧ ABase.in_block (FKBo0 F :: L0) a ∧ AddrA.img_hi <= a ∧ ¬ S <= a < S + 7176 ∧ ¬ MemRel.in_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] a ∧ ¬ shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) <= a < shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      evtF psegs RNG' (@infw_postA rc AI ra sp gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap hp inb ist hd m (A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 (@Some inflate_state sU1), d') st' RNG') (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 0) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') FR (ret_pc (wz InflA_Lv5a.lv5_RU)) fc (@None word) m3 (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo L0 SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT RGE HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW flagp RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH v vB CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 r1 wJ ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ sl EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 put1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU cl rU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi GRG Esz' wh wp hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP MP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB WMA4 WIMG sU1 d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' nb NL FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 CASE FP' FKP' HBL APS FLagb FKF3 RECB.
        destruct CASE as (b0 & p0 & A0 & s'' & Eb0 & (gU & Es2) & -> & -> & SQU & CG & FPG & HMG).
        cbn [app] in HEAP3.
        set (WSZ := 2 ^ is_wbits sl) in *.
        set (vG := A_infwUwc.icv_setwA vB (A0 + A_hookStmt.HOOK_HDR_A) WSZ) in *.
        change (ret_pc (wz InflA_Lv5a.lv5_RU)) with (ret_pc (Z_to_bv 64 InflA_Lv5a.lv5_RU)).
        rewrite (ret_pc_even InflA_Lv5a.lv5_RU) by (unfold InflA_Lv5a.lv5_RU; first [lia | reflexivity]).
        match goal with |- evtF _ _ _ (MS ?Rg _ _ _ _ _ _) => set (RL := Rg) end.
        (* the machine: updatewindow returned 0, the return block at the window's constants *)
        assert (HLXw : InflCtx6a.LXA vB wJ) by (rewrite EWL in HLXJ; exact HLXJ).
        pose proof (InflA_CallH.lv_bnd_ofA vB (A_infwK.ictxA_lb v _ C) wJ LRJ HLXw) as LB0.
        destruct LB0 as (Bput & Bnx & Bhv & Blo & Bn & Bout & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Bhv4 & Bret & _).
        destruct (@InflA_CallD.uw_ret_okA (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.mkFP FR fc) vG CG RNG' s'' cl (irset_next r1 n0) rt RL
                    m3 flagp FPG HMG eq_refl ltac:(change (InflCtx6a.ca_sp vG) with (bv_unsigned sp); exact SPL) FKF3 FKP'
                    Blo Bout (conj (proj1 Bhv) Bhv4) Bret
                    (* zlib 1.4 (      's uw_ret_okA): nine register facts *)
                    eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
          as (RD & MSD & D2 & D10 & Dsv & D3 & D4).
        set (m2 := InflA_Lv7a.lv_memEF m3 (InflCtx6a.ca_NF vG) (shadow_of (InflCtx6a.ca_NF vG)) flagp) in *.
        (* ---- the model: the granted result against the socket's twin ---- *)
        rewrite ELi in GRG. cbn [snd] in GRG.
        assert (HI : ir_in rJ0 = InflCtx6.cv_NI (InflFr6a.iaU vB) - 4).
        { pose proof LRJ as LRJ2. apply InflateInv.LRNGq_iff in LRJ2. destruct LRJ2 as (_ & _ & RI2 & _ & _).
          destruct RI2 as (_ & _ & _ & _ & _ & _ & Rin & _).
          change (InflCtx6.cv_NI (InflFr6a.iaU vB)) with (InflCtx6a.ca_NI vB).
          assert (E : ir_in r1 = ir_in rJ0 + 4) by reflexivity. clear - Rin E. lia. }
        assert (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32)
          by (change (ir_out rJ0) with (ir_out r1); change (ir_left rJ0) with (ir_left r1); clear - CP1; lia).
        assert (HcI : Inflate.inflateStateCheck ist = false).
        { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso.
          unfold HarnessFacts.inflate_p in EASKi. rewrite Hc in EASKi. cbn in EASKi. discriminate EASKi. }
        (* the twin's grant with its head (loopW_grantA at sT; the leave's facts read no head) *)
        assert (EGRTs : forall b g0, fst (HarnessFacts.inflate_p ivar_16 (Some (b, g0)) sT (mkZCall inb out_cap z) flush)
                  = HarnessFacts.leave_tail flush
                      (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) b g0)
                         (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ic_next_out (Infl6B.cR cJ0 rJ0))
                         (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0))))
                      (Infl6B.cR cJ0 rJ0) rJ0)
          by (intros bq gq; exact (InflA_CallWm.loopW_grantA vB sT (mkZCall inb out_cap z) (iset_head sJ0 (is_head sT)) cJ0
                                     rJ0 bq gq Hmode ELUs LNWJ EWRJ)).
        (* the granted result's live length is the header run's Lh *)
        assert (LT : InflateIeq.live_length (fst (fst (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0 (Some sU1)))) = true
                     \/ InflateIeq.hlen_live (is_mode (fst (fst (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0 (Some sU1)))))
                        = true ->
                     Lh = is_length (fst (fst (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0 (Some sU1))))).
        { (*       kfWA unfolded by the named equation first (the exact was 4.0 s u, and 3.2 s of the Qed) *)
          rewrite !kfWA_someW. intros LV. rewrite <- LXh. symmetry.
          exact (HLT (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) LV). }
        destruct (A_infwHWm.w_grant_modelAh (InflFr6a.iaU vB) ist sT (mkZCall inb out_cap z) flush
                    (iset_head sJ0 (is_head sT)) cJ0 rJ0 wh wp hd1 (d_alloc_n d) G0 gU sU1 Lh CARi ZC N4' SQ HcI GRG ELi SRL
                    NNi WNi HI HO EGRTs LT) as (SQG & EZG & EHG).
        destruct (A_infwHWm.w_grant_factsAh req_fa G0 ist (mkZCall inb out_cap z) flush hd wh wp hd1 _ (d_alloc_n d) sU1
                    CARi ZC N4' HcI GRG ELi SRL EALL) as (CARG & RFG).
        unfold InflateResFacts.res_facts in RFG. cbn [zc_input zc_avail_out] in RFG.
        destruct RFG as (Rti & Rto & Rad & Rdt & Rrc & Rcons & Rolen & Rbytes).
        destruct (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0 (Some sU1)) as [[istX zrX] hdX] eqn:EX.
        cbn [fst snd] in SQG, EZG, EHG, CARG, Rti, Rto, Rad, Rdt, Rrc, Rcons, Rolen, Rbytes.
        subst hdX.
        (* the pads drop out (as in case D); the header run's leave state is the plain one at length Lh *)
        assert (ESL : sl = iset_length (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Lh).
        { unfold sl. rewrite EWL, InflA_CallWbh.slA_wlW. f_equal.
          all: (unfold InflA_CallG.slA, wJ, r1; cbn [w_s w_c w_r]; rewrite Infl6C.cR_padq;
                change (Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (Infl6B.sR sJ0 rJ0); apply Infl6C.sL_padq). }
        assert (ECL : cl = InflatePadObliv.cpad [0; 0; 0; 0]
                             (InflCallC.cpad (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0))).
        { unfold cl. rewrite EWL, InflA_CallWbh.clA_wlW.
          unfold InflA_CallG.clA, wJ, r1. cbn [w_s w_c w_r]. rewrite Infl6C.cR_padq.
          change (Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (Infl6B.sR sJ0 rJ0).
          change (InflA_LvR6a.cLA vB (Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad (Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0))
            with (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad (Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0)).
          apply Infl6C.cL_padq. }
        assert (EOB : ic_outbuf cl = ic_outbuf (Infl6B.cR cJ0 rJ0)).
        { rewrite ECL. destruct (Infl6C.cL_fields (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0)
            as (_ & _ & _ & _ & _ & _ & K7). exact K7. }
        (* the srep twin: the socket's s'' with the record's head id; SQG's twin at length Lh *)
        assert (EU1h : iset_head s'' (is_head sT)
                       = iset_length (HarnessFacts.uw_core
                                        (HarnessFacts.uw_fresh
                                           (Infl6C.sL (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0)
                                           (Z.to_N (d_alloc_n d)) gU)
                                        (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ir_put rJ0) (ir_out rJ0 - ir_left rJ0)) Lh).
        { rewrite Es2, Eb0, ESL, EOB.
          rewrite A_infwHWm.sR_headH, A_infwHWm.sL_headH, A_infwHWm.uw_fresh_headH, A_infwHWm.uw_core_headH,
            A_infwHWm.uw_fresh_lenH, A_infwHWm.uw_core_lenH, A_infwHWm.head_lenH.
          reflexivity. }
        rewrite <- EU1h in SQG. rename SQG into SQ1.
        (* the twin's carrier: car_p on the twin's granted inflate_p, then the tail commuted (as w_grant_modelA) *)
        pose proof (InflateCarInflate.car_p ivar_16 eq_refl (Some (Z.to_N (d_alloc_n d), gU)) sT (mkZCall inb out_cap z)
                      flush CART ZC N4') as Cg.
        rewrite EGRTs in Cg.
        destruct (Infl6B.cR_fields cJ0 rJ0) as (Q01 & Q02 & Q03 & Q04 & _).
        rewrite (Infl6C.leave_tail_eq (InflFr6a.iaU vB) flush _ (Infl6B.cR cJ0 rJ0) rJ0 Q01 Q04 Q03 HI HO) in Cg.
        cbn [fst] in Cg.
        destruct (A_infwWGm.uw_sL_commW (Z.to_N (d_alloc_n d)) gU (ic_outbuf (Infl6B.cR cJ0 rJ0))
                    (ic_next_out (Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0)))
                    (InflFr6a.iaU vB) (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0) as (C1 & _).
        rewrite C1, Q03, Q04, (ZIface.wrap32_id (ir_out rJ0 - ir_left rJ0) HO) in Cg.
        (* CAR2: the twin's carrier at the plain length; the srep reads it through isk_rangesA_lenH at Lh *)
        rename Cg into CAR2.
        remember (HarnessFacts.uw_core
                    (HarnessFacts.uw_fresh (Infl6C.sL (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0)
                       (Z.to_N (d_alloc_n d)) gU)
                    (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ir_put rJ0) (ir_out rJ0 - ir_left rJ0)) as Xg eqn:EXg.
        destruct (A_infwWGm.uw_blksW (Infl6C.sL (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0)
                    (Z.to_N (d_alloc_n d)) gU (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ir_put rJ0) (ir_out rJ0 - ir_left rJ0))
          as (XB1 & XB2 & XB3 & XB4).
        rewrite <- EXg in XB1, XB2, XB3, XB4.
        pose proof (A_infwX6.isk_rangesA_of_car _ CAR2) as RG2.
        (* the zret: the leave's record at retv, against the machine's (cl, retvA) *)
        assert (EZc : zrX = zret_of_icall (InflCallC.cunpad cl) (InflA_LvR4a.retvA vG (irset_next r1 n0))).
        { rewrite EZG, A_infwHWm.sR_headH, A_infwHWm.cL_headH, ECL, Infl6C.zret_cunpadq. reflexivity. }
        (* the twin's blocks: its own id is the entry's, its window is the new block *)
        assert (IBJ0 : ZiInflHmU.ibw (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM)
                       = ZiInflHmU.ibw sT).
        { rewrite ZiInflDU.ibw_sL_mem, <- (A_infwHWm.ibw_headH sJ0 (is_head sT)).
          assert (ELt' : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                         = (InflateArms.SLeave, mkW (iset_head sJ0 (is_head sT)) cJ0 rJ0))
            by (rewrite InflateHmBridge.went_W1M; exact ELUs).
          pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))) as K.
          rewrite ELt', ZiInflHmU.ibw_went in K. cbn [snd w_s] in K. exact K. }
        unfold ZiInflHmU.ibw in IBJ0. injection IBJ0 as SBJ0 _ _.
        destruct (A_infwWGm.uw_blksW sl b0 gU (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)) as (UB1 & UB2 & UB3 & UB4).
        rewrite <- Es2 in UB1, UB2, UB3, UB4. rewrite ESL in UB1, UB3, UB4.
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        assert (ESELF : is_self_blk s'' = is_self_blk ist) by (rewrite UB1, <- ESB0; exact SBJ0).
        pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & IDS & _).
        assert (NSELF : is_self_blk ist <> b0).
        { intros E. pose proof BKS as (blk & Eb & _ & _). rewrite ESB0 in Eb.
          pose proof (bmapA_id_inW _ _ _ _ Eb) as Hin. destruct IDS as (IDF & _).
          rewrite Forall_forall in IDF. apply in_map_iff in Hin. destruct Hin as ((bx & xx) & Ebx & Hx).
          pose proof (IDF _ Hx) as Lt. cbn [fst] in Ebx, Lt. rewrite Ebx, E, Eb0 in Lt.
          rewrite Z2N.id in Lt by (clear - AN0; lia). clear - Lt. lia. }
        (* ---- the return memory m2: the epilogue's stores over m3 ---- *)
        pose proof (IbPostA.sh_rng F) as RF.
        assert (FB : 0 <= F /\ F + 8 <= 2 ^ 64 /\ 0 <= shadow_of F /\ shadow_of F + 8 <= 2 ^ 64 /\ 0 <= flagp
                     /\ flagp + 1 <= 2 ^ 64) by (clear - F0 FHI AFT AHI EKS RF FLagb; lia).
        pose proof (A_infwX1.lv_memEF_agree m3 F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                      ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3.
        pose proof (A_infwX1.lv_memEF_grows m3 F (shadow_of F) flagp) as GR3.
        pose proof (A_infwX1.lv_memEF_flag m3 F (shadow_of F) flagp FLagb) as FL0.
        change (InflA_Lv7a.lv_memEF m3 F (shadow_of F) flagp) with m2 in AG3, GR3, FL0.
        assert (WM2 : wmono psegs m3 m2) by exact (ShadowKitA.wmono_grow psegs m3 m2 GR3).
        assert (WXS0 : forall a, MemRel.in_franges [] a -> S <= a < S + 7176) by (intros a0 []).
        (* LMEMA at m3 (the window's constants) and at M4 *)
        pose proof HMG as HMG'.
        destruct HMG' as [Lrod3 Lsc3 Llens3 Lwork3 Lcodes3 Lwin3 Lin3 Lout3 Lzs3 Lfr3 Lputc3 Lnextc3 Loutc3 Lretc3 Lsh3 Lrt3
                          Linv3 Lawin3 LmapF3 LmapN3 LmapZ3 LmapS3 LmapP3 LmapW3 Lmapcs3].
        pose proof Lsh3 as (Ss3 & Sz3 & Si3 & Sp3 & Sw3 & Slf3 & Sdf3 & Sor3 & Shb3 & Sstk3).
        change (InflCtx6a.ca_CSP vG) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk3.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk3.
        pose proof HM4 as HM4'.
        destruct HM4' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Lsh4 _ _ _ _ _ _ _ _ _ _].
        pose proof Lsh4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sstk4).
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk4.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk4.
        change (InflCtx6a.ca_sp vG) with (bv_unsigned sp) in LmapF3.
        change (InflCtx6a.ca_NF vG) with F in LmapN3. unfold InflCtx6a.IA_NFR in LmapN3.
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in STK3.
        destruct FAB as (FAB1 & FAB2).
        destruct (IbPostA.mod_ex (InflCtx6a.fa_ofA (bv_unsigned sp)) 32 ltac:(clear; lia) FAB2) as (qa & Eqa).
        pose proof (IbPostA.sh_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384)) as RA.
        assert (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384) = 2048).
        { replace (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) with (8 * (4 * qa - 2048)) by (clear - Eqa; lia).
          change 16384 with (8 * 2048). apply IbPostA.nshz_al8; clear - Eqa FAB1 LOSP' ATL ALo; lia. }
        assert (ZC3 : shz0 psegs m2 (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
        { apply (ShadowE1.shz0_agree psegs _ m3 m2 _ _ AG3); [| exact Sstk3].
          intros y Hy D. rewrite E2048 in Hy. cbn [MemRel.in_franges] in D.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FBK, FLB.
          clear - Hy D RA RF FBK FLB FAT ATL LOSP' FAB1 SPH ALo. lia. }
        assert (OAMp : 0 < put1 -> amem_rng outp put1) by (intros _; clear - OAM PU; unfold amem_rng in *; lia).
        assert (WAM : 0 < arr_len (is_window sT) -> amem_rng W (arr_len (is_window sT)))
          by (intros H; exfalso; clear - H HWN; lia).
        change (768 + 16384) with 17152 in STZ.
        (* the stack's shadow at M4: case W's at the patched memory, moved off the record's ranges *)
        assert (AGP : MemRel.agree_out RGE M4 MP).
        { intros x Hx. unfold MP. apply A_infwHX2.patchA_off. intros B. exact (Hx (SUBR _ B)). }
        assert (AGP' : MemRel.agree_out RGE MP M4).
        { intros x Hx. unfold MP. symmetry. apply A_infwHX2.patchA_off. intros B. exact (Hx (SUBR _ B)). }
        assert (RGAM : forall r, In r RGE -> amem_rng (fst r) (snd r))
          by (intros r Hr; exact (proj1 (proj2 (HRNG HI0 r Hr)))).
        assert (RGSH : forall P n, amem_rng P n -> 0 < n -> MemRel.disj_franges RGE (shadow_of P) (Z.of_nat (nshz P n))).
        { intros P n AP0 N0 y Hy Hin. destruct (InflHdFrA.in_franges_In RGE y Hin) as (b & k & Hi & Hr).
          exact (InflHdFrA.client_not_shadow P n b k y AP0 (RGAM (b, k) Hi) N0 Hr Hy). }
        assert (AMCS : amem_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
        { pose proof (InflCtx6a.ia_am _ C) as (AMC & _). unfold v in AMC.
          cbn [A_infwHJRe.infw_cvAh A_infwEntry.infw_cvA InflCtx6a.ca_CSP InflCtx6a.ca_sp] in AMC.
          unfold InflCtx6a.IA_CSTK in AMC. exact AMC. }
        assert (Sstk4P : shz0 psegs MP (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384)
          by exact (ShadowE1.shz0_agree psegs _ M4 MP _ _ AGP (RGSH _ _ AMCS ltac:(clear; lia)) Sstk4).
        pose proof (A_infwX1.x_stz L m MP MP (bv_unsigned sp) lo F flagp S pv outp put1 W (arr_len (is_window sT)) KA
                      (MemRel.agree_out_refl _ MP) STZ Sstk4P XL FG ATL HML LOSP' SAM PAM OAMp WAM) as Z4P.
        assert (AMST : amem_rng (bv_unsigned sp - 17152) 17152)
          by (unfold amem_rng; right; clear - HML LOSP' SPH; unfold HIGHMEM_LO in *; lia).
        assert (Z4 : stk_shz0 psegs M4 (bv_unsigned sp) 17152)
          by exact (ShadowE1.shz0_agree psegs _ MP M4 _ _ AGP' (RGSH _ _ AMST ltac:(clear; lia)) Z4P).
        pose proof FKF3 as FK3'. unfold InflA_CallB.fkfA in FK3'. change (InflCtx6a.ca_NF vB) with F in FK3'.
        destruct FK3' as (FN3 & _ & FL3).
        pose proof (A_infwWX.wx_stk m3 m3 m3 lo (InflCtx6a.fa_ofA (bv_unsigned sp)) (bv_unsigned sp) STK3 ILO (fun x H => H)
                      LmapF3 (fun x H => H) ltac:(clear - FAB1 LOSP'; lia) ltac:(clear - SPH; lia)) as STK3'.
        destruct (A_infwX1.x_misc m3 m3 m2 lo (bv_unsigned sp) F flagp AG3
                    ltac:(intros x Hx; apply LmapN3; clear - Hx; lia) FN3 FL3
                    ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FBK; clear - FBK; lia)
                    ltac:(clear - FLagb; lia) Linv3 Lrt3 STK3' ILO GR3)
          as (MI2 & RT2 & STK2).
        (* the frame rule's inputs (as case D) *)
        pose proof (A_infwK.keep_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' MP KC (proj2 PU) HBL ATL LOSP' SPH) as KEEPX.
        assert (HCIr : forall iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) ->
                                  0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI)
          by (intros iv Hiv; split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv)
                                    | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv)]).
        assert (OBJ : forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + out_cap)
                                \/ (W <= a < W + arr_len (is_window sT)) \/ A_hookStmt.hook_XA a ->
                      infXA (LibRepA.bmapA (d_blocks d) LBL) HA pv ist outp out_cap hp (snd x') a).
        { intros a [Ha | [Ha | [Ha | [Ha | Ha]]]]; unfold infXA.
          - right; left. pose proof BKS as (blk & Eb & ESb & ENb). exists (is_self_blk ist), blk.
            split; [unfold LibRepA.inf_blksA; left; reflexivity|]. rewrite <- ESB0. split; [exact Eb|].
            unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ESb.
            unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. clear - Ha ESb ENb. lia.
          - left. unfold LibRepA.fp_strmA. exact Ha.
          - right; right; left. exact Ha.
          - exfalso. clear - Ha HWN. lia.
          - right; right; right; right. exact Ha. }
        assert (AF0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 36864 <= 2 ^ 64)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ALF; clear - ALF AFT AHI EKS; lia).
        (* the heap: the hbuf frame released, the window's block kept *)
        assert (HP3 : AHEAPa L RNG' (psa_m st')
                        (FKBo0 F :: OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p0) A0 (req_fa WSZ 1) :: L0) m3)
          by exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_perm AI _ _ _ _ _ _ (perm_swap _ _ _) HEAP3).
        assert (HP2 : AHEAPa L RNG' (psa_m st')
                        (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.mkABlock
                           (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ABHeap p0) A0 (req_fa WSZ 1) :: L0) m2).
        { apply (FREL L RNG' (psa_m st') _ m3 m2 0 F HP3).
          - intros x Hx. apply AG3. intros Hin. apply Hx. cbn [MemRel.in_franges] in Hin |- *.
            change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F) with flagp.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize. change (2 ^ (6 + 0)) with 64.
            change (64 / 8) with 8. clear - Hin. lia.
          - exact GR3.
          - exact FL0. }
        pose proof (A_infwX6.x_hbl AI FFA L RNG' (psa_m st') _ m3 F HP3 FKA) as HBLG.
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F) with flagp in HBLG.
        pose proof (HBLG _ (or_introl eq_refl)) as (BkN & _ & BtN & BFN & BLN).
        cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size]
          in BkN, BtN, BFN, BLN.
        (* the new window's constants (ictx at the grant) *)
        pose proof (InflCtx6a.ia_WB _ CG) as CWBG.
        pose proof (InflCtx6a.ia_am _ CG) as (_ & _ & _ & _ & _ & _ & _ & AMWG & _).
        pose proof (InflCtx6a.ia_o_W _ CG) as OWG.
        pose proof (InflCtx6a.ia_d_ZW _ CG) as DZW. pose proof (InflCtx6a.ia_d_SW _ CG) as DSW.
        change (InflCtx6a.ca_WB vG) with (A0 + A_hookStmt.HOOK_HDR_A) in CWBG, AMWG, OWG, DZW, DSW.
        change (InflCtx6a.ca_WN vG) with WSZ in CWBG, AMWG, OWG, DZW, DSW.
        change (InflCtx6a.ca_ZP vG) with pv in DZW. change (InflCtx6a.ca_S vG) with S in DSW.
        assert (WSZp : 256 <= WSZ <= 32768).
        { unfold WSZ. split; [replace 256 with (2 ^ 8) by reflexivity | replace 32768 with (2 ^ 15) by reflexivity];
            apply Z.pow_le_mono_r; clear - W815; lia. }   (*       pruned as l.1043 (3.3 s u in the full context) *)
        (* the twin's window length *)
        assert (EWL2 : arr_len (is_window s'') = WSZ).
        { pose proof CAR2 as (((_ & _ & WNC) & _) & _).
          (* rewrites, not cbn: a conversion through iset_head Xg 0 makes the kernel reduce Xg's definition *)
          destruct (win_fields_headW Xg 0) as (F1 & F2 & F3 & F4).
          rewrite F1, F2, F3, F4, XB2 in WNC. destruct WNC as (WLC & _).
          assert (EW2 : is_window s'' = is_window Xg).
          { rewrite <- (is_window_headW s'' (is_head sT)), EU1h, is_window_lenW. try rewrite <- EXg. reflexivity. }
          rewrite EW2, WLC, XB4, A_infwHWm.sR_headH, A_infwHWm.sL_headH. unfold WSZ. rewrite ESL.
          (* the plain leave state kept opaque: the kernel would otherwise reduce it to compare head and length *)
          generalize (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) as Xs. intros Xs. reflexivity. }
        (* the twin's core against the result's (SEQ) *)
        pose proof SQ1 as SQ1'. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ1'.
        destruct SQ1' as (EC1 & _). injection EC1 as _ _ _ _ _ _ _ EH1 _ _ _ _ EWB1 _ _ _ _ _ _ _ ESB1.
        assert (EWi : is_window_blk ist = None) by (rewrite <- EWB0; exact (proj1 WIFF HWB)).
        cbn [is_head is_window_blk is_self_blk is_reqwrap is_reqbits iset_head] in EH1, EWB1, ESB1.
        (* the message: kept from the entry (MSGV on the twin's denied inflate_p, as case D) *)
        assert (MV : zs_msg (zr_strm zrX) = MSG_NULL \/ 10 <= zs_msg (zr_strm zrX) <= 27).
        { pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & MOK & _) & _).
          assert (MZ : zs_msg (zc_strm (mkZCall inb out_cap z)) = MSG_NULL
                       \/ 10 <= zs_msg (zc_strm (mkZCall inb out_cap z)) <= 27).
          { cbn [zc_strm]. unfold ZiRepA.zmsg_infA in MOK. destruct MOK as [(E & _) | (E & _)]; [left | right]; exact E. }
          pose proof (MSGV None (iset_head sT 0) (mkZCall inb out_cap z) flush UIs WCLs ZC MZ) as M0.
          rewrite EDEN in M0. rewrite EZG, A_infwHWm.sR_headH, A_infwHWm.cL_headH.
          destruct (Infl6C.cL_fields (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) as (_ & _ & K3 & _).
          cbn [snd zret_of_icall zstrm_of_icall zr_strm zs_msg] in M0 |- *. rewrite K3. exact M0. }
        (* the call record at the leave (the twin's finA, as case D) *)
        destruct (InflA_CallG.finA vB InflateArms.SLeave wJ) as [wf rcf] eqn:EF.
        destruct (A_infwX2.fin_callA vB InflateArms.SLeave wJ wf rcf EF LRJ (fun rc0 H => ltac:(discriminate H)))
          as (Nif & Aif & NAif & Nof & Aof & NAof & NPutf & ERWf & EOBf & EINf & EMSf).
        assert (EWC : w_c wf = cl)
          by (unfold cl; rewrite EWL, InflA_CallWbh.clA_wlW;
              unfold InflA_CallG.finA in EF; cbv zeta in EF; injection EF as <- _; reflexivity).
        rewrite EWC in Nif, Aif, NAif, Nof, Aof, NAof, NPutf, EOBf, EINf, EMSf.
        change (InflCtx6a.ca_NI vB) with (zlength inb + 4) in NAif.
        change (InflCtx6a.ca_NO vB) with out_cap in NAof.
        (* LMEMA at m3 on the call constants with the window *)
        unfold vG, vB, v in Lzs3, Lsc3, Llens3, Lwork3, Lcodes3, Lwin3, Lout3, LmapZ3, LmapS3, LmapP3, LmapW3, Ss3, Sz3, Sw3.
        cbn [A_infwUwc.icv_setwA A_infwK.icv_lbA A_infwEntry.infw_cvA InflCtx6a.ca_ZP InflCtx6a.ca_S InflCtx6a.ca_I0
             InflCtx6a.ca_P0 InflCtx6a.ca_WB InflCtx6a.ca_WN InflCtx6a.ca_NO InflCtx6a.ca_fa InflCtx6a.ca_ff
             InflCtx6a.ca_opq InflCtx6a.ca_hd w_s w_c w_r]
          in Lzs3, Lsc3, Llens3, Lwork3, Lcodes3, Lwin3, Lout3, LmapZ3, LmapS3, LmapP3, LmapW3, Ss3, Sz3, Sw3.
        unfold InflCtx6a.izsA in Lzs3.
        destruct Lzs3 as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
        (* the objects apart from the hbuf frame and its slot flag (as case D), and the new window *)
        assert (APB : forall P n, (exists b, In b L0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= P
                                             /\ P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                                         + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
                      (P + n <= F \/ F + 64 <= P) /\ (P + n <= flagp \/ flagp + 1 <= P)).
        { intros P n (b & Hb & B1 & B2). destruct (HBL b Hb) as (_ & _ & _ & H1 & H2). clear - B1 B2 H1 H2. lia. }
        assert (TB : forall b : ablk3, In b (LB ++ LBL) -> In (to_ablock b) L0)
          by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
        assert (APP : (pv + 112 <= F \/ F + 64 <= pv) /\ (pv + 112 <= flagp \/ flagp + 1 <= pv)).
        { apply APB. destruct PVB as (b & Hb & B1 & B2). exists (to_ablock b). split; [exact (TB b Hb)|].
          unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1 B2. lia. }
        assert (APS2 : (S + 7176 <= F \/ F + 64 <= S) /\ (S + 7176 <= flagp \/ flagp + 1 <= S)).
        { apply APB. pose proof BKS as (blk & Eb & ESb & ENb). exists (to_ablock blk).
          split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
          unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ESb.
          unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. unfold ab3_addr, ab3_size in *. clear - ESb ENb. lia. }
        assert (APO : 0 < out_cap -> (outp + out_cap <= F \/ F + 64 <= outp) /\ (outp + out_cap <= flagp \/ flagp + 1 <= outp)).
        { intros HOc. apply APB. destruct (OPOS HOc) as (_ & (b & Hb & B1 & B2) & _). exists (to_ablock b).
          split; [exact (TB b Hb)|]. unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1 B2. lia. }
        assert (F47 : 0 <= F /\ F + 64 <= 2 ^ 47) by (clear - F0 FHI AFT AHI EKS; lia).
        unfold req_fa, A_hookStmt.HOOK_HDR_A in BFN, BLN, BkN, BtN.
        unfold A_hookStmt.HOOK_HDR_A in CWBG, AMWG, OWG, DZW, DSW.
        assert (APW : (A0 + 32 + WSZ <= F \/ F + 64 <= A0 + 32) /\ (A0 + 32 + WSZ <= flagp \/ flagp + 1 <= A0 + 32))
          by (clear - BFN BLN WSZp; lia).
        assert (AMW' : amem_rng (A0 + 32) WSZ) by (apply AMWG; clear - WSZp; lia).
        assert (W16 : (A0 + 32) mod 16 = 0).
        { destruct CWBG as (_ & _ & [(E & _) | (_ & _ & W16)]); [exfalso; clear - E WSZp; lia | exact W16]. }
        assert (A0p : 0 < A0 + 32).
        { clear - BkN. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in BkN. lia. }
        assert (AWhi : A0 + 32 + WSZ <= 2 ^ 47) by (clear - AMW'; unfold amem_rng, SHB, HIGHMEM_LO in AMW'; lia).
        assert (W8a : (A0 + 32) mod 8 = 0).
        { destruct (IbPostA.mod_ex (A0 + 32) 16 ltac:(clear; lia) W16) as (q & Eq). rewrite Eq.
          replace (16 * q) with ((2 * q) * 8) by ring. apply Z.mod_mul. clear; lia. }
        assert (W8b : WSZ mod 8 = 0).
        { unfold WSZ. replace (is_wbits sl) with (3 + (is_wbits sl - 3)) by ring.
          rewrite Z.pow_add_r by (clear - W815; lia). change (2 ^ 3) with 8. rewrite Z.mul_comm. apply Z.mod_mul.
          clear; lia. }
        assert (DZ := A_infwX3.obj_disj pv 112 F flagp PAM (proj1 APP) (proj2 APP) (proj1 F47) (proj2 F47)).
        assert (DS := A_infwX3.obj_disj S 7176 F flagp SAM (proj1 APS2) (proj2 APS2) (proj1 F47) (proj2 F47)).
        assert (DW := A_infwX3.obj_disj (A0 + 32) WSZ F flagp AMW' (proj1 APW) (proj2 APW) (proj1 F47) (proj2 F47)).
        (* the z_stream and its cursors at m2 *)
        pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0' & _ & PV64).
        assert (WRZ : wr_at psegs m2 pv 112)
          by exact (wr_at_transport psegs m3 m2 pv 112
                      (A_infwWX.wr_at_of_mapped m3 pv 112 LmapZ3 ltac:(clear - PIMG; lia) ltac:(clear - PV64; lia)) WM2).
        pose proof Rti as Rti'. pose proof Rto as Rto'. pose proof Rad as Rad'. pose proof Rdt as Rdt'.
        rewrite EZc in Rti', Rto', Rad', Rdt'.
        pose proof MV as MV'. rewrite EZc in MV'.
        cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg zs_total_in zs_total_out zs_adler zs_data_type zs_msg]
          in Rti', Rto', Rad', Rdt', MV'.
        destruct (A_infwX2.x_zs m3 m2 F flagp pv S (inp - 4) outp (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) cl
                    {| zs_total_in := ic_total_in cl; zs_total_out := ic_total_out cl; zs_adler := ic_adler cl;
                       zs_data_type := ic_data_type cl; zs_msg := ic_msg cl |}
                    AG3 DZ WRZ PV0' PV8 PV64 PIMG Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88
                    eq_refl eq_refl eq_refl eq_refl eq_refl MV' Rti' Rto' Rad' Rdt') as (ZS2 & CUR2).
        (* the shadow of the z_stream, the state and the window, apart from the epilogue's stores *)
        pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APs & _ & _).
        assert (SHPz := A_infwX3.sh_disj pv 112 F flagp PV8 eq_refl ltac:(clear; lia) ltac:(clear - PV0; lia)
                         ltac:(clear - PAM; unfold amem_rng, SHB, HIGHMEM_LO in PAM; lia) F64 (proj1 APP) FBK FLB).
        assert (S8 : S mod 8 = 0).
        { destruct (IbPostA.mod_ex S 16 ltac:(clear; lia) S16) as (q & Eq). rewrite Eq.
          replace (16 * q) with ((2 * q) * 8) by ring. apply Z.mod_mul. clear; lia. }
        assert (SHSz := A_infwX3.sh_disj S 7176 F flagp S8 eq_refl ltac:(clear; lia) ltac:(clear - SIMG; lia) S47 F64
                         (proj1 APS2) FBK FLB).
        assert (SHWz := fun _ : 0 < WSZ =>
                  A_infwX3.sh_disj (A0 + 32) WSZ F flagp W8a W8b ltac:(clear - WSZp; lia) ltac:(clear - A0p; lia) AWhi
                    F64 (proj1 APW) FBK FLB).
        destruct (A_infwX3.x_shz m3 m2 F flagp pv S (A0 + 32) WSZ AG3 SHPz SHSz SHWz ltac:(clear - A0p; lia)
                    ltac:(clear - WSZp; lia) Sz3 Ss3 Sw3) as (ZS3 & SS3 & SW3).
        destruct (A_infwX3.x_state m3 m2 F flagp pv S (A0 + 32) WSZ (iset_head s'' hp) AG3 DS (fun _ => DW)
                    ltac:(clear - SIMG; lia) ltac:(clear - S47; lia) ltac:(clear - A0p; lia) ltac:(clear - AWhi; lia)
                    Lsc3 Llens3 Lwork3 Lcodes3 Lwin3) as (SC2 & CL2 & CW2 & CC2 & WC2).
        (* ---- the return state ---- *)
        { exact (hwj_cutG2 L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk OIMG OAM OPOS HAT HREP HP0 sz sT SQP S W GA EhT ATL HML STZ RAE FRM0 m' F R GR FBK KP hb HBOF sJ0 cJ0 rJ0 x' Lh HWB n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 HRP HREL wp wh hd1 EALL HDx LRG AN0 AN1 BKS IV SIMG S47 SAM PAM FLB ALo FG XL FAT PU LOSP' SPH SUBR GR4P KA FAB1 WMA4 sU1 d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL b0 p0 ED A0 SO3 AEF3 FR3 s'' Eb0 gU HBL FLagb RECB RD MSD D2 D10 Dsv D3 D4 HI HO EGRTs istX zrX EX SQ1 CARG Rrc Rcons Rolen Rbytes Xg EXg EU1h CAR2 XB2 RG2 EZc UB2 ESB0 ESELF NSELF RF FB AG3 WM2 WXS0 Lout3 LmapS3 LmapP3 LmapW3 Sstk3 qa RA E2048 ZC3 OAMp WAM RGSH AMCS Z4P Z4 MI2 RT2 STK2 KEEPX HCIr OBJ HP2 OWG DZW DSW WSZp EWL2 EH1 EWB1 ESB1 EWi wf rcf NAif Nof NAof NPutf ERWf APO F47 AMW' W16 A0p AWhi WRZ ZS2 CUR2 APs ZS3 SS3 SW3 SC2 CL2 CW2 CC2 WC2). }
  Qed.

  (**               (    (4), proof only): the part of inflate_HW_A from cut point 5 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hwj_cutD3 :
      forall (L : ABase.alayout),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (LB LBL : list ablk3),
      forall (FK : list ablock),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo pv flush inp outp out_cap hp : Z),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      forall (hd : gz_header),
      forall (junk : list byte),
      forall (PRE : @A_irwStmt.zi_hook_preA rc AI RESV L RNG d s LB LBL FK m ra sp (wz RATP_A) fc lo INFW_STACK_A),
      forall (SPL : @bv_unsigned 64 sp < 2 ^ 47),
      forall (TR1 : @In (list Z) [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L)),
      forall (TR2 : @In (list Z) [ABase.AMALLOC_PC] (ABase.al_U L)),
      forall (UAR : uar_on psegs m),
      forall (SHBo : shbase_ok psegs m),
      let L0 : list ablock := @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK in
      forall (SMF : FrameOccA.sm_free L L0 0),
      forall (AFK : AFake_iface.afake_rng L RNG),
      forall (FKA : @ABase.ablk rc (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
      forall (SREP : ZiRepA.srep_infA m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z ist),
      forall (PV8 : pv mod 8 = 0),
      forall (PVB : in_blocksA (LB ++ LBL) pv 112),
      forall (ZAP : A_irwStmt.zi_apartA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist lo sp),
      forall (ZFP : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist),
      forall (CARi : InflateCarDef.CAR ist),
      forall (CUR : zi_cursorsA m pv inp (@zlength Z inb) outp out_cap),
      forall (INB : bytes_at psegs m inp (Stdio.to_bytes inb)),
      forall (INBB : @Forall Z (λ b : Z, 0 <= b < 256) inb),
      forall (INL : @zlength Z inb + 4 < 2 ^ 31),
      forall (PAD : bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0])),
      forall (IMGI : AddrA.img_hi <= inp - 4),
      forall (AMI : amem_rng (inp - 4) (@zlength Z inb + 4)),
      forall (INBK : in_blocksA (LB ++ LBL) (inp - 4) (@zlength Z inb + 4)),
      forall (INAP : inp + @zlength Z inb <= lo ∨ @bv_unsigned 64 sp <= inp - 4),
      forall (INSL : A_irwStmt.slice_okIA RNG m (inp - 4) (@zlength Z inb + 4)),
      forall (INDJ : ∀ a : Z, inp - 4 <= a < inp + @zlength Z inb → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a),
      forall (OUTC : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk]),
      forall (OCAP : 0 <= out_cap < 2 ^ 31),
      forall (OUT0 : 0 < outp),
      forall (OIMG : AddrA.img_hi <= outp),
      forall (OAP : outp + out_cap <= lo ∨ @bv_unsigned 64 sp <= outp),
      forall (ORNG : rng RNG outp out_cap),
      forall (OAM : amem_rng outp out_cap),
      forall (OPOS : 0 < out_cap → amem_rng outp out_cap ∧ in_blocksA (LB ++ LBL) outp out_cap ∧ A_irwStmt.slice_okIA RNG m outp out_cap),
      forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb ∧ (hp ≠ 0 → ¬ hfpA HA (is_head ist) hd a) ∧ ¬ A_hookStmt.hook_XA a),
      forall (ODJ0 : out_cap = 0 → ¬ pv < outp < pv + 112 ∧ ¬ inp - 4 < outp < inp + @zlength Z inb ∧ ¬ ∃ (b : N) (blk : ablk3), @In N b (LibRepA.inf_blksA ist) ∧ LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL b = @Some ablk3 blk ∧ ab3_addr blk < outp < ab3_addr blk + ab3_size blk),
      forall (FLR : Z_NO_FLUSH <= flush <= Z_TREES),
      forall (HAT : HA (is_head ist) = @Some Z hp),
      forall (HREP : hp ≠ 0 → hrepA m HA (is_head ist) hd),
      forall (HFIT : is_head ist ≠ 0 → hfitA hd),
      let RGE : list (Z * Z) := ZtRepA.head_rangesA HA (is_head ist, hd) in
      forall (HRNG : is_head ist ≠ 0 → ∀ r : Z * Z, @In (Z * Z) r RGE → in_blocksA (LB ++ LBL) r.1 r.2 ∧ amem_rng r.1 r.2 ∧ AddrA.img_hi <= r.1 ∧ (r.1 + r.2 <= lo ∨ @bv_unsigned 64 sp <= r.1) ∧ A_irwStmt.slice_okIA RNG m r.1 r.2),
      forall (HAPT : is_head ist ≠ 0 → ZtRepA.ranges_apartA RGE),
      forall (HDJ : is_head ist ≠ 0 → ∀ a : Z, hfpA HA (is_head ist) hd a → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb),
      forall (TLF : shz0 psegs m INF_LENFIX_A 2048),
      forall (TDF : shz0 psegs m INF_DISTFIX_A 128),
      forall (TOR : shz psegs m INF_ORDER_A 38),
      forall (TCK : Ck6aStmt.ck_tabs_shz0 m),
      forall (TLB : shz psegs m AddrA.d_inflate_table__lbase 62),
      forall (TLE : shz psegs m AddrA.d_inflate_table__lext 62),
      forall (TDB : shz0 psegs m AddrA.d_inflate_table__dbase 64),
      forall (TDE : shz0 psegs m AddrA.d_inflate_table__dext 64),
      forall (HP0 : nzW hp),
      forall (sz : Z),
      forall (EASKi : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (sT : inflate_state),
      forall (SQP : ZiSeqR.SEQr ist sT),
      forall (S W : Z),
      forall (SAt : ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z sT S W hp),
      forall (SQ : InflateIeq.SEQ ist sT),
      forall (ZS : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m pv S z),
      forall (GA : ZRepA.gzh_addrA HA (is_head sT) hp),
      forall (EhT : is_head sT = is_head ist),
      forall (HAT0 : head_atA HA ist hp),
      forall (HI0 : nzW (is_head ist)),
      forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
      forall (N4' : @zlength Z (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
      forall (NSY : is_mode ist ≠ SYNC),
      forall (EASK : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2),
      forall (ZEQ : InflateIeqApi.zret_dteq (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2),
      forall (SQR : InflateIeq.SEQ (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1),
      forall (EDT : zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2) = zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2)),
      forall (EASKT : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (EHP : HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush = (let '(s', z, a) := HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush in (iset_head s' 0, z, a))),
      forall (EASKJ : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (RGT : ZiRepA.isk_rangesA sT),
      forall (CART : InflateCarDef.CAR sT),
      forall (CART0 : InflateCarDef.CAR (iset_head sT 0)),
      forall (HEAP : AHEAPa L RNG (psa_m s) L0 m),
      forall (MI : mem_inv psegs m),
      forall (RT : RtCellsA.rt_cellsA m),
      forall (STK : stk psegs m lo (@bv_unsigned 64 sp)),
      forall (ATL : @ATOP rc + 4096 <= lo),
      forall (HML : HIGHMEM_LO <= lo),
      forall (LOSP : lo + (768 + 16384) <= @bv_unsigned 64 sp),
      forall (SPT : @bv_unsigned 64 sp <= ABase.al_top L),
      forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
      forall (STZ : stk_shz0 psegs m (@bv_unsigned 64 sp) 17152),
      forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (RLO : rng RNG lo (ABase.al_top L - lo)),
      forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
      forall (PVA : pv + 112 <= @ATOP rc),
      forall (AHI : @ATOP rc <= 140737479966720),
      forall (PV0 : 0 < pv),
      forall (UPV : @bv_unsigned 64 (wz pv) < 2 ^ 63),
      forall (UFL : @bv_unsigned 64 (wz flush) <= 6),
      forall (ILO : AddrA.img_hi <= lo),
      forall (m' : mem),
      forall (F : Z),
      forall (R : bvmap 5 word),
      forall (HRF : RegsFull.rfull R),
      forall (R1 : PropExec.getr R 1 = SymEx2Expr.zw InflA_En1a.en_SMRET),
      forall (R2 : PropExec.getr R 2 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R8 : PropExec.getr R 8 = SymEx2Expr.zw (@bv_unsigned 64 sp)),
      forall (R9 : PropExec.getr R 9 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R10 : PropExec.getr R 10 = SymEx2Expr.zw F),
      forall (R18 : PropExec.getr R 18 = wz pv),
      forall (R21 : PropExec.getr R 22 = wz flush),
      forall (R25 : PropExec.getr R 21 = SymEx2Expr.zw SHB),
      forall (R3 : PropExec.getr R 3 = gp),
      forall (R4 : PropExec.getr R 4 = wz RATP_A),
      forall (Csv : ∀ r o : Z, @In (Z * Z) (r, o) InflCtx6a.ia_saved → MemRel.cell Segs6a.s6a_segs m' (@bv_unsigned 64 sp - InflCtx6a.IA_SAVE + o) 8 (@bv_unsigned 64 (PropExec.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r)))),
      forall (AG : MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m'),
      forall (GR : ∀ x : word, m x ≠ @None byte → m' x ≠ @None byte),
      forall (MI' : mem_inv psegs m'),
      forall (RT' : RtCellsA.rt_cellsA m'),
      forall (STK' : stk psegs m' lo (@bv_unsigned 64 sp)),
      forall (STZ' : stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK),
      forall (F0 : 0 < F),
      forall (F64 : F mod 64 = 0),
      forall (FBK : @ABase.ablk rc F (F + 64)),
      forall (FLO : ABase.al_fake L <= F),
      forall (FHI : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (HEAP' : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m'),
      forall (SHZ : shz0 psegs m' F 64),
      forall (SHW : ShadowWrA.shw psegs m' F 64),
      let flagp : Z := AFake_iface.fflag L 0 F in
      forall (RWF : ∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz flagp)]),
      forall (KP : FrameA.fk_keep L0 m m'),
      forall (FOK : @A_infwEntry.infw_fkokA rc L F),
      forall (EN : ∀ (m' : mem) (F : Z), MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m' → FrameA.fk_keep L0 m m' → (∀ x : word, m x ≠ @None byte → m' x ≠ @None byte) → mem_inv psegs m' → RtCellsA.rt_cellsA m' → stk psegs m' lo (@bv_unsigned 64 sp) → stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK → @A_infwEntry.infw_fkokA rc L F → AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m' → shz0 psegs m' F 64 → ShadowWrA.shw psegs m' F 64 → (∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]) → ∃ hb : InflHdSA.hbufsA, A_infwHWE.hb_ofA HA (is_head ist) hd hb ∧ InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd ∧ ZiHdKept.hfit hd ∧ InflHdSA.hrepA6 m' hp hb hd ∧ InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG ∧ InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m' ∧ InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) ∧ HEAD <= is_mode sT <= MEM ∧ InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG (AFake_iface.fflag L 0 F) ∧ (∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 (AFake_iface.fflag L 0 F) ∧ Ck6aStmt.ck_tabs_shz0 M2) ∧ @arr_len Z (is_window sT) <= 2 ^ 15 ∧ (0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))) ∧ (∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n) ∧ (outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp) ∧ InflateInvC.UIc (iset_head sT 0) ∧ InflateInvW.WCL (iset_head sT 0) ∧ ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      forall (hb : InflHdSA.hbufsA),
      forall (HBOF : A_infwHWE.hb_ofA HA (is_head ist) hd hb),
      forall (HCX : InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd),
      forall (HFT : ZiHdKept.hfit hd),
      forall (HR6 : InflHdSA.hrepA6 m' hp hb hd),
      forall (C : InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)),
      forall (FP : InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG),
      forall (HM : InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m'),
      forall (HX : InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (Hmode : HEAD <= is_mode sT <= MEM),
      forall (FKP : InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG flagp),
      forall (KEEP : ∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 flagp ∧ Ck6aStmt.ck_tabs_shz0 M2),
      forall (W15 : @arr_len Z (is_window sT) <= 2 ^ 15),
      forall (WSW : 0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))),
      forall (WSO : ∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n),
      forall (HPC : outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp),
      forall (UIs : InflateInvC.UIc (iset_head sT 0)),
      forall (WCLs : InflateInvW.WCL (iset_head sT 0)),
      forall (WSH : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      let v : InflCtx6a.icvA := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp in
      let vB : InflCtx6a.icvA := A_infwK.icv_lbA v (FKBo0 F :: L0) in
      forall (CM : InflA_CallH.callmA vB (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} [0; 0; 0; 0]),
      forall (rhF8 : ABase.al_fake L mod 8 = 0),
      forall (rhBKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (rhBKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (rhIV : ZiRepA.isk_invA sT S W pv),
      forall (rhH0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (rhSZ : stk_shz0 Segs6a.s6a_segs m' (InflCtx6a.ca_CSP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) InflCtx6a.IA_CSTK),
      forall (rhHPm : @A_infwHPA.HPI rc AI vB RNG m'),
      forall (rhPUT : 0 <= ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))),
      forall (rhHFB : @Forall (Z * Z) (λ iv : Z * Z, A_infwHPA.inblkI (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) iv.1 (iv.2 - iv.1)) (A_infwHPA.hfp_ivlsA hp hb hd)),
      forall (rhHPK : InflA_CallAh.hpkAH vB (@A_infwHPA.HPI rc AI) hb RNG m' hd (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))))),
      forall (sJ0 : inflate_state),
      forall (cJ0 : icall),
      forall (rJ0 : iregs),
      let r1 : iregs := InflCallC.rpad rJ0 in
      let wJ : iw := {| w_s := sJ0; w_c := InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0); w_r := r1 |} in
      forall (ELU : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sJ0; w_c := cJ0; w_r := rJ0 |})),
      forall (ELJ : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, wJ)),
      forall (Esz : sz = mul32 (shl32 1 (is_wbits sJ0)) 1),
      forall (EDEN : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = (iset_mode (Infl6B.sR sJ0 rJ0) MEM, zret_of_icall (Infl6B.cR cJ0 rJ0) Z_MEM_ERROR)),
      forall (EGRT : ∀ (b : Prog.blk) (g0 : Z → Z), (HarnessFacts.inflate_p ivar_16 (@Some (Prog.blk * (Z → Z)) (b, g0)) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = HarnessFacts.leave_tail (InflCtx6a.ca_flush vB) (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR sJ0 rJ0) b g0) (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ic_next_out (Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0)))) (Infl6B.cR cJ0 rJ0) rJ0),
      forall (LRJ : InflateInv.LRNGq (InflCtx6a.ca_NI vB) (InflCtx6a.ca_NO vB) (InflCtx6a.ca_WN vB) (InflCtx6a.ca_TOT0 vB) wJ),
      forall (SIJ : InflateInv.sinv sJ0),
      forall (x' : InflateHead.hw),
      forall (EQH : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) hp, hd) = (InflateArms.SLeave, x')),
      forall (Lh : Z),
      forall (EWL : InflatePHead.whd x'.1 0 = InflateHmBridge.wl wJ Lh),
      forall (HLen : Lh = is_length sJ0 ∨ InflateHmBridge.live_mode (is_mode sJ0) = false ∧ 0 <= Lh < 2 ^ 32),
      forall (HLXJ : InflCtx6a.LXA vB (InflatePHead.whd x'.1 0)),
      forall (HLSJ : InflCtx6a.same_blocksA (w_s (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) (w_s (InflatePHead.whd x'.1 0))),
      let sl : inflate_state := InflA_CallG.slA (InflatePHead.whd x'.1 0) in
      forall (EWBJ : is_window_blk sl = @None Prog.blk),
      forall (HWB : W = 0),
      forall (HWN : @arr_len Z (is_window sT) = 0),
      forall (EWS : is_wsize sl = 0),
      forall (EWH : is_whave sl = 0),
      forall (EWX : is_wnext sl = 0),
      forall (EWL0 : @arr_len Z (is_window sl) = 0),
      forall (W815 : 8 <= is_wbits sl <= 15),
      forall (WDWJ : InflateIeq.WDW sl),
      forall (CP1 : 0 <= ir_out r1 - ir_left r1 < 2 ^ 31),
      let put1 : Z := ir_put r1 in
      forall (CP2 : ir_out r1 - ir_left r1 <= put1),
      forall (CP3 : 0 <= put1 <= out_cap),
      forall (n0 rt : Z),
      forall (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word),
      forall (M4 : mem),
      forall (MSU : mstepsF Segs6a.s6a_segs RNG (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} R (SymEx2Expr.zw InflA_En1a.en_SMRET) m' Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR (SymEx2Expr.zw InflA_Lv5a.lv5_RU) (SymEx2Expr.zw (InflCtx6a.ca_CSP vB)) (PropExec.getr (InflCtx6a.ca_R0 vB) 3) (PropExec.getr (InflCtx6a.ca_R0 vB) 4) y5 y6 y7 (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) (SymEx2Expr.zw (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (InflCtx6a.ca_P0 vB + put1)) (SymEx2Expr.zw (ir_out r1 - ir_left r1)) y13 y14 y15 y16 y17 (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) y28 y29 y30 y31) (SymEx2Expr.zw AddrA.f_updatewindow) M4 Segs6a.s6a_rom)),
      let cl : icall := InflA_CallG.clA vB (InflatePHead.whd x'.1 0) in
      let rU : iregs := irset_ret (irset_next r1 n0) rt in
      forall (HM4 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} M4),
      forall (BK4 : ∀ x : word, ¬ InflA_CallAh.bodyXAH vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M4 x = m' x),
      forall (GR4 : ∀ x : word, m' x ≠ @None byte → M4 x ≠ @None byte),
      forall (FKF4 : InflA_CallB.fkfA vB M4 flagp),
      forall (CKT4 : Ck6aStmt.ck_tabs_shz0 M4),
      forall (BK04 : ∀ x : word, ¬ InflA_CallAh.bodyXAH0 vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → InflCtx6a.scr_keepA vB (@bv_unsigned 64 x) → M4 x = m' x),
      forall (HHD : is_head (w_s x'.1) = InflCtx6a.ca_hd vB),
      forall (HRP : InflHdSA.hrepA6 M4 (InflCtx6a.ca_hd vB) hb x'.2),
      forall (HREL : ZiHdKept.hrel hd x'.2),
      forall (EW1h : InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) (is_head sT)),
      forall (ELUs : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := iset_head sJ0 (is_head sT); w_c := cJ0; w_r := rJ0 |})),
      forall (EWRJ : is_window_blk (Infl6B.sR sJ0 rJ0) = @None Prog.blk),
      forall (LNWJ : HarnessFacts.leave_need (InflCtx6a.ca_flush vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0 = true),
      forall (Ui : InflateInvC.UIc (iset_head ist 0)),
      forall (WCi : InflateInvW.WCL ist),
      forall (wp : iw),
      forall (GRG : InflateHmBridge.RG wp),
      forall (Esz' : sz = mul32 (shl32 1 (is_wbits sl)) 1),
      forall (wh : iw),
      forall (hd1 : gz_header),
      forall (ELi : InflateArms.inf_loop ivar_16 flush (A_infwWm.HB.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
      forall (SRL : A_infwWm.HB.srel wh wp),
      forall (NNi : HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true),
      forall (WNi : is_window_blk (w_s (RESTORE wp)) = @None Prog.blk),
      forall (EALL : ∀ g : zghost, @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd g = @Prog.MRet (inflate_state * ZRet * gz_header * zghost) (A_infwWm.HB.lv_fin flush wh (A_infwWm.HB.lv_so flush wh (A_infwWm.HW.hk_ans G0 g)), hd1, A_infwWm.HW.hk_after req_fa (shl32 1 (is_wbits sl)) 1 g)),
      forall (EP : @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd (A_infwWm.g0A d) = @sbind zghost (option inflate_state) (inflate_state * ZRet * gz_header) (@Inflate.updatewindow zghost (hooksD req_fa G0) sl (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)) (λ so : option inflate_state, @sret zghost (inflate_state * ZRet * gz_header) (A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 so)) (A_infwWm.g0A d)),
      forall (EW1 : InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (HcI0 : Inflate.inflateStateCheck ist = false),
      forall (HDx : hd1 = x'.2),
      forall (HLT : ∀ a : option (Prog.blk * (Z → Z)), let s := (A_infwHWt.HB.lv_fin flush wh (A_infwHWt.HB.lv_so flush wh a)).1 in InflateIeq.live_length s = true ∨ InflateIeq.hlen_live (is_mode s) = true → is_length s = is_length (w_s x'.1)),
      forall (LXh : is_length (w_s x'.1) = Lh),
      forall (LRG : 0 <= Lh < 2 ^ 32),
      forall (RSV : AMalloc_iface.aresv_ok L RESV),
      forall (HCI : A_hookStmt.hook_ciA (@AMalloc_iface.aci rc AI)),
      forall (AEF : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SCH : 0 <= @d_sched32 aptrA zt zobj d < 2 ^ 32),
      forall (AN0 : 0 <= @d_alloc_n aptrA zt zobj d),
      forall (AN1 : @d_alloc_n aptrA zt zobj d + 1 < 2 ^ 31),
      forall (CFG : @Forall Z (λ b : Z, 0 <= b < 256) (@d_cfg aptrA zt zobj d)),
      forall (BKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (BKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (IV : ZiRepA.isk_invA sT S W pv),
      forall (S16 : S mod 16 = 0),
      forall (SIMG : AddrA.img_hi <= S),
      forall (S47 : S + 7176 <= 2 ^ 47),
      forall (SAM : amem_rng S 7176),
      forall (PIMG : AddrA.img_hi <= pv),
      forall (PAM : amem_rng pv 112),
      forall (WIFF : W = 0 ↔ is_window_blk sT = @None Prog.blk),
      forall (WFACT : W ≠ 0 → 0 <= is_wbits sT <= 23 ∧ @arr_len Z (is_window sT) = 2 ^ is_wbits sT ∧ W mod 16 = 0 ∧ AddrA.img_hi <= W ∧ W + @arr_len Z (is_window sT) <= 2 ^ 47 ∧ amem_rng W (@arr_len Z (is_window sT))),
      forall (FLB : @ABase.ablk rc flagp (flagp + 1)),
      forall (FLT : flagp + 1 <= @ATOP rc),
      forall (FLR1 : ABase.al_fake L + 4096 <= flagp < ABase.al_fake L + 36864),
      forall (FFL : ABase.al_fake L + 36864 <= F),
      forall (FFH : F + AFake_iface.fk_fsize 0 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (ALF : ABase.AIMG_HI <= ABase.al_fake L),
      forall (AFT : ABase.al_fake L + 11571200 <= @ATOP rc),
      forall (ALo : 140735332483072 <= @ATOP rc),
      forall (EKS : AFake_iface.FAKESZ = 11571200),
      forall (FG : @A_infwX1.fgeoA rc L),
      forall (XL : A_infwX1.xlayA L (@bv_unsigned 64 sp) F flagp),
      forall (FAT : F + 64 <= @ATOP rc),
      forall (CWB : 0 <= InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) < 2 ^ 63 ∧ (InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∨ 0 < InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) <= 2 ^ 23 ∧ 0 < InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) mod 16 = 0)),
      forall (PU : 0 <= put1 <= out_cap),
      forall (WN0 : 0 <= @arr_len Z (is_window sT)),
      forall (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (BS : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) S ZiRepA.IS_SIZE_A),
      forall (BP : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) pv 112),
      forall (BO : 0 < out_cap → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) outp out_cap),
      forall (BW : 0 < @arr_len Z (is_window sT) → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) W (@arr_len Z (is_window sT))),
      forall (LOSP' : lo + 17152 <= @bv_unsigned 64 sp),
      forall (SPH : @bv_unsigned 64 sp <= 2 ^ 47),
      forall (APART : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 → ¬ S <= a < S + 7176 ∧ ¬ pv <= a < pv + 112 ∧ ¬ outp <= a < outp + out_cap ∧ ¬ W <= a < W + @arr_len Z (is_window sT)),
      forall (SUBR : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → MemRel.in_franges RGE x),
      forall (RECAP : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → ¬ ABase.al_fake L + 88 <= x < ABase.al_fake L + 36864),
      let MP : mem := A_infwHJRp.patchA hp hb x'.2 m' M4 in
      forall (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L L0 put1 m' MP),
      forall (HDS0 : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → MP (wa a) = m' (wa a)),
      forall (FLS0 : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → MP (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (HDS : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → M4 (wa a) = m' (wa a)),
      forall (FLS : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → M4 (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (IMGR : ∀ a : Z, a < AddrA.img_hi → ¬ MemRel.in_franges RGE a),
      forall (GR4P : ∀ x : word, m' x ≠ @None byte → MP x ≠ @None byte),
      forall (GRPM : ∀ x : word, MP x ≠ @None byte → M4 x ≠ @None byte),
      forall (FRMP : ∀ x : word, ¬ InflA_CallF.bodyXA vB 0 put1 (@bv_unsigned 64 x) → ¬ W <= @bv_unsigned 64 x < W + @arr_len Z (is_window sT) → MP x = m' x),
      forall (TBh : ∀ b : ablk3, @In ablk3 b (LB ++ LBL) → @In ablock (to_ablock b) L0),
      forall (HEAP4P : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) MP),
      forall (HEAP4 : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) M4),
      forall (GRM : ∀ x : word, m x ≠ @None byte → M4 x ≠ @None byte),
      forall (STK4 : stk psegs M4 lo (@bv_unsigned 64 sp)),
      forall (KA : MemRel.agree_out (A_infwX1.xbigA L (@bv_unsigned 64 sp) (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) S pv outp put1 W (@arr_len Z (is_window sT))) m MP),
      forall (FAB1 : @bv_unsigned 64 sp - 640 - 31 <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= @bv_unsigned 64 sp - 640),
      forall (FAB2 : InflCtx6a.fa_ofA (@bv_unsigned 64 sp) mod 32 = 0),
      forall (WMA4 : wmono psegs m M4),
      forall (WIMG : 0 < @arr_len Z (is_window sT) → AddrA.img_hi <= W),
      forall (d' : DS),
      forall (st' : PStateA),
      forall (RNG' : footprint),
      forall (m3 : mem),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FPL : ITreeAU2.fp_le RNG RNG'),
      forall (ED : d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d ([] ++ @d_blocks aptrA zt zobj d)) (m32 (@d_alloc_n aptrA zt zobj d + 1))),
      forall (HEAP3 : AHEAPa L RNG' (psa_m st') (FKBo0 F :: L0) m3),
      forall (SO3 : psa_so st' = psa_so s),
      forall (AEF3 : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m3 d'),
      forall (MI3 : mem_inv psegs m3),
      forall (RT3 : RtCellsA.rt_cellsA m3),
      forall (STK3 : stk psegs m3 lo (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (FR3 : ∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (FKBo0 F :: L0) (InflCtx6a.ca_CSP vB) a → ¬ A_hookStmt.hook_XA a → ¬ InflCtx6a.ca_S vB + 68 <= a < InflCtx6a.ca_S vB + 96 → ¬ shadow_of (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.ca_CSP vB) → A_infwUwc.eqonUA M4 m3 a),
      forall (HM3 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} m3),
      forall (FP' : InflCtx6a.IAFP vB RNG'),
      forall (FKP' : InflA_CallB.fkpA vB RNG' flagp),
      forall (HBL : @A_infwX4.hblA rc L0 F flagp),
      forall (APS : S + 7176 <= F ∨ F + 64 <= S),
      forall (FLagb : AddrA.img_hi <= flagp < 2 ^ 63),
      forall (FKF3 : InflA_CallB.fkfA vB m3 flagp),
      forall (RECB : ∀ a : Z, hfpA HA (is_head ist) hd a → 0 <= a < 2 ^ 64 ∧ ABase.in_block (FKBo0 F :: L0) a ∧ AddrA.img_hi <= a ∧ ¬ S <= a < S + 7176 ∧ ¬ MemRel.in_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] a ∧ ¬ shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) <= a < shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      let RL : bvmap 5 word := mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6' in
      forall (RLf0 : 0 <= ir_left r1),
      forall (RLo : ir_left r1 <= ir_out r1),
      forall (RoN : ir_out r1 <= InflCtx6a.ca_NO vB),
      forall (Hlft : 0 <= ir_left rU < 2 ^ 31),
      let M5 : mem := CatExec.wbytes m3 (SymEx2Expr.zw (InflCtx6a.ca_S vB + 8)) (Z_to_le_bytes 4 MEM) in
      let m2 : mem := InflA_Lv7a.lv_memEF M5 (InflCtx6a.ca_NF vB) (shadow_of (InflCtx6a.ca_NF vB)) flagp in
      forall (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
      forall (zrX : ZRet),
      forall (MSD : mstepsF Segs6a.s6a_segs RNG' (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} RL (SymEx2Expr.zw InflA_Lv5a.lv5_RU) m3 Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR ra sp gp (wz RATP_A) z5 z6 z7 s0 s1 (wz (zr_rc zrX)) z11 z12 z13 z14 z15 z16 z17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) (SymEx2Expr.zw (Z.land (@bv_unsigned 64 (PropExec.getr (InflCtx6a.ca_R0 vB) (Z_to_bv 5 1))) (-2))) m2 Segs6a.s6a_rom)),
      forall (HM5 : InflCtx6a.LMEMA vB {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |} M5),
      forall (HI : ir_in rJ0 = InflCtx6.cv_NI (InflFr6a.iaU vB) - 4),
      forall (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32),
      forall (istX : inflate_state),
      forall (EX : A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 (@None inflate_state) = (istX, zrX, hd1)),
      forall (EXs : istX = iset_mode (A_infwWDm.HB.lv_pre wh).1 MEM),
      forall (EXz : zrX = zret_of_icall (A_infwWDm.HB.lv_pre wh).2 Z_MEM_ERROR),
      forall (SQX : InflateIeq.SEQ istX (iset_mode (iset_head (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) (is_head sT)) MEM)),
      forall (EZX : zrX = zret_of_icall (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Z_MEM_ERROR),
      forall (HcI : Inflate.inflateStateCheck ist = false),
      forall (CARX : InflateCarDef.CAR (iset_mode (A_infwHWm.HB.lv_pre wh).1 MEM)),
      forall (Rti : 0 <= zs_total_in (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rto : 0 <= zs_total_out (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rad : 0 <= zs_adler (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rdt : - 2 ^ 31 <= zs_data_type (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 31),
      forall (Rcons : -4 <= zr_consumed (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR) <= @zlength Z inb),
      forall (Rolen : 0 <= @zlength Z (zr_output (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) <= out_cap),
      forall (Rbytes : @Forall Z (λ b : Z, 0 <= b < 256) (zr_output (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR))),
      forall (IBX : ZiInflHmU.ibw (iset_mode (A_infwHWm.HB.lv_pre wh).1 MEM) = ZiInflHmU.ibw ist),
      forall (h1 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 1 = ra),
      forall (h2 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 2 = sp),
      forall (h3 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 3 = gp),
      forall (h4 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 4 = wz RATP_A),
      forall (h5 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 5 = t0),
      forall (h6 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 6 = t1),
      forall (h7 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 7 = t2),
      forall (h8 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 8 = s0),
      forall (h9 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 9 = s1),
      forall (h10 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 10 = wz pv),
      forall (h11 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 11 = wz flush),
      forall (h12 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 12 = a2),
      forall (h13 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 13 = a3),
      forall (h14 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 14 = a4),
      forall (h15 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 15 = a5),
      forall (h16 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 16 = a6),
      forall (h17 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 17 = a7),
      forall (h18 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 18 = s2),
      forall (h19 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 19 = s3),
      forall (h20 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 20 = s4),
      forall (h21 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 21 = s5),
      forall (h22 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 22 = s6),
      forall (h23 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 23 = s7),
      forall (h24 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 24 = s8),
      forall (h25 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 25 = s9),
      forall (h26 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 26 = s10),
      forall (h27 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 27 = s11),
      forall (h28 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 28 = t3),
      forall (h29 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 29 = t4),
      forall (h30 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 30 = t5),
      forall (h31 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 31 = t6),
      forall (l3 : BridgeKit.OP.getr (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') 3 = getr (InflCtx6a.ca_R0 vB) 3),
      forall (l4 : BridgeKit.OP.getr (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') 4 = getr (InflCtx6a.ca_R0 vB) 4),
      forall (EZR : zr_rc zrX = Z_MEM_ERROR),
      forall (RR : 0 <= @bv_unsigned 64 ra < 2 ^ 64),
      forall (ERP : ret_pc ra = ra),
      forall (RF : 8 * (shadow_of F - 2147450880) <= F < 8 * (shadow_of F - 2147450880) + 8),
      forall (FB : 0 <= F ∧ F + 8 <= 2 ^ 64 ∧ 0 <= shadow_of F ∧ shadow_of F + 8 <= 2 ^ 64 ∧ 0 <= flagp ∧ flagp + 1 <= 2 ^ 64),
      forall (AG5 : MemRel.agree_out [(S + 8, 4)] m3 M5),
      forall (G5 : ∀ x : word, m3 x ≠ @None byte → M5 x ≠ @None byte),
      forall (AG3 : MemRel.agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M5 m2),
      forall (GR3 : ∀ x : word, M5 x ≠ @None byte → m2 x ≠ @None byte),
      forall (FL0 : m2 (wz flagp) = @Some byte (Z_to_bv 8 0)),
      forall (AG2 : MemRel.agree_out ([(S + 8, 4)] ++ [(F, 8); (shadow_of F, 8); (flagp, 1)]) m3 m2),
      forall (WM2 : wmono psegs m3 m2),
      forall (WXS : ∀ a : Z, MemRel.in_franges [(S + 8, 4)] a → S <= a < S + 7176),
      forall (Lrod5 : IbCtx6a.roda_clear M5),
      forall (Lsc5 : ISLayout.isl_scalars Segs6a.s6a_segs InflCtx6a.IA_LENFIX InflCtx6a.IA_DISTFIX M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) {| ISLayout.q_strm := InflCtx6a.ca_ZP (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp); ISLayout.q_window := InflCtx6a.ca_WB (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) |} (iset_head (iset_mode sl MEM) (InflCtx6a.ca_hd (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)))),
      forall (Llens5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + 168) 2 2 320 (@arr_get Z (is_lens (iset_mode sl MEM)))),
      forall (Lwork5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + 808) 2 2 288 (@arr_get Z (is_work (iset_mode sl MEM)))),
      forall (Lcodes5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + 1384) 4 4 1444 (@arr_get Z (is_codes (iset_mode sl MEM)))),
      forall (Lwin5 : InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ≠ 0 → MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_WB (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 1 1 (InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) (@arr_get Z (is_window (iset_mode sl MEM)))),
      forall (Lin5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_I0 vB) 1 1 (InflCtx6a.ca_NI vB) (@arr_get Z (ic_input (w_c {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lout5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_P0 (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 1 1 (ir_put rU) (@arr_get Z (ic_outbuf cl))),
      forall (Z0 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 0) 8 (InflCtx6a.ca_I0 (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + ic_next_in cl)),
      forall (Z8 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 8) 4 (ic_avail_in cl)),
      forall (Z16 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 16) 8 (ic_total_in cl)),
      forall (Z24 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 24) 8 (InflCtx6a.ca_P0 (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + ic_next_out cl)),
      forall (Z32 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 32) 4 (ic_avail_out cl)),
      forall (Z40 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 40) 8 (ic_total_out cl)),
      forall (Z48 : ∃ ma : Z, MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 48) 8 ma ∧ MsgA.msgA_ok (ic_msg cl) ma),
      forall (Z56 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 56) 8 (InflCtx6a.ca_S (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z64 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 64) 8 (InflCtx6a.ca_fa (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z72 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 72) 8 (InflCtx6a.ca_ff (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z80 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 80) 8 (InflCtx6a.ca_opq (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)))),
      forall (Z96 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 96) 8 (ic_adler cl)),
      forall (Z88 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwK.icv_lbA (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (FKBo0 F :: L0)) + 88) 4 (ic_data_type cl)),
      forall (Lfr5 : InflCtx6a.iframeA vB M5),
      forall (Lputc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 424) 8 (InflCtx6a.ca_P0 vB + ir_put (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lnextc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 496) 8 (InflCtx6a.ca_I0 vB + ir_next (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Loutc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 432) 8 (ir_out (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lretc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 288) 8 (ir_ret (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lsh5 : InflCtx6a.iashA vB M5),
      forall (Lrt5 : RtCellsA.rt_cellsA M5),
      forall (Linv5 : mem_inv Segs6a.s6a_segs M5),
      forall (Lawin5 : (0 < InflCtx6a.ca_WN vB → Callee6a.asan_win M5 (InflCtx6a.ca_WB vB) (InflCtx6a.ca_WN vB)) ∧ (0 < InflCtx6a.ca_NI vB → Callee6a.asan_win M5 (InflCtx6a.ca_I0 vB) (InflCtx6a.ca_NI vB)) ∧ (0 < InflCtx6a.ca_NO vB → Callee6a.asan_win M5 (InflCtx6a.ca_P0 vB) (InflCtx6a.ca_NO vB))),
      forall (LmapF5 : MemRel.mapped M5 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) (@bv_unsigned 64 sp - InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (LmapN5 : MemRel.mapped M5 F 64),
      forall (LmapZ5 : MemRel.mapped M5 (InflCtx6a.ca_ZP (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 112),
      forall (LmapS5 : MemRel.mapped M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 7176),
      forall (LmapP5 : MemRel.mapped M5 (InflCtx6a.ca_P0 (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) (InflCtx6a.ca_NO (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp))),
      forall (LmapW5 : InflCtx6a.ca_WN vB ≠ 0 → MemRel.mapped M5 (InflCtx6a.ca_WB vB) (InflCtx6a.ca_WN vB)),
      forall (Lmapcs5 : MemRel.mapped M5 (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) InflCtx6a.IA_CSTK),
      forall (Ss5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.ca_S (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 7176),
      forall (Sz5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) 112),
      forall (Si5 : 0 < InflCtx6a.ca_NI vB → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_I0 vB) (InflCtx6a.ca_NI vB)),
      forall (Sp5 : 0 < InflCtx6a.ca_NO vB → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_P0 vB) (InflCtx6a.ca_NO vB)),
      forall (Sw5 : 0 < InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_WB (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) (InflCtx6a.ca_WN (A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp))),
      forall (Slf5 : shz0 Segs6a.s6a_segs M5 InflCtx6a.IA_LENFIX 2048),
      forall (Sdf5 : shz0 Segs6a.s6a_segs M5 InflCtx6a.IA_DISTFIX 128),
      forall (Sor5 : shz Segs6a.s6a_segs M5 InflCtx6a.IA_ORDER 38),
      forall (Shb5 : u8ro Segs6a.s6a_segs M5 (shadow_of (InflCtx6a.ca_NF vB)) InflCtx6a.ia_hbuf_sh),
      forall (Sstk5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Lsh4 : InflCtx6a.iashA vB M4),
      forall (Sstk4 : shz0 Segs6a.s6a_segs M4 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (qa : Z),
      forall (Eqa : InflCtx6a.fa_ofA (@bv_unsigned 64 sp) = 32 * qa),
      forall (RA : 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384 < 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) + 8),
      forall (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384) = 2048),
      forall (ZC5 : shz0 psegs m2 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (OAMp : 0 < put1 → amem_rng outp put1),
      forall (WAM : 0 < @arr_len Z (is_window sT) → amem_rng W (@arr_len Z (is_window sT))),
      forall (AGP : MemRel.agree_out RGE M4 MP),
      forall (AGP' : MemRel.agree_out RGE MP M4),
      forall (RGAM : ∀ r : Z * Z, @In (Z * Z) r RGE → amem_rng r.1 r.2),
      forall (RGSH : ∀ P n : Z, amem_rng P n → 0 < n → MemRel.disj_franges RGE (shadow_of P) (Z.of_nat (nshz P n))),
      forall (AMCS : amem_rng (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Sstk4P : shz0 psegs MP (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Z4P : stk_shz0 psegs MP (@bv_unsigned 64 sp) 17152),
      forall (AMST : amem_rng (@bv_unsigned 64 sp - 17152) 17152),
      forall (Z4 : stk_shz0 psegs M4 (@bv_unsigned 64 sp) 17152),
      forall (FN3 : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m3 x ≠ @None byte),
      forall (FL3 : ∀ x : word, @bv_unsigned 64 x = flagp → m3 x ≠ @None byte),
      forall (STK5 : stk psegs M5 lo (@bv_unsigned 64 sp)),
      forall (MI2 : mem_inv psegs m2),
      forall (RT2 : RtCellsA.rt_cellsA m2),
      forall (STK2 : stk psegs m2 lo (@bv_unsigned 64 sp)),
      forall (KEEPX : FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, out_cap); (W, @arr_len Z (is_window sT)); (F, 64); (shadow_of F, 8)] L0 m' MP),
      forall (HCIr : ∀ iv : Z * Z, @In (Z * Z) iv (@AMalloc_iface.aci rc AI) → 0 <= iv.1 ∧ iv.2 <= ABase.AIMG_HI),
      forall (OBJ : ∀ a : Z, S <= a < S + 7176 ∨ pv <= a < pv + 112 ∨ outp <= a < outp + out_cap ∨ W <= a < W + @arr_len Z (is_window sT) ∨ A_hookStmt.hook_XA a → infXA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv ist outp out_cap hp x'.2 a),
      forall (AF0 : 0 <= ABase.al_fake L ∧ ABase.al_fake L + 36864 <= 2 ^ 64),
      forall (ESL : sl = iset_length (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Lh),
      forall (ECL : cl = InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0))),
      forall (EZc : zrX = zret_of_icall (InflCallC.cunpad cl) Z_MEM_ERROR),
      forall (wf : iw),
      forall (rcf : Z),
      forall (EF : InflA_CallG.finA vB InflateArms.SLeave wJ = (wf, rcf)),
      forall (Ni : 0 <= ic_next_in cl),
      forall (Ai : 0 <= ic_avail_in cl),
      forall (NAi : ic_next_in cl + ic_avail_in cl = @zlength Z inb + 4),
      forall (No : 0 <= ic_next_out cl),
      forall (Ao : 0 <= ic_avail_out cl),
      forall (NAo : ic_next_out cl + ic_avail_out cl = out_cap),
      forall (NPut : ic_next_out cl = ir_put (w_r wf)),
      forall (ERW : w_r wf = w_r wJ),
      forall (EOB : ic_outbuf cl = ic_outbuf (w_c wJ)),
      forall (EIN : ic_input cl = ic_input (w_c wJ)),
      forall (EMS : ic_msg cl = ic_msg (w_c wJ)),
      forall (EWC : w_c wf = cl),
      forall (MV : zs_msg (zr_strm zrX) = MSG_NULL ∨ 10 <= zs_msg (zr_strm zrX) <= 27),
      forall (Cd : InflateCarDef.CAR (iset_mode (Infl6B.sR sJ0 rJ0) MEM)),
      forall (CIJ : InflateInv.CINV (InflCtx6a.ca_NI vB) (InflCtx6a.ca_NO vB) (InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0))),
      forall (CART2 : InflateCarDef.CAR (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM)),
      forall (SBJ : is_self_blk sl = is_self_blk sT),
      forall (WBJ : is_window_blk sl = is_window_blk sT),
      forall (LNJ : @arr_len Z (is_window sl) = @arr_len Z (is_window sT)),
      forall (SQ2 : InflateIeq.SEQ istX (iset_head (iset_mode sl MEM) (is_head sT))),
      forall (APB : ∀ P n : Z, (∃ b : ablock, @In ablock b L0 ∧ ABase.ab_addr b <= P ∧ P + n <= ABase.ab_addr b + ABase.ab_size b) → (P + n <= F ∨ F + 64 <= P) ∧ (P + n <= flagp ∨ flagp + 1 <= P)),
      forall (TB : ∀ b : ablk3, @In ablk3 b (LB ++ LBL) → @In ablock (to_ablock b) L0),
      forall (APP : (pv + 112 <= F ∨ F + 64 <= pv) ∧ (pv + 112 <= flagp ∨ flagp + 1 <= pv)),
      forall (APS2 : (S + 7176 <= F ∨ F + 64 <= S) ∧ (S + 7176 <= flagp ∨ flagp + 1 <= S)),
      forall (APO : 0 < out_cap → (outp + out_cap <= F ∨ F + 64 <= outp) ∧ (outp + out_cap <= flagp ∨ flagp + 1 <= outp)),
      forall (F47 : 0 <= F ∧ F + 64 <= 2 ^ 47),
      forall (DZ : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] pv 112),
      forall (DS : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] S 7176),
      forall (PV0' : 0 < pv),
      forall (PV64 : pv + 2 ^ 8 <= 2 ^ 64),
      forall (WM5 : wmono psegs M5 m2),
      forall (WRZ : wr_at psegs m2 pv 112),
      forall (Rti' : 0 <= ic_total_in cl < 2 ^ 64),
      forall (Rto' : 0 <= ic_total_out cl < 2 ^ 64),
      forall (Rad' : 0 <= ic_adler cl < 2 ^ 64),
      forall (Rdt' : - 2 ^ 31 <= ic_data_type cl < 2 ^ 31),
      forall (MV' : ic_msg cl = MSG_NULL ∨ 10 <= ic_msg cl <= 27),
      forall (ZS2 : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m2 pv S {| CkZAgree.ZI.zs_total_in := ic_total_in cl; CkZAgree.ZI.zs_total_out := ic_total_out cl; CkZAgree.ZI.zs_adler := ic_adler cl; CkZAgree.ZI.zs_data_type := ic_data_type cl; CkZAgree.ZI.zs_msg := ic_msg cl |}),
      forall (CUR2 : zi_cursorsA m2 pv (inp - 4 + ic_next_in cl) (ic_avail_in cl) (outp + ic_next_out cl) (ic_avail_out cl)),
      forall (APs : ZiRepA.isk_apartA pv S W sT),
      forall (SHPz : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] (shadow_of pv) (Z.of_nat (nshz pv 112))),
      forall (S8 : S mod 8 = 0),
      forall (SHSz : MemRel.disj_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] (shadow_of S) (Z.of_nat (nshz S 7176))),
      ∃ (t7 t8 t9 a1 a0 a8 a9 a10 a11 a12 t10 t11 t12 t13 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m'0 : mem) (nb : list (N * (aptrA * Z))) (NL : list ablk3), @PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR ra sp gp (wz RATP_A) z5 z6 z7 s0 s1 (wz (zr_rc zrX)) z11 z12 z13 z14 z15 z16 z17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) (SymEx2Expr.zw (Z.land (@bv_unsigned 64 (getr (InflCtx6a.ca_R0 vB) 1)) (-2))) m2 Segs6a.s6a_rom = MS (mkR ra sp gp (wz RATP_A) t7 t8 t9 s0 s1 (wz (zr_rc zrX)) a1 a0 a8 a9 a10 a11 a12 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t10 t11 t12 t13) FR' (ret_pc ra) fc' (@None word) m'0 (seg_rom psegs) ∧ frm0 fc' ∧ d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d (nb ++ @d_blocks aptrA zt zobj d)) (@d_alloc_n aptrA zt zobj d') ∧ @d_alloc_n aptrA zt zobj d <= @d_alloc_n aptrA zt zobj d' <= @d_alloc_n aptrA zt zobj d + 1 ∧ (∀ b : N, @In N b (@map (N * (aptrA * Z)) N (@fst N (aptrA * Z)) nb) → @d_alloc_n aptrA zt zobj d <= Z.of_N b < @d_alloc_n aptrA zt zobj d') ∧ @List.NoDup N (@map (N * (aptrA * Z)) N (@fst N (aptrA * Z)) nb) ∧ LibRepA.lbl_relA nb NL ∧ AHEAPa L RNG' (psa_m st') (@map ablk3 ablock to_ablock (LB ++ NL ++ LBL) ++ FK) m'0 ∧ psa_so st' = psa_so s ∧ @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m'0 d' ∧ mem_inv psegs m'0 ∧ RtCellsA.rt_cellsA m'0 ∧ stk psegs m'0 lo (@bv_unsigned 64 sp) ∧ stk_shz0 psegs m'0 (@bv_unsigned 64 sp) INFW_STACK_A ∧ (∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (@map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) (@bv_unsigned 64 sp) a → ¬ infXA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv ist outp out_cap hp hd1 a → m'0 (wa a) = m (wa a) ∧ (wview psegs m (wa a) ≠ @None byte → wview psegs m'0 (wa a) ≠ @None byte)) ∧ - 2 ^ 31 <= zr_rc zrX < 2 ^ 31 ∧ @Permutation N (@map (N * (aptrA * Z)) N (@fst N (aptrA * Z)) nb ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA istX) ∧ ZiRepA.srep_infA m'0 (LibRepA.bmapA (nb ++ @d_blocks aptrA zt zobj d) (NL ++ LBL)) HA pv (zr_strm zrX) istX ∧ zi_cursorsA m'0 pv (inp + zr_consumed zrX) (@zlength Z inb - zr_consumed zrX) (outp + @zlength Z (zr_output zrX)) (out_cap - @zlength Z (zr_output zrX)) ∧ (∃ junk' : list byte, rw_cells psegs m'0 outp [CB (@length Z (zr_output zrX)) (Stdio.to_bytes (zr_output zrX)); CB (Z.to_nat (out_cap - @zlength Z (zr_output zrX))) junk']) ∧ -4 <= zr_consumed zrX <= @zlength Z inb ∧ @zlength Z (zr_output zrX) <= out_cap ∧ @Forall Z (λ b : Z, 0 <= b < 256) (zr_output zrX) ∧ (hp ≠ 0 → hrepA m'0 HA (is_head ist) hd1) ∧ InflateCarDef.CAR istX ∧ is_head istX = is_head ist ∧ ZtSyncA.bufs_keptA hd hd1.
  Proof.
    intros L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo L0 SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT RGE HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW flagp RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH v vB CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 r1 wJ ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ sl EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 put1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU cl rU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi wp GRG Esz' wh hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP MP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB1 FAB2 WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 HM3 FP' FKP' HBL APS FLagb FKF3 RECB RL RLf0 RLo RoN Hlft M5 m2 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 zrX MSD HM5 HI HO istX EX EXs EXz SQX EZX HcI CARX Rti Rto Rad Rdt Rcons Rolen Rbytes IBX h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 l3 l4 EZR RR ERP RF FB AG5 G5 AG3 GR3 FL0 AG2 WM2 WXS Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lsh5 Lrt5 Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5 Ss5 Sz5 Si5 Sp5 Sw5 Slf5 Sdf5 Sor5 Shb5 Sstk5 Lsh4 Sstk4 qa Eqa RA E2048 ZC5 OAMp WAM AGP AGP' RGAM RGSH AMCS Sstk4P Z4P AMST Z4 FN3 FL3 STK5 MI2 RT2 STK2 KEEPX HCIr OBJ AF0 ESL ECL EZc wf rcf EF Ni Ai NAi No Ao NAo NPut ERW EOB EIN EMS EWC MV Cd CIJ CART2 SBJ WBJ LNJ SQ2 APB TB APP APS2 APO F47 DZ DS PV0' PV64 WM5 WRZ Rti' Rto' Rad' Rdt' MV' ZS2 CUR2 APs SHPz S8 SHSz.
        exists z5, z6, z7, z11, z12, z13, z14, z15, z16, z17, z28, z29, z30, z31, FR, fc, m2, [], [].
        split.
        { replace (getr (InflCtx6a.ca_R0 vB) 1) with ra by (symmetry; exact h1).
          rewrite (InflA_Lv7a.land_m2_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE), ERP.
          change (SymEx2Expr.zw (bv_unsigned ra)) with (Z_to_bv 64 (bv_unsigned ra)). rewrite Z_to_bv_bv_unsigned. reflexivity. }
        split; [exact FRM0|].
        split; [rewrite ED; destruct d; reflexivity|].
        split; [rewrite ED; cbn [d_alloc_n sd_alloc_n sd_blocks]; rewrite m32_smallW by (clear - AN0 AN1; lia);
                clear - AN0 AN1; lia|].   (*       pruned as l.1142 (5.3 s u in the full context) *)
        split; [intros b []|].
        split; [constructor|].
        split; [cbn; exact I|].
        split.
        { cbn [app]. exact (A_infwWX.wx_heapD AI FSH FREL L RNG' (psa_m st') L0 m3 M5 m2 F flagp S HEAP3 AG5 G5 BS
                              (proj1 AF0) (proj2 AF0) (fun a Ha => proj1 (APART a Ha)) AG3 GR3 eq_refl FL0). }
        split; [exact SO3|].
        split.
        { apply (A_uwhookA.aef_cells_eqonU m3 m2 d' AEF3). intros a Ha. unfold A_uwhookA.eqonU.
          split; [| exact (WM2 (Mem.wa a))].
          apply AG2. rewrite Mem.wa_unsigned by (clear - Ha; lia). cbn [app MemRel.in_franges].
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FBK.
          clear - Ha SIMG FBK RF FLagb. lia. }
        split; [exact MI2|]. split; [exact RT2|]. split; [exact STK2|].
        split.
        { unfold INFW_STACK_A. change (768 + 16384) with 17152.
          exact (A_infwWX.wx_stz (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) L0 L M4 m3 m2 (bv_unsigned sp)
                   lo F flagp S [(S + 8, 4)] Z4 XL FG ATL HML LOSP' FBK FLB SAM FR3 AG2 WXS ZC5). }
        split.
        { (* the frame (as case G), the MEM store at S + 8 made on the patched memory too *)
          intros a Ha Hcl Hx. rewrite HDx in Hx.
          pose proof (ZiHdKept.hrel_short hd (snd x') HREL (InflHdFrA.hshort_of_hrepA6 M4 hp hb (snd x') HRP)) as KEPT.
          set (m3p := A_infwHJRp.patchA hp hb (snd x') m' m3).
          set (M5p := CatExec.wbytes m3p (SymEx2Expr.zw (InflCtx6a.ca_S vB + 8)) (Z_to_le_bytes 4 MEM)).
          set (m2p := InflA_Lv7a.lv_memEF M5p F (shadow_of F) flagp).
          assert (AG5P : MemRel.agree_out [(S + 8, 4)] m3p M5p).
          { unfold M5p. change (InflCtx6a.ca_S vB) with S.
            apply MemRel.agree_out_wbytes; [apply MemRel.agree_out_refl | clear - SIMG; lia
                                            | rewrite Mem.length_Z_to_le_bytes; clear - S47; lia |].
            rewrite Mem.length_Z_to_le_bytes. intros x Hx'. cbn [MemRel.in_franges]. left. cbn in Hx'. clear - Hx'; lia. }
          assert (G5P : forall x, m3p x <> None -> M5p x <> None)
            by (intros x H; unfold M5p; apply StoreOk.wbytes_grows; exact H).
          pose proof (A_infwX1.lv_memEF_agree M5p F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                        ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3P.
          pose proof (A_infwX1.lv_memEF_grows M5p F (shadow_of F) flagp) as GR3P.
          change (InflA_Lv7a.lv_memEF M5p F (shadow_of F) flagp) with m2p in AG3P, GR3P.
          assert (AG2P : MemRel.agree_out ([(S + 8, 4)] ++ [(F, 8); (shadow_of F, 8); (flagp, 1)]) m3p m2p).
          { apply (MemRel.agree_out_trans _ m3p M5p m2p).
            - apply (MemRel.agree_out_weaken _ _ m3p M5p AG5P). intros x Hx'. cbn [app MemRel.in_franges] in Hx' |- *.
              clear - Hx'; lia.
            - apply (MemRel.agree_out_weaken _ _ M5p m2p AG3P). intros x Hx'. cbn [app MemRel.in_franges] in Hx' |- *.
              clear - Hx'; lia. }
          assert (WM2P : wmono psegs m3p m2p)
            by exact (ShadowKitA.wmono_grow psegs m3p m2p (fun x H => GR3P x (G5P x H))).
          assert (WMAP : wmono psegs m MP) by exact (ShadowKitA.wmono_grow psegs m MP (fun x H => GR4P x (GR x H))).
          assert (AG5m : MemRel.agree_out RGE M5 M5p).
          { intros x Hx'. unfold M5p, M5. apply A_infwHX2.wbytes_pt. unfold m3p. apply A_infwHX2.patchA_off.
            intros B. exact (Hx' (SUBR _ B)). }
          assert (ZC5P : shz0 psegs m2p (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
          { apply (ShadowE1.shz0_agree psegs _ M5p m2p _ _ AG3P);
              [| exact (ShadowE1.shz0_agree psegs _ M5 M5p _ _ AG5m (RGSH _ _ AMCS ltac:(clear; lia)) Sstk5)].
            intros y Hy D. rewrite E2048 in Hy. cbn [MemRel.in_franges] in D.
            unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
              OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FBK, FLB.
            clear - Hy D RA RF FBK FLB FAT ATL LOSP' FAB1 SPH ALo. lia. }
          destruct (A_infwWX.wx_frame (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) L0 L m m' MP m3p m2p _
                      (bv_unsigned sp) lo F flagp S pv outp out_cap put1 W (arr_len (is_window sT)) [(S + 8, 4)] KA KP
                      KEEPX WMAP STZ Z4P XL FG ATL HML LOSP' FBK FLB HBL HCIr SAM PAM (fun H => proj1 (OPOS H)) WAM PU OBJ
                      (fun a0 Ha0 Hc0 H10 H20 H30 =>
                         A_infwHWr.eqon_patchW M4 m3 m' hp hb (snd x') a0 Ha0 (FR3 a0 Ha0 Hc0 H10 H20 H30))
                      AG2P WXS WM2P ZC5P a Ha Hcl Hx) as (E1 & E2).
          assert (NR : ~ InflHdSA.hfpA6 hp hb (snd x') (bv_unsigned (Mem.wa a))).
          { rewrite (Mem.wa_unsigned a Ha). intros B. apply Hx. unfold infXA. right; right; right; left.
            split; [exact HP0 | exact (A_infwHX2.hfpA6_dslA HA (is_head ist) hp hb hd (snd x') a HAT HBOF KEPT B)]. }
          assert (E3 : m2 (Mem.wa a) = m2p (Mem.wa a))
            by exact (A_infwHX2.lv_memEF_pt M5 M5p F (shadow_of F) flagp (Mem.wa a)
                        (A_infwHX2.wbytes_pt (Z_to_le_bytes 4 MEM) m3 m3p (SymEx2Expr.zw (InflCtx6a.ca_S vB + 8)) (Mem.wa a)
                           (eq_sym (A_infwHX2.patchA_off hp hb (snd x') m' m3 _ NR)))).
          split; [rewrite E3; exact E1|]. rewrite (A_infwHWr.wview_ptW _ _ _ E3). exact E2. }
        split; [rewrite EZR; unfold Z_MEM_ERROR; lia|].
        split; [rewrite EXs; pose proof (f_equal (fun t => fst (fst t)) IBX) as EB1; pose proof (f_equal (fun t => snd (fst t)) IBX) as EB2;
                unfold ZiInflHmU.ibw in EB1, EB2; cbn [fst snd] in EB1, EB2; cbn [map app]; unfold LibRepA.inf_blksA; rewrite EB1, EB2; apply Permutation_refl|].
        (* 6. srep at the return: the twin is the machine's MEM state, no window *)
        { exact (hwj_cutD4 L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi wp GRG Esz' wh hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB1 FAB2 WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 HM3 FP' FKP' HBL APS FLagb FKF3 RECB RLf0 RLo RoN Hlft z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 zrX MSD HM5 HI HO istX EX EXs EXz SQX EZX HcI CARX Rti Rto Rad Rdt Rcons Rolen Rbytes IBX h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 l3 l4 EZR RR ERP RF FB AG5 G5 AG3 GR3 FL0 AG2 WM2 WXS Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lsh5 Lrt5 Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5 Ss5 Sz5 Si5 Sp5 Sw5 Slf5 Sdf5 Sor5 Shb5 Sstk5 Lsh4 Sstk4 qa Eqa RA E2048 ZC5 OAMp WAM AGP AGP' RGAM RGSH AMCS Sstk4P Z4P AMST Z4 FN3 FL3 STK5 MI2 RT2 STK2 KEEPX HCIr OBJ AF0 ESL ECL EZc wf rcf EF Ni Ai NAi No Ao NAo NPut ERW EOB EIN EMS EWC MV Cd CIJ CART2 SBJ WBJ LNJ SQ2 APB TB APP APS2 APO F47 DZ DS PV0' PV64 WM5 WRZ Rti' Rto' Rad' Rdt' MV' ZS2 CUR2 APs SHPz S8 SHSz). }
  Qed.

  (**               (    (4), proof only): the part of inflate_HW_A from cut point 4 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hwj_cutD2 :
      forall (L : ABase.alayout),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (LB LBL : list ablk3),
      forall (FK : list ablock),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo pv flush inp outp out_cap hp : Z),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      forall (hd : gz_header),
      forall (junk : list byte),
      forall (PRE : @A_irwStmt.zi_hook_preA rc AI RESV L RNG d s LB LBL FK m ra sp (wz RATP_A) fc lo INFW_STACK_A),
      forall (SPL : @bv_unsigned 64 sp < 2 ^ 47),
      forall (TR1 : @In (list Z) [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L)),
      forall (TR2 : @In (list Z) [ABase.AMALLOC_PC] (ABase.al_U L)),
      forall (UAR : uar_on psegs m),
      forall (SHBo : shbase_ok psegs m),
      let L0 : list ablock := @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK in
      forall (SMF : FrameOccA.sm_free L L0 0),
      forall (AFK : AFake_iface.afake_rng L RNG),
      forall (FKA : @ABase.ablk rc (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
      forall (SREP : ZiRepA.srep_infA m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z ist),
      forall (PV8 : pv mod 8 = 0),
      forall (PVB : in_blocksA (LB ++ LBL) pv 112),
      forall (ZAP : A_irwStmt.zi_apartA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist lo sp),
      forall (ZFP : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist),
      forall (CARi : InflateCarDef.CAR ist),
      forall (CUR : zi_cursorsA m pv inp (@zlength Z inb) outp out_cap),
      forall (INB : bytes_at psegs m inp (Stdio.to_bytes inb)),
      forall (INBB : @Forall Z (λ b : Z, 0 <= b < 256) inb),
      forall (INL : @zlength Z inb + 4 < 2 ^ 31),
      forall (PAD : bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0])),
      forall (IMGI : AddrA.img_hi <= inp - 4),
      forall (AMI : amem_rng (inp - 4) (@zlength Z inb + 4)),
      forall (INBK : in_blocksA (LB ++ LBL) (inp - 4) (@zlength Z inb + 4)),
      forall (INAP : inp + @zlength Z inb <= lo ∨ @bv_unsigned 64 sp <= inp - 4),
      forall (INSL : A_irwStmt.slice_okIA RNG m (inp - 4) (@zlength Z inb + 4)),
      forall (INDJ : ∀ a : Z, inp - 4 <= a < inp + @zlength Z inb → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a),
      forall (OUTC : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk]),
      forall (OCAP : 0 <= out_cap < 2 ^ 31),
      forall (OUT0 : 0 < outp),
      forall (OIMG : AddrA.img_hi <= outp),
      forall (OAP : outp + out_cap <= lo ∨ @bv_unsigned 64 sp <= outp),
      forall (ORNG : rng RNG outp out_cap),
      forall (OAM : amem_rng outp out_cap),
      forall (OPOS : 0 < out_cap → amem_rng outp out_cap ∧ in_blocksA (LB ++ LBL) outp out_cap ∧ A_irwStmt.slice_okIA RNG m outp out_cap),
      forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb ∧ (hp ≠ 0 → ¬ hfpA HA (is_head ist) hd a) ∧ ¬ A_hookStmt.hook_XA a),
      forall (ODJ0 : out_cap = 0 → ¬ pv < outp < pv + 112 ∧ ¬ inp - 4 < outp < inp + @zlength Z inb ∧ ¬ ∃ (b : N) (blk : ablk3), @In N b (LibRepA.inf_blksA ist) ∧ LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL b = @Some ablk3 blk ∧ ab3_addr blk < outp < ab3_addr blk + ab3_size blk),
      forall (FLR : Z_NO_FLUSH <= flush <= Z_TREES),
      forall (HAT : HA (is_head ist) = @Some Z hp),
      forall (HREP : hp ≠ 0 → hrepA m HA (is_head ist) hd),
      forall (HFIT : is_head ist ≠ 0 → hfitA hd),
      let RGE : list (Z * Z) := ZtRepA.head_rangesA HA (is_head ist, hd) in
      forall (HRNG : is_head ist ≠ 0 → ∀ r : Z * Z, @In (Z * Z) r RGE → in_blocksA (LB ++ LBL) r.1 r.2 ∧ amem_rng r.1 r.2 ∧ AddrA.img_hi <= r.1 ∧ (r.1 + r.2 <= lo ∨ @bv_unsigned 64 sp <= r.1) ∧ A_irwStmt.slice_okIA RNG m r.1 r.2),
      forall (HAPT : is_head ist ≠ 0 → ZtRepA.ranges_apartA RGE),
      forall (HDJ : is_head ist ≠ 0 → ∀ a : Z, hfpA HA (is_head ist) hd a → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb),
      forall (TLF : shz0 psegs m INF_LENFIX_A 2048),
      forall (TDF : shz0 psegs m INF_DISTFIX_A 128),
      forall (TOR : shz psegs m INF_ORDER_A 38),
      forall (TCK : Ck6aStmt.ck_tabs_shz0 m),
      forall (TLB : shz psegs m AddrA.d_inflate_table__lbase 62),
      forall (TLE : shz psegs m AddrA.d_inflate_table__lext 62),
      forall (TDB : shz0 psegs m AddrA.d_inflate_table__dbase 64),
      forall (TDE : shz0 psegs m AddrA.d_inflate_table__dext 64),
      forall (HP0 : nzW hp),
      forall (sz : Z),
      forall (EASKi : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (sT : inflate_state),
      forall (SQP : ZiSeqR.SEQr ist sT),
      forall (S W : Z),
      forall (SAt : ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z sT S W hp),
      forall (SQ : InflateIeq.SEQ ist sT),
      forall (ZS : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m pv S z),
      forall (GA : ZRepA.gzh_addrA HA (is_head sT) hp),
      forall (EhT : is_head sT = is_head ist),
      forall (HAT0 : head_atA HA ist hp),
      forall (HI0 : nzW (is_head ist)),
      forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
      forall (N4' : @zlength Z (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
      forall (NSY : is_mode ist ≠ SYNC),
      forall (EASK : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2),
      forall (ZEQ : InflateIeqApi.zret_dteq (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2),
      forall (SQR : InflateIeq.SEQ (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1),
      forall (EDT : zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2) = zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2)),
      forall (EASKT : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (EHP : HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush = (let '(s', z, a) := HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush in (iset_head s' 0, z, a))),
      forall (EASKJ : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (RGT : ZiRepA.isk_rangesA sT),
      forall (CART : InflateCarDef.CAR sT),
      forall (CART0 : InflateCarDef.CAR (iset_head sT 0)),
      forall (HEAP : AHEAPa L RNG (psa_m s) L0 m),
      forall (MI : mem_inv psegs m),
      forall (RT : RtCellsA.rt_cellsA m),
      forall (STK : stk psegs m lo (@bv_unsigned 64 sp)),
      forall (ATL : @ATOP rc + 4096 <= lo),
      forall (HML : HIGHMEM_LO <= lo),
      forall (LOSP : lo + (768 + 16384) <= @bv_unsigned 64 sp),
      forall (SPT : @bv_unsigned 64 sp <= ABase.al_top L),
      forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
      forall (STZ : stk_shz0 psegs m (@bv_unsigned 64 sp) 17152),
      forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (RLO : rng RNG lo (ABase.al_top L - lo)),
      forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
      forall (PVA : pv + 112 <= @ATOP rc),
      forall (AHI : @ATOP rc <= 140737479966720),
      forall (PV0 : 0 < pv),
      forall (UPV : @bv_unsigned 64 (wz pv) < 2 ^ 63),
      forall (UFL : @bv_unsigned 64 (wz flush) <= 6),
      forall (ILO : AddrA.img_hi <= lo),
      forall (m' : mem),
      forall (F : Z),
      forall (R : bvmap 5 word),
      forall (HRF : RegsFull.rfull R),
      forall (R1 : PropExec.getr R 1 = SymEx2Expr.zw InflA_En1a.en_SMRET),
      forall (R2 : PropExec.getr R 2 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R8 : PropExec.getr R 8 = SymEx2Expr.zw (@bv_unsigned 64 sp)),
      forall (R9 : PropExec.getr R 9 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R10 : PropExec.getr R 10 = SymEx2Expr.zw F),
      forall (R18 : PropExec.getr R 18 = wz pv),
      forall (R21 : PropExec.getr R 22 = wz flush),
      forall (R25 : PropExec.getr R 21 = SymEx2Expr.zw SHB),
      forall (R3 : PropExec.getr R 3 = gp),
      forall (R4 : PropExec.getr R 4 = wz RATP_A),
      forall (Csv : ∀ r o : Z, @In (Z * Z) (r, o) InflCtx6a.ia_saved → MemRel.cell Segs6a.s6a_segs m' (@bv_unsigned 64 sp - InflCtx6a.IA_SAVE + o) 8 (@bv_unsigned 64 (PropExec.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r)))),
      forall (AG : MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m'),
      forall (GR : ∀ x : word, m x ≠ @None byte → m' x ≠ @None byte),
      forall (MI' : mem_inv psegs m'),
      forall (RT' : RtCellsA.rt_cellsA m'),
      forall (STK' : stk psegs m' lo (@bv_unsigned 64 sp)),
      forall (STZ' : stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK),
      forall (F0 : 0 < F),
      forall (F64 : F mod 64 = 0),
      forall (FBK : @ABase.ablk rc F (F + 64)),
      forall (FLO : ABase.al_fake L <= F),
      forall (FHI : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (HEAP' : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m'),
      forall (SHZ : shz0 psegs m' F 64),
      forall (SHW : ShadowWrA.shw psegs m' F 64),
      let flagp : Z := AFake_iface.fflag L 0 F in
      forall (RWF : ∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz flagp)]),
      forall (KP : FrameA.fk_keep L0 m m'),
      forall (FOK : @A_infwEntry.infw_fkokA rc L F),
      forall (EN : ∀ (m' : mem) (F : Z), MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m' → FrameA.fk_keep L0 m m' → (∀ x : word, m x ≠ @None byte → m' x ≠ @None byte) → mem_inv psegs m' → RtCellsA.rt_cellsA m' → stk psegs m' lo (@bv_unsigned 64 sp) → stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK → @A_infwEntry.infw_fkokA rc L F → AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m' → shz0 psegs m' F 64 → ShadowWrA.shw psegs m' F 64 → (∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]) → ∃ hb : InflHdSA.hbufsA, A_infwHWE.hb_ofA HA (is_head ist) hd hb ∧ InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd ∧ ZiHdKept.hfit hd ∧ InflHdSA.hrepA6 m' hp hb hd ∧ InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG ∧ InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m' ∧ InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) ∧ HEAD <= is_mode sT <= MEM ∧ InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG (AFake_iface.fflag L 0 F) ∧ (∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 (AFake_iface.fflag L 0 F) ∧ Ck6aStmt.ck_tabs_shz0 M2) ∧ @arr_len Z (is_window sT) <= 2 ^ 15 ∧ (0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))) ∧ (∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n) ∧ (outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp) ∧ InflateInvC.UIc (iset_head sT 0) ∧ InflateInvW.WCL (iset_head sT 0) ∧ ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      forall (hb : InflHdSA.hbufsA),
      forall (HBOF : A_infwHWE.hb_ofA HA (is_head ist) hd hb),
      forall (HCX : InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd),
      forall (HFT : ZiHdKept.hfit hd),
      forall (HR6 : InflHdSA.hrepA6 m' hp hb hd),
      forall (C : InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)),
      forall (FP : InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG),
      forall (HM : InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m'),
      forall (HX : InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (Hmode : HEAD <= is_mode sT <= MEM),
      forall (FKP : InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG flagp),
      forall (KEEP : ∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 flagp ∧ Ck6aStmt.ck_tabs_shz0 M2),
      forall (W15 : @arr_len Z (is_window sT) <= 2 ^ 15),
      forall (WSW : 0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))),
      forall (WSO : ∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n),
      forall (HPC : outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp),
      forall (UIs : InflateInvC.UIc (iset_head sT 0)),
      forall (WCLs : InflateInvW.WCL (iset_head sT 0)),
      forall (WSH : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      let v : InflCtx6a.icvA := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp in
      let vB : InflCtx6a.icvA := A_infwK.icv_lbA v (FKBo0 F :: L0) in
      forall (CM : InflA_CallH.callmA vB (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} [0; 0; 0; 0]),
      forall (rhF8 : ABase.al_fake L mod 8 = 0),
      forall (rhBKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (rhBKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (rhIV : ZiRepA.isk_invA sT S W pv),
      forall (rhH0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (rhSZ : stk_shz0 Segs6a.s6a_segs m' (InflCtx6a.ca_CSP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) InflCtx6a.IA_CSTK),
      forall (rhHPm : @A_infwHPA.HPI rc AI vB RNG m'),
      forall (rhPUT : 0 <= ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))),
      forall (rhHFB : @Forall (Z * Z) (λ iv : Z * Z, A_infwHPA.inblkI (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) iv.1 (iv.2 - iv.1)) (A_infwHPA.hfp_ivlsA hp hb hd)),
      forall (rhHPK : InflA_CallAh.hpkAH vB (@A_infwHPA.HPI rc AI) hb RNG m' hd (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))))),
      forall (sJ0 : inflate_state),
      forall (cJ0 : icall),
      forall (rJ0 : iregs),
      let r1 : iregs := InflCallC.rpad rJ0 in
      let wJ : iw := {| w_s := sJ0; w_c := InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0); w_r := r1 |} in
      forall (ELU : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sJ0; w_c := cJ0; w_r := rJ0 |})),
      forall (ELJ : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, wJ)),
      forall (Esz : sz = mul32 (shl32 1 (is_wbits sJ0)) 1),
      forall (EDEN : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = (iset_mode (Infl6B.sR sJ0 rJ0) MEM, zret_of_icall (Infl6B.cR cJ0 rJ0) Z_MEM_ERROR)),
      forall (EGRT : ∀ (b : Prog.blk) (g0 : Z → Z), (HarnessFacts.inflate_p ivar_16 (@Some (Prog.blk * (Z → Z)) (b, g0)) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = HarnessFacts.leave_tail (InflCtx6a.ca_flush vB) (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR sJ0 rJ0) b g0) (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ic_next_out (Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0)))) (Infl6B.cR cJ0 rJ0) rJ0),
      forall (LRJ : InflateInv.LRNGq (InflCtx6a.ca_NI vB) (InflCtx6a.ca_NO vB) (InflCtx6a.ca_WN vB) (InflCtx6a.ca_TOT0 vB) wJ),
      forall (SIJ : InflateInv.sinv sJ0),
      forall (x' : InflateHead.hw),
      forall (EQH : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) hp, hd) = (InflateArms.SLeave, x')),
      forall (Lh : Z),
      forall (EWL : InflatePHead.whd x'.1 0 = InflateHmBridge.wl wJ Lh),
      forall (HLen : Lh = is_length sJ0 ∨ InflateHmBridge.live_mode (is_mode sJ0) = false ∧ 0 <= Lh < 2 ^ 32),
      forall (HLXJ : InflCtx6a.LXA vB (InflatePHead.whd x'.1 0)),
      forall (HLSJ : InflCtx6a.same_blocksA (w_s (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) (w_s (InflatePHead.whd x'.1 0))),
      let sl : inflate_state := InflA_CallG.slA (InflatePHead.whd x'.1 0) in
      forall (EWBJ : is_window_blk sl = @None Prog.blk),
      forall (HWB : W = 0),
      forall (HWN : @arr_len Z (is_window sT) = 0),
      forall (EWS : is_wsize sl = 0),
      forall (EWH : is_whave sl = 0),
      forall (EWX : is_wnext sl = 0),
      forall (EWL0 : @arr_len Z (is_window sl) = 0),
      forall (W815 : 8 <= is_wbits sl <= 15),
      forall (WDWJ : InflateIeq.WDW sl),
      forall (CP1 : 0 <= ir_out r1 - ir_left r1 < 2 ^ 31),
      let put1 : Z := ir_put r1 in
      forall (CP2 : ir_out r1 - ir_left r1 <= put1),
      forall (CP3 : 0 <= put1 <= out_cap),
      forall (n0 rt : Z),
      forall (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word),
      forall (M4 : mem),
      forall (MSU : mstepsF Segs6a.s6a_segs RNG (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} R (SymEx2Expr.zw InflA_En1a.en_SMRET) m' Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR (SymEx2Expr.zw InflA_Lv5a.lv5_RU) (SymEx2Expr.zw (InflCtx6a.ca_CSP vB)) (PropExec.getr (InflCtx6a.ca_R0 vB) 3) (PropExec.getr (InflCtx6a.ca_R0 vB) 4) y5 y6 y7 (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) (SymEx2Expr.zw (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (InflCtx6a.ca_P0 vB + put1)) (SymEx2Expr.zw (ir_out r1 - ir_left r1)) y13 y14 y15 y16 y17 (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) y28 y29 y30 y31) (SymEx2Expr.zw AddrA.f_updatewindow) M4 Segs6a.s6a_rom)),
      let cl : icall := InflA_CallG.clA vB (InflatePHead.whd x'.1 0) in
      let rU : iregs := irset_ret (irset_next r1 n0) rt in
      forall (HM4 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} M4),
      forall (BK4 : ∀ x : word, ¬ InflA_CallAh.bodyXAH vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M4 x = m' x),
      forall (GR4 : ∀ x : word, m' x ≠ @None byte → M4 x ≠ @None byte),
      forall (FKF4 : InflA_CallB.fkfA vB M4 flagp),
      forall (CKT4 : Ck6aStmt.ck_tabs_shz0 M4),
      forall (BK04 : ∀ x : word, ¬ InflA_CallAh.bodyXAH0 vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → InflCtx6a.scr_keepA vB (@bv_unsigned 64 x) → M4 x = m' x),
      forall (HHD : is_head (w_s x'.1) = InflCtx6a.ca_hd vB),
      forall (HRP : InflHdSA.hrepA6 M4 (InflCtx6a.ca_hd vB) hb x'.2),
      forall (HREL : ZiHdKept.hrel hd x'.2),
      forall (EW1h : InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) (is_head sT)),
      forall (ELUs : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := iset_head sJ0 (is_head sT); w_c := cJ0; w_r := rJ0 |})),
      forall (EWRJ : is_window_blk (Infl6B.sR sJ0 rJ0) = @None Prog.blk),
      forall (LNWJ : HarnessFacts.leave_need (InflCtx6a.ca_flush vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0 = true),
      forall (Ui : InflateInvC.UIc (iset_head ist 0)),
      forall (WCi : InflateInvW.WCL ist),
      forall (wp : iw),
      forall (GRG : InflateHmBridge.RG wp),
      forall (Esz' : sz = mul32 (shl32 1 (is_wbits sl)) 1),
      forall (wh : iw),
      forall (hd1 : gz_header),
      forall (ELi : InflateArms.inf_loop ivar_16 flush (A_infwWm.HB.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
      forall (SRL : A_infwWm.HB.srel wh wp),
      forall (NNi : HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true),
      forall (WNi : is_window_blk (w_s (RESTORE wp)) = @None Prog.blk),
      forall (EALL : ∀ g : zghost, @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd g = @Prog.MRet (inflate_state * ZRet * gz_header * zghost) (A_infwWm.HB.lv_fin flush wh (A_infwWm.HB.lv_so flush wh (A_infwWm.HW.hk_ans G0 g)), hd1, A_infwWm.HW.hk_after req_fa (shl32 1 (is_wbits sl)) 1 g)),
      forall (EP : @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd (A_infwWm.g0A d) = @sbind zghost (option inflate_state) (inflate_state * ZRet * gz_header) (@Inflate.updatewindow zghost (hooksD req_fa G0) sl (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)) (λ so : option inflate_state, @sret zghost (inflate_state * ZRet * gz_header) (A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 so)) (A_infwWm.g0A d)),
      forall (EW1 : InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (HcI0 : Inflate.inflateStateCheck ist = false),
      forall (HDx : hd1 = x'.2),
      forall (HLT : ∀ a : option (Prog.blk * (Z → Z)), let s := (A_infwHWt.HB.lv_fin flush wh (A_infwHWt.HB.lv_so flush wh a)).1 in InflateIeq.live_length s = true ∨ InflateIeq.hlen_live (is_mode s) = true → is_length s = is_length (w_s x'.1)),
      forall (LXh : is_length (w_s x'.1) = Lh),
      forall (LRG : 0 <= Lh < 2 ^ 32),
      forall (RSV : AMalloc_iface.aresv_ok L RESV),
      forall (HCI : A_hookStmt.hook_ciA (@AMalloc_iface.aci rc AI)),
      forall (AEF : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SCH : 0 <= @d_sched32 aptrA zt zobj d < 2 ^ 32),
      forall (AN0 : 0 <= @d_alloc_n aptrA zt zobj d),
      forall (AN1 : @d_alloc_n aptrA zt zobj d + 1 < 2 ^ 31),
      forall (CFG : @Forall Z (λ b : Z, 0 <= b < 256) (@d_cfg aptrA zt zobj d)),
      forall (BKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (BKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (IV : ZiRepA.isk_invA sT S W pv),
      forall (S16 : S mod 16 = 0),
      forall (SIMG : AddrA.img_hi <= S),
      forall (S47 : S + 7176 <= 2 ^ 47),
      forall (SAM : amem_rng S 7176),
      forall (PIMG : AddrA.img_hi <= pv),
      forall (PAM : amem_rng pv 112),
      forall (WIFF : W = 0 ↔ is_window_blk sT = @None Prog.blk),
      forall (WFACT : W ≠ 0 → 0 <= is_wbits sT <= 23 ∧ @arr_len Z (is_window sT) = 2 ^ is_wbits sT ∧ W mod 16 = 0 ∧ AddrA.img_hi <= W ∧ W + @arr_len Z (is_window sT) <= 2 ^ 47 ∧ amem_rng W (@arr_len Z (is_window sT))),
      forall (FLB : @ABase.ablk rc flagp (flagp + 1)),
      forall (FLT : flagp + 1 <= @ATOP rc),
      forall (FLR1 : ABase.al_fake L + 4096 <= flagp < ABase.al_fake L + 36864),
      forall (FFL : ABase.al_fake L + 36864 <= F),
      forall (FFH : F + AFake_iface.fk_fsize 0 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (ALF : ABase.AIMG_HI <= ABase.al_fake L),
      forall (AFT : ABase.al_fake L + 11571200 <= @ATOP rc),
      forall (ALo : 140735332483072 <= @ATOP rc),
      forall (EKS : AFake_iface.FAKESZ = 11571200),
      forall (FG : @A_infwX1.fgeoA rc L),
      forall (XL : A_infwX1.xlayA L (@bv_unsigned 64 sp) F flagp),
      forall (FAT : F + 64 <= @ATOP rc),
      forall (CWB : 0 <= InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) < 2 ^ 63 ∧ (InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∨ 0 < InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) <= 2 ^ 23 ∧ 0 < InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) mod 16 = 0)),
      forall (PU : 0 <= put1 <= out_cap),
      forall (WN0 : 0 <= @arr_len Z (is_window sT)),
      forall (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (BS : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) S ZiRepA.IS_SIZE_A),
      forall (BP : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) pv 112),
      forall (BO : 0 < out_cap → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) outp out_cap),
      forall (BW : 0 < @arr_len Z (is_window sT) → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) W (@arr_len Z (is_window sT))),
      forall (LOSP' : lo + 17152 <= @bv_unsigned 64 sp),
      forall (SPH : @bv_unsigned 64 sp <= 2 ^ 47),
      forall (APART : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 → ¬ S <= a < S + 7176 ∧ ¬ pv <= a < pv + 112 ∧ ¬ outp <= a < outp + out_cap ∧ ¬ W <= a < W + @arr_len Z (is_window sT)),
      forall (SUBR : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → MemRel.in_franges RGE x),
      forall (RECAP : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → ¬ ABase.al_fake L + 88 <= x < ABase.al_fake L + 36864),
      let MP : mem := A_infwHJRp.patchA hp hb x'.2 m' M4 in
      forall (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L L0 put1 m' MP),
      forall (HDS0 : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → MP (wa a) = m' (wa a)),
      forall (FLS0 : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → MP (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (HDS : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → M4 (wa a) = m' (wa a)),
      forall (FLS : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → M4 (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (IMGR : ∀ a : Z, a < AddrA.img_hi → ¬ MemRel.in_franges RGE a),
      forall (GR4P : ∀ x : word, m' x ≠ @None byte → MP x ≠ @None byte),
      forall (GRPM : ∀ x : word, MP x ≠ @None byte → M4 x ≠ @None byte),
      forall (FRMP : ∀ x : word, ¬ InflA_CallF.bodyXA vB 0 put1 (@bv_unsigned 64 x) → ¬ W <= @bv_unsigned 64 x < W + @arr_len Z (is_window sT) → MP x = m' x),
      forall (TBh : ∀ b : ablk3, @In ablk3 b (LB ++ LBL) → @In ablock (to_ablock b) L0),
      forall (HEAP4P : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) MP),
      forall (HEAP4 : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) M4),
      forall (GRM : ∀ x : word, m x ≠ @None byte → M4 x ≠ @None byte),
      forall (STK4 : stk psegs M4 lo (@bv_unsigned 64 sp)),
      forall (KA : MemRel.agree_out (A_infwX1.xbigA L (@bv_unsigned 64 sp) (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) S pv outp put1 W (@arr_len Z (is_window sT))) m MP),
      forall (FAB1 : @bv_unsigned 64 sp - 640 - 31 <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= @bv_unsigned 64 sp - 640),
      forall (FAB2 : InflCtx6a.fa_ofA (@bv_unsigned 64 sp) mod 32 = 0),
      forall (WMA4 : wmono psegs m M4),
      forall (WIMG : 0 < @arr_len Z (is_window sT) → AddrA.img_hi <= W),
      forall (d' : DS),
      forall (st' : PStateA),
      forall (RNG' : footprint),
      forall (m3 : mem),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (FPL : ITreeAU2.fp_le RNG RNG'),
      forall (ED : d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d ([] ++ @d_blocks aptrA zt zobj d)) (m32 (@d_alloc_n aptrA zt zobj d + 1))),
      forall (HEAP3 : AHEAPa L RNG' (psa_m st') (FKBo0 F :: L0) m3),
      forall (SO3 : psa_so st' = psa_so s),
      forall (AEF3 : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m3 d'),
      forall (MI3 : mem_inv psegs m3),
      forall (RT3 : RtCellsA.rt_cellsA m3),
      forall (STK3 : stk psegs m3 lo (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (FR3 : ∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (FKBo0 F :: L0) (InflCtx6a.ca_CSP vB) a → ¬ A_hookStmt.hook_XA a → ¬ InflCtx6a.ca_S vB + 68 <= a < InflCtx6a.ca_S vB + 96 → ¬ shadow_of (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.ca_CSP vB) → A_infwUwc.eqonUA M4 m3 a),
      forall (HM3 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} m3),
      forall (FP' : InflCtx6a.IAFP vB RNG'),
      forall (FKP' : InflA_CallB.fkpA vB RNG' flagp),
      forall (HBL : @A_infwX4.hblA rc L0 F flagp),
      forall (APS : S + 7176 <= F ∨ F + 64 <= S),
      forall (FLagb : AddrA.img_hi <= flagp < 2 ^ 63),
      forall (FKF3 : InflA_CallB.fkfA vB m3 flagp),
      forall (RECB : ∀ a : Z, hfpA HA (is_head ist) hd a → 0 <= a < 2 ^ 64 ∧ ABase.in_block (FKBo0 F :: L0) a ∧ AddrA.img_hi <= a ∧ ¬ S <= a < S + 7176 ∧ ¬ MemRel.in_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] a ∧ ¬ shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) <= a < shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      let RL : bvmap 5 word := mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6' in
      forall (RLf0 : 0 <= ir_left r1),
      forall (RLo : ir_left r1 <= ir_out r1),
      forall (RoN : ir_out r1 <= InflCtx6a.ca_NO vB),
      forall (Hlft : 0 <= ir_left rU < 2 ^ 31),
      let M5 : mem := CatExec.wbytes m3 (SymEx2Expr.zw (InflCtx6a.ca_S vB + 8)) (Z_to_le_bytes 4 MEM) in
      let m2 : mem := InflA_Lv7a.lv_memEF M5 (InflCtx6a.ca_NF vB) (shadow_of (InflCtx6a.ca_NF vB)) flagp in
      forall (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
      forall (zrX : ZRet),
      forall (MSD : mstepsF Segs6a.s6a_segs RNG' (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} RL (SymEx2Expr.zw InflA_Lv5a.lv5_RU) m3 Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR ra sp gp (wz RATP_A) z5 z6 z7 s0 s1 (wz (zr_rc zrX)) z11 z12 z13 z14 z15 z16 z17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) (SymEx2Expr.zw (Z.land (@bv_unsigned 64 (PropExec.getr (InflCtx6a.ca_R0 vB) (Z_to_bv 5 1))) (-2))) m2 Segs6a.s6a_rom)),
      forall (HM5 : InflCtx6a.LMEMA vB {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |} M5),
      forall (HI : ir_in rJ0 = InflCtx6.cv_NI (InflFr6a.iaU vB) - 4),
      forall (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32),
      forall (istX : inflate_state),
      forall (EX : A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 (@None inflate_state) = (istX, zrX, hd1)),
      forall (EXs : istX = iset_mode (A_infwWDm.HB.lv_pre wh).1 MEM),
      forall (EXz : zrX = zret_of_icall (A_infwWDm.HB.lv_pre wh).2 Z_MEM_ERROR),
      forall (SQX : InflateIeq.SEQ istX (iset_mode (Infl6C.sL (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM)),
      forall (EZX : zrX = zret_of_icall (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR (iset_head sJ0 (is_head sT)) rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Z_MEM_ERROR),
      forall (HcI : Inflate.inflateStateCheck ist = false),
      forall (CARX : InflateCarDef.CAR (iset_mode (A_infwHWm.HB.lv_pre wh).1 MEM)),
      forall (Rti : 0 <= zs_total_in (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rto : 0 <= zs_total_out (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rad : 0 <= zs_adler (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 64),
      forall (Rdt : - 2 ^ 31 <= zs_data_type (zr_strm (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) < 2 ^ 31),
      forall (Rcons : -4 <= zr_consumed (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR) <= @zlength Z inb),
      forall (Rolen : 0 <= @zlength Z (zr_output (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR)) <= out_cap),
      forall (Rbytes : @Forall Z (λ b : Z, 0 <= b < 256) (zr_output (zret_of_icall (A_infwHWm.HB.lv_pre wh).2 Z_MEM_ERROR))),
      forall (IBX : ZiInflHmU.ibw (iset_mode (A_infwHWm.HB.lv_pre wh).1 MEM) = ZiInflHmU.ibw ist),
      forall (h1 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 1 = ra),
      forall (h2 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 2 = sp),
      forall (h3 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 3 = gp),
      forall (h4 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 4 = wz RATP_A),
      forall (h5 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 5 = t0),
      forall (h6 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 6 = t1),
      forall (h7 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 7 = t2),
      forall (h8 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 8 = s0),
      forall (h9 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 9 = s1),
      forall (h10 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 10 = wz pv),
      forall (h11 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 11 = wz flush),
      forall (h12 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 12 = a2),
      forall (h13 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 13 = a3),
      forall (h14 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 14 = a4),
      forall (h15 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 15 = a5),
      forall (h16 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 16 = a6),
      forall (h17 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 17 = a7),
      forall (h18 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 18 = s2),
      forall (h19 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 19 = s3),
      forall (h20 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 20 = s4),
      forall (h21 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 21 = s5),
      forall (h22 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 22 = s6),
      forall (h23 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 23 = s7),
      forall (h24 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 24 = s8),
      forall (h25 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 25 = s9),
      forall (h26 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 26 = s10),
      forall (h27 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 27 = s11),
      forall (h28 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 28 = t3),
      forall (h29 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 29 = t4),
      forall (h30 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 30 = t5),
      forall (h31 : BridgeKit.OP.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) 31 = t6),
      forall (l3 : BridgeKit.OP.getr (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') 3 = getr (InflCtx6a.ca_R0 vB) 3),
      forall (l4 : BridgeKit.OP.getr (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') 4 = getr (InflCtx6a.ca_R0 vB) 4),
      forall (EZR : zr_rc zrX = Z_MEM_ERROR),
      forall (RR : 0 <= @bv_unsigned 64 ra < 2 ^ 64),
      forall (ERP : ret_pc ra = ra),
      forall (RF : 8 * (shadow_of F - 2147450880) <= F < 8 * (shadow_of F - 2147450880) + 8),
      forall (FB : 0 <= F ∧ F + 8 <= 2 ^ 64 ∧ 0 <= shadow_of F ∧ shadow_of F + 8 <= 2 ^ 64 ∧ 0 <= flagp ∧ flagp + 1 <= 2 ^ 64),
      forall (AG5 : MemRel.agree_out [(S + 8, 4)] m3 M5),
      forall (G5 : ∀ x : word, m3 x ≠ @None byte → M5 x ≠ @None byte),
      forall (AG3 : MemRel.agree_out [(F, 8); (shadow_of F, 8); (flagp, 1)] M5 m2),
      forall (GR3 : ∀ x : word, M5 x ≠ @None byte → m2 x ≠ @None byte),
      forall (FL0 : m2 (wz flagp) = @Some byte (Z_to_bv 8 0)),
      forall (AG2 : MemRel.agree_out ([(S + 8, 4)] ++ [(F, 8); (shadow_of F, 8); (flagp, 1)]) m3 m2),
      forall (WM2 : wmono psegs m3 m2),
      forall (WXS : ∀ a : Z, MemRel.in_franges [(S + 8, 4)] a → S <= a < S + 7176),
      forall (Lrod5 : IbCtx6a.roda_clear M5),
      forall (Lsc5 : ISLayout.isl_scalars Segs6a.s6a_segs InflCtx6a.IA_LENFIX InflCtx6a.IA_DISTFIX M5 (InflCtx6a.ca_S vB) {| ISLayout.q_strm := InflCtx6a.ca_ZP vB; ISLayout.q_window := InflCtx6a.ca_WB vB |} (iset_head (w_s {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}) (InflCtx6a.ca_hd vB))),
      forall (Llens5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S vB + 168) 2 2 320 (@arr_get Z (is_lens (w_s {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lwork5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S vB + 808) 2 2 288 (@arr_get Z (is_work (w_s {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lcodes5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_S vB + 1384) 4 4 1444 (@arr_get Z (is_codes (w_s {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lwin5 : InflCtx6a.ca_WN vB ≠ 0 → MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_WB vB) 1 1 (InflCtx6a.ca_WN vB) (@arr_get Z (is_window (w_s {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lin5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_I0 vB) 1 1 (InflCtx6a.ca_NI vB) (@arr_get Z (ic_input (w_c {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lout5 : MemRel.cells Segs6a.s6a_segs M5 (InflCtx6a.ca_P0 vB) 1 1 (ir_put (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})) (@arr_get Z (ic_outbuf (w_c {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})))),
      forall (Lzs5 : InflCtx6a.izsA vB M5 (w_c {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |})),
      forall (Lfr5 : InflCtx6a.iframeA vB M5),
      forall (Lputc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 424) 8 (InflCtx6a.ca_P0 vB + ir_put (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lnextc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 496) 8 (InflCtx6a.ca_I0 vB + ir_next (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Loutc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 432) 8 (ir_out (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lretc5 : MemRel.cell Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB) + 288) 8 (ir_ret (w_r {| w_s := iset_mode sl MEM; w_c := cl; w_r := rU |}))),
      forall (Lsh5 : InflCtx6a.iashA vB M5),
      forall (Lrt5 : RtCellsA.rt_cellsA M5),
      forall (Linv5 : mem_inv Segs6a.s6a_segs M5),
      forall (Lawin5 : (0 < InflCtx6a.ca_WN vB → Callee6a.asan_win M5 (InflCtx6a.ca_WB vB) (InflCtx6a.ca_WN vB)) ∧ (0 < InflCtx6a.ca_NI vB → Callee6a.asan_win M5 (InflCtx6a.ca_I0 vB) (InflCtx6a.ca_NI vB)) ∧ (0 < InflCtx6a.ca_NO vB → Callee6a.asan_win M5 (InflCtx6a.ca_P0 vB) (InflCtx6a.ca_NO vB))),
      forall (LmapF5 : MemRel.mapped M5 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) (@bv_unsigned 64 sp - InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (LmapN5 : MemRel.mapped M5 F 64),
      forall (LmapZ5 : MemRel.mapped M5 (InflCtx6a.ca_ZP vB) 112),
      forall (LmapS5 : MemRel.mapped M5 (InflCtx6a.ca_S vB) 7176),
      forall (LmapP5 : MemRel.mapped M5 (InflCtx6a.ca_P0 vB) (InflCtx6a.ca_NO vB)),
      forall (LmapW5 : InflCtx6a.ca_WN vB ≠ 0 → MemRel.mapped M5 (InflCtx6a.ca_WB vB) (InflCtx6a.ca_WN vB)),
      forall (Lmapcs5 : MemRel.mapped M5 (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) InflCtx6a.IA_CSTK),
      forall (Ss5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.ca_S vB) 7176),
      forall (Sz5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.ca_ZP vB) 112),
      forall (Si5 : 0 < InflCtx6a.ca_NI vB → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_I0 vB) (InflCtx6a.ca_NI vB)),
      forall (Sp5 : 0 < InflCtx6a.ca_NO vB → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_P0 vB) (InflCtx6a.ca_NO vB)),
      forall (Sw5 : 0 < InflCtx6a.ca_WN vB → shz Segs6a.s6a_segs M5 (InflCtx6a.ca_WB vB) (InflCtx6a.ca_WN vB)),
      forall (Slf5 : shz0 Segs6a.s6a_segs M5 InflCtx6a.IA_LENFIX 2048),
      forall (Sdf5 : shz0 Segs6a.s6a_segs M5 InflCtx6a.IA_DISTFIX 128),
      forall (Sor5 : shz Segs6a.s6a_segs M5 InflCtx6a.IA_ORDER 38),
      forall (Shb5 : u8ro Segs6a.s6a_segs M5 (shadow_of (InflCtx6a.ca_NF vB)) InflCtx6a.ia_hbuf_sh),
      forall (Sstk5 : shz0 Segs6a.s6a_segs M5 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Lsh4 : InflCtx6a.iashA vB M4),
      forall (Sstk4 : shz0 Segs6a.s6a_segs M4 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (qa : Z),
      forall (Eqa : InflCtx6a.fa_ofA (@bv_unsigned 64 sp) = 32 * qa),
      forall (RA : 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384 < 8 * (shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) - 2147450880) + 8),
      forall (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384) = 2048),
      forall (ZC5 : shz0 psegs m2 (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (OAMp : 0 < put1 → amem_rng outp put1),
      forall (WAM : 0 < @arr_len Z (is_window sT) → amem_rng W (@arr_len Z (is_window sT))),
      forall (AGP : MemRel.agree_out RGE M4 MP),
      forall (AGP' : MemRel.agree_out RGE MP M4),
      forall (RGAM : ∀ r : Z * Z, @In (Z * Z) r RGE → amem_rng r.1 r.2),
      forall (RGSH : ∀ P n : Z, amem_rng P n → 0 < n → MemRel.disj_franges RGE (shadow_of P) (Z.of_nat (nshz P n))),
      forall (AMCS : amem_rng (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Sstk4P : shz0 psegs MP (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) 16384),
      forall (Z4P : stk_shz0 psegs MP (@bv_unsigned 64 sp) 17152),
      forall (AMST : amem_rng (@bv_unsigned 64 sp - 17152) 17152),
      forall (Z4 : stk_shz0 psegs M4 (@bv_unsigned 64 sp) 17152),
      forall (FN3 : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m3 x ≠ @None byte),
      forall (FL3 : ∀ x : word, @bv_unsigned 64 x = flagp → m3 x ≠ @None byte),
      forall (STK5 : stk psegs M5 lo (@bv_unsigned 64 sp)),
      forall (MI2 : mem_inv psegs m2),
      forall (RT2 : RtCellsA.rt_cellsA m2),
      forall (STK2 : stk psegs m2 lo (@bv_unsigned 64 sp)),
      forall (KEEPX : FrameA.fk_keep_out [(S, 7176); (pv, 112); (outp, out_cap); (W, @arr_len Z (is_window sT)); (F, 64); (shadow_of F, 8)] L0 m' MP),
      forall (HCIr : ∀ iv : Z * Z, @In (Z * Z) iv (@AMalloc_iface.aci rc AI) → 0 <= iv.1 ∧ iv.2 <= ABase.AIMG_HI),
      forall (OBJ : ∀ a : Z, S <= a < S + 7176 ∨ pv <= a < pv + 112 ∨ outp <= a < outp + out_cap ∨ W <= a < W + @arr_len Z (is_window sT) ∨ A_hookStmt.hook_XA a → infXA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv ist outp out_cap hp x'.2 a),
      forall (AF0 : 0 <= ABase.al_fake L ∧ ABase.al_fake L + 36864 <= 2 ^ 64),
      ∃ (t7 t8 t9 a1 a0 a8 a9 a10 a11 a12 t10 t11 t12 t13 : word) (FR' : bvmap 5 word) (fc' : bv 32) (m'0 : mem) (nb : list (N * (aptrA * Z))) (NL : list ablk3), @PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR ra sp gp (wz RATP_A) z5 z6 z7 s0 s1 (wz (zr_rc zrX)) z11 z12 z13 z14 z15 z16 z17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 z28 z29 z30 z31) (SymEx2Expr.zw (Z.land (@bv_unsigned 64 (getr (InflCtx6a.ca_R0 vB) 1)) (-2))) m2 Segs6a.s6a_rom = MS (mkR ra sp gp (wz RATP_A) t7 t8 t9 s0 s1 (wz (zr_rc zrX)) a1 a0 a8 a9 a10 a11 a12 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t10 t11 t12 t13) FR' (ret_pc ra) fc' (@None word) m'0 (seg_rom psegs) ∧ frm0 fc' ∧ d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d (nb ++ @d_blocks aptrA zt zobj d)) (@d_alloc_n aptrA zt zobj d') ∧ @d_alloc_n aptrA zt zobj d <= @d_alloc_n aptrA zt zobj d' <= @d_alloc_n aptrA zt zobj d + 1 ∧ (∀ b : N, @In N b (@map (N * (aptrA * Z)) N (@fst N (aptrA * Z)) nb) → @d_alloc_n aptrA zt zobj d <= Z.of_N b < @d_alloc_n aptrA zt zobj d') ∧ @List.NoDup N (@map (N * (aptrA * Z)) N (@fst N (aptrA * Z)) nb) ∧ LibRepA.lbl_relA nb NL ∧ AHEAPa L RNG' (psa_m st') (@map ablk3 ablock to_ablock (LB ++ NL ++ LBL) ++ FK) m'0 ∧ psa_so st' = psa_so s ∧ @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m'0 d' ∧ mem_inv psegs m'0 ∧ RtCellsA.rt_cellsA m'0 ∧ stk psegs m'0 lo (@bv_unsigned 64 sp) ∧ stk_shz0 psegs m'0 (@bv_unsigned 64 sp) INFW_STACK_A ∧ (∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (@map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) (@bv_unsigned 64 sp) a → ¬ infXA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv ist outp out_cap hp hd1 a → m'0 (wa a) = m (wa a) ∧ (wview psegs m (wa a) ≠ @None byte → wview psegs m'0 (wa a) ≠ @None byte)) ∧ - 2 ^ 31 <= zr_rc zrX < 2 ^ 31 ∧ @Permutation N (@map (N * (aptrA * Z)) N (@fst N (aptrA * Z)) nb ++ LibRepA.inf_blksA ist) (LibRepA.inf_blksA istX) ∧ ZiRepA.srep_infA m'0 (LibRepA.bmapA (nb ++ @d_blocks aptrA zt zobj d) (NL ++ LBL)) HA pv (zr_strm zrX) istX ∧ zi_cursorsA m'0 pv (inp + zr_consumed zrX) (@zlength Z inb - zr_consumed zrX) (outp + @zlength Z (zr_output zrX)) (out_cap - @zlength Z (zr_output zrX)) ∧ (∃ junk' : list byte, rw_cells psegs m'0 outp [CB (@length Z (zr_output zrX)) (Stdio.to_bytes (zr_output zrX)); CB (Z.to_nat (out_cap - @zlength Z (zr_output zrX))) junk']) ∧ -4 <= zr_consumed zrX <= @zlength Z inb ∧ @zlength Z (zr_output zrX) <= out_cap ∧ @Forall Z (λ b : Z, 0 <= b < 256) (zr_output zrX) ∧ (hp ≠ 0 → hrepA m'0 HA (is_head ist) hd1) ∧ InflateCarDef.CAR istX ∧ is_head istX = is_head ist ∧ ZtSyncA.bufs_keptA hd hd1.
  Proof.
    intros L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo L0 SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT RGE HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW flagp RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH v vB CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 r1 wJ ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ sl EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 put1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU cl rU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi wp GRG Esz' wh hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP MP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB1 FAB2 WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 HM3 FP' FKP' HBL APS FLagb FKF3 RECB RL RLf0 RLo RoN Hlft M5 m2 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 zrX MSD HM5 HI HO istX EX EXs EXz SQX EZX HcI CARX Rti Rto Rad Rdt Rcons Rolen Rbytes IBX h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 l3 l4 EZR RR ERP RF FB AG5 G5 AG3 GR3 FL0 AG2 WM2 WXS Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Lzs5 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lsh5 Lrt5 Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5 Ss5 Sz5 Si5 Sp5 Sw5 Slf5 Sdf5 Sor5 Shb5 Sstk5 Lsh4 Sstk4 qa Eqa RA E2048 ZC5 OAMp WAM AGP AGP' RGAM RGSH AMCS Sstk4P Z4P AMST Z4 FN3 FL3 STK5 MI2 RT2 STK2 KEEPX HCIr OBJ AF0.
        assert (ESL : sl = iset_length (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Lh).
        { unfold sl. rewrite EWL, InflA_CallWbh.slA_wlW. f_equal.
          all: (unfold InflA_CallG.slA, wJ, r1; cbn [w_s w_c w_r]; rewrite Infl6C.cR_padq;
                change (Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (Infl6B.sR sJ0 rJ0); apply Infl6C.sL_padq). }
        assert (ECL : cl = InflatePadObliv.cpad [0; 0; 0; 0]
                             (InflCallC.cpad (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0))).
        { unfold cl. rewrite EWL, InflA_CallWbh.clA_wlW.
          unfold InflA_CallG.clA, wJ, r1. cbn [w_s w_c w_r]. rewrite Infl6C.cR_padq.
          change (Infl6B.sR sJ0 (InflCallC.rpad rJ0)) with (Infl6B.sR sJ0 rJ0).
          change (InflA_LvR6a.cLA vB (Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad (Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0))
            with (Infl6C.cL (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0)
                    (InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad (Infl6B.cR cJ0 rJ0))) (InflCallC.rpad rJ0)).
          apply Infl6C.cL_padq. }
        assert (EZc : zrX = zret_of_icall (InflCallC.cunpad cl) Z_MEM_ERROR)
          by (rewrite EZX, A_infwHWm.sR_headH, A_infwHWm.cL_headH, ECL, Infl6C.zret_cunpadq; reflexivity).
        (* the call record at the leave (the twin's finA) *)
        destruct (InflA_CallG.finA vB InflateArms.SLeave wJ) as [wf rcf] eqn:EF.
        destruct (A_infwX2.fin_callA vB InflateArms.SLeave wJ wf rcf EF LRJ (fun rc0 H => ltac:(discriminate H)))
          as (Ni & Ai & NAi & No & Ao & NAo & NPut & ERW & EOB & EIN & EMS).
        assert (EWC : w_c wf = cl)
          by (unfold cl; rewrite EWL, InflA_CallWbh.clA_wlW;
              unfold InflA_CallG.finA in EF; cbv zeta in EF; injection EF as <- _; reflexivity).
        rewrite EWC in Ni, Ai, NAi, No, Ao, NAo, NPut, EOB, EIN, EMS.
        change (InflCtx6a.ca_NI vB) with (zlength inb + 4) in NAi.
        change (InflCtx6a.ca_NO vB) with out_cap in NAo.
        (* the message: kept from the entry (MSGV on the twin's denied inflate_p) *)
        assert (MV : zs_msg (zr_strm zrX) = MSG_NULL \/ 10 <= zs_msg (zr_strm zrX) <= 27).
        { pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & (ma & MOK & _) & _).
          assert (MZ : zs_msg (zc_strm (mkZCall inb out_cap z)) = MSG_NULL
                       \/ 10 <= zs_msg (zc_strm (mkZCall inb out_cap z)) <= 27).
          { cbn [zc_strm]. unfold ZiRepA.zmsg_infA in MOK. destruct MOK as [(E & _) | (E & _)]; [left | right]; exact E. }
          pose proof (MSGV None (iset_head sT 0) (mkZCall inb out_cap z) flush UIs WCLs ZC MZ) as M0.
          rewrite EDEN in M0. rewrite EZX, A_infwHWm.sR_headH, A_infwHWm.cL_headH.
          destruct (Infl6C.cL_fields (InflFr6a.iaU vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) as (_ & _ & K3 & _).
          cbn [snd zret_of_icall zstrm_of_icall zr_strm zs_msg] in M0 |- *. rewrite K3. exact M0. }
        (* the twin's MEM state: its carrier (car_p on the twin's denied inflate_p, then the leave's total / check) *)
        pose proof (InflateCarInflate.car_p ivar_16 eq_refl None (iset_head sT 0) (mkZCall inb out_cap z) flush CART0 ZC
                      N4') as Cd.
        rewrite EDEN in Cd. cbn [fst] in Cd.
        pose proof LRJ as LRJ3. apply InflateInv.LRNGq_iff in LRJ3. destruct LRJ3 as (_ & CIJ & _ & _ & _).
        assert (CART2 : InflateCarDef.CAR (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM)).
        { pose proof CIJ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & COB & _).
          assert (CPb : ir_out r1 - ir_left r1 <= put1) by exact CP2.
          pose proof (Infl6B.cR_fields cJ0 rJ0) as (_ & _ & _ & _ & _ & Q06 & _).
          set (S0 := Infl6B.sR sJ0 rJ0) in *. unfold Infl6C.sL, Infl6B.sT.
          destruct (Infl6B.noupd S0 rJ0).
          - match goal with |- InflateCarDef.CAR (iset_mode (iset_total S0 ?t) MEM) =>
              replace (iset_total S0 t) with (iset_check (iset_total S0 t) (is_check S0)) by (clearbody S0; destruct S0; reflexivity)
            end.
            apply InflateCarInflate.car_mem_tc; [exact Cd | apply ZIface.wrap64_range |].
            pose proof (A_infwX6.isk_rangesA_of_car _ Cd) as (_ & _ & _ & _ & _ & _ & CK & _). exact CK.
          - apply InflateCarInflate.car_mem_tc; [exact Cd | apply ZIface.wrap64_range |].
            unfold Infl6C.ckA. apply OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.InflateInvRun.UPDATE_CHECK_range.
            apply Forall_forall. intros b Hb.
            refine (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel.FillWinModel.arr_slice_In _ _ _ b _ Hb).
            intros i Hi. rewrite Q06.
            change (ir_put rJ0) with put1 in Hi. change (ir_out rJ0) with (ir_out r1) in Hi.
            change (ir_left rJ0) with (ir_left r1) in Hi.
            exact (COB i ltac:(change (InflCtx6a.ca_NO vB) with out_cap; clear - Hi CPb PU; lia)). }
        (* the twin's blocks and window are the entry twin's *)
        assert (IBJ : ZiInflHmU.ibw (iset_mode sl MEM) = ZiInflHmU.ibw sT).
        { rewrite ESL.
          change (ZiInflHmU.ibw (iset_mode (iset_length (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) Lh) MEM))
            with (ZiInflHmU.ibw (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM)).
          rewrite ZiInflDU.ibw_sL_mem, <- (A_infwHWm.ibw_headH sJ0 (is_head sT)).
          assert (ELt' : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                         = (InflateArms.SLeave, mkW (iset_head sJ0 (is_head sT)) cJ0 rJ0))
            by (rewrite InflateHmBridge.went_W1M; exact ELUs).
          pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))) as K.
          rewrite ELt', ZiInflHmU.ibw_went in K. cbn [snd w_s] in K. exact K. }
        unfold ZiInflHmU.ibw in IBJ. injection IBJ as SBJ WBJ LNJ.
        (* the srep twin: the machine's MEM state with the record's head id; its length is dead at MEM *)
        rewrite A_infwHWm.sR_headH, A_infwHWm.sL_headH in SQX.
        assert (SQ2 : InflateIeq.SEQ istX (iset_head (iset_mode sl MEM) (is_head sT))).
        { rewrite ESL.
          apply (ZiInflRHU.SEQ_set_length_r istX
                   (iset_head (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0) MEM) (is_head sT)) Lh).
          - exact SQX.
          - intros X. exfalso.
            assert (F1 : InflateIeq.live_length (iset_head (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0)
                                                              MEM) (is_head sT)) = false) by reflexivity.
            assert (F2 : InflateIeq.hlen_live (is_mode (iset_head (iset_mode (Infl6C.sL (Infl6B.sR sJ0 rJ0)
                                                                              (Infl6B.cR cJ0 rJ0) rJ0) MEM) (is_head sT)))
                         = false) by reflexivity.
            rewrite F1, F2 in X. destruct X as [X|X]; discriminate X. }
        (* LMEMA at M5 on the call constants *)
        unfold vB, v in Lzs5, Lsc5, Llens5, Lwork5, Lcodes5, Lwin5, Lout5, LmapZ5, LmapS5, LmapP5, Ss5, Sz5, Sw5.
        cbn [A_infwK.icv_lbA A_infwEntry.infw_cvA InflCtx6a.ca_ZP InflCtx6a.ca_S InflCtx6a.ca_I0 InflCtx6a.ca_P0
             InflCtx6a.ca_WB InflCtx6a.ca_WN InflCtx6a.ca_NO InflCtx6a.ca_fa InflCtx6a.ca_ff InflCtx6a.ca_opq
             InflCtx6a.ca_hd w_s w_c w_r] in Lzs5, Lsc5, Llens5, Lwork5, Lcodes5, Lwin5, Lout5, LmapZ5, LmapS5, LmapP5,
                                         Ss5, Sz5, Sw5.
        unfold InflCtx6a.izsA in Lzs5.
        destruct Lzs5 as (Z0 & Z8 & Z16 & Z24 & Z32 & Z40 & Z48 & Z56 & Z64 & Z72 & Z80 & Z96 & Z88).
        (* the objects apart from the hbuf frame and its slot flag *)
        assert (APB : forall P n, (exists b, In b L0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b <= P
                                             /\ P + n <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_addr b
                                                         + OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ab_size b) ->
                      (P + n <= F \/ F + 64 <= P) /\ (P + n <= flagp \/ flagp + 1 <= P)).
        { intros P n (b & Hb & B1 & B2). destruct (HBL b Hb) as (_ & _ & _ & H1 & H2). clear - B1 B2 H1 H2. lia. }
        assert (TB : forall b : ablk3, In b (LB ++ LBL) -> In (to_ablock b) L0)
          by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
        assert (APP : (pv + 112 <= F \/ F + 64 <= pv) /\ (pv + 112 <= flagp \/ flagp + 1 <= pv)).
        { apply APB. destruct PVB as (b & Hb & B1 & B2). exists (to_ablock b). split; [exact (TB b Hb)|].
          unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1 B2. lia. }
        assert (APS2 : (S + 7176 <= F \/ F + 64 <= S) /\ (S + 7176 <= flagp \/ flagp + 1 <= S)).
        { apply APB. pose proof BKS as (blk & Eb & ESb & ENb). exists (to_ablock blk).
          split; [apply TB; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)|].
          unfold to_ablock. cbn. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ESb.
          unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. unfold ab3_addr, ab3_size in *. clear - ESb ENb. lia. }
        assert (APO : 0 < out_cap -> (outp + out_cap <= F \/ F + 64 <= outp) /\ (outp + out_cap <= flagp \/ flagp + 1 <= outp)).
        { intros HOc. apply APB. destruct (OPOS HOc) as (_ & (b & Hb & B1 & B2) & _). exists (to_ablock b).
          split; [exact (TB b Hb)|]. unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1 B2. lia. }
        assert (F47 : 0 <= F /\ F + 64 <= 2 ^ 47) by (clear - F0 FHI AFT AHI EKS; lia).
        assert (DZ := A_infwX3.obj_disj pv 112 F flagp PAM (proj1 APP) (proj2 APP) (proj1 F47) (proj2 F47)).
        assert (DS := A_infwX3.obj_disj S 7176 F flagp SAM (proj1 APS2) (proj2 APS2) (proj1 F47) (proj2 F47)).
        pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0' & _ & PV64).
        assert (WM5 : wmono psegs M5 m2) by exact (ShadowKitA.wmono_grow psegs M5 m2 GR3).
        assert (WRZ : wr_at psegs m2 pv 112)
          by exact (wr_at_transport psegs M5 m2 pv 112
                      (A_infwWX.wr_at_of_mapped M5 pv 112 LmapZ5 ltac:(clear - PIMG; lia) ltac:(clear - PV64; lia)) WM5).
        pose proof Rti as Rti'. pose proof Rto as Rto'. pose proof Rad as Rad'. pose proof Rdt as Rdt'.
        try rewrite <- EXz in Rti', Rto', Rad', Rdt'. rewrite EZc in Rti', Rto', Rad', Rdt'.
        pose proof MV as MV'. rewrite EZc in MV'.
        cbn [zc_input zc_avail_out zc_strm zret_of_icall zstrm_of_icall zr_strm zr_consumed zr_output zr_rc InflCallC.cunpad icset_next_in ic_next_in ic_outbuf ic_next_out ic_total_in ic_total_out ic_adler ic_data_type ic_msg zs_total_in zs_total_out zs_adler zs_data_type zs_msg]
          in Rti', Rto', Rad', Rdt', MV'.
        destruct (A_infwX2.x_zs M5 m2 F flagp pv S (inp - 4) outp (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) cl
                    {| zs_total_in := ic_total_in cl; zs_total_out := ic_total_out cl; zs_adler := ic_adler cl;
                       zs_data_type := ic_data_type cl; zs_msg := ic_msg cl |}
                    AG3 DZ WRZ PV0' PV8 PV64 PIMG Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88
                    eq_refl eq_refl eq_refl eq_refl eq_refl MV' Rti' Rto' Rad' Rdt') as (ZS2 & CUR2).
        (* the shadow of the z_stream and of the state, apart from the epilogue's stores *)
        pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APs & _ & _).
        assert (SHPz := A_infwX3.sh_disj pv 112 F flagp PV8 eq_refl ltac:(clear; lia) ltac:(clear - PV0; lia)
                         ltac:(clear - PAM; unfold amem_rng, SHB, HIGHMEM_LO in PAM; lia) F64 (proj1 APP) FBK FLB).
        assert (S8 : S mod 8 = 0).
        { destruct (IbPostA.mod_ex S 16 ltac:(clear; lia) S16) as (q & Eq). rewrite Eq.
          replace (16 * q) with ((2 * q) * 8) by ring. apply Z.mod_mul. clear; lia. }
        assert (SHSz := A_infwX3.sh_disj S 7176 F flagp S8 eq_refl ltac:(clear; lia) ltac:(clear - SIMG; lia) S47 F64
                         (proj1 APS2) FBK FLB).
        { exact (hwj_cutD3 L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi wp GRG Esz' wh hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB1 FAB2 WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 HM3 FP' FKP' HBL APS FLagb FKF3 RECB RLf0 RLo RoN Hlft z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 zrX MSD HM5 HI HO istX EX EXs EXz SQX EZX HcI CARX Rti Rto Rad Rdt Rcons Rolen Rbytes IBX h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 l3 l4 EZR RR ERP RF FB AG5 G5 AG3 GR3 FL0 AG2 WM2 WXS Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Z0 Z8 Z16 Z24 Z32 Z40 Z48 Z56 Z64 Z72 Z80 Z96 Z88 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lsh5 Lrt5 Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5 Ss5 Sz5 Si5 Sp5 Sw5 Slf5 Sdf5 Sor5 Shb5 Sstk5 Lsh4 Sstk4 qa Eqa RA E2048 ZC5 OAMp WAM AGP AGP' RGAM RGSH AMCS Sstk4P Z4P AMST Z4 FN3 FL3 STK5 MI2 RT2 STK2 KEEPX HCIr OBJ AF0 ESL ECL EZc wf rcf EF Ni Ai NAi No Ao NAo NPut ERW EOB EIN EMS EWC MV Cd CIJ CART2 SBJ WBJ LNJ SQ2 APB TB APP APS2 APO F47 DZ DS PV0' PV64 WM5 WRZ Rti' Rto' Rad' Rdt' MV' ZS2 CUR2 APs SHPz S8 SHSz). }
  Qed.

  (**               (    (4), proof only): the part of inflate_HW_A from cut point 3 to its end, cut out of the theorem;
      the statement is the proof state there (Show), the proof the original tactics *)
  Lemma hwj_cutD1 :
      forall (L : ABase.alayout),
      forall (RNG : footprint),
      forall (d : DS),
      forall (s : PStateA),
      forall (LB LBL : list ablk3),
      forall (FK : list ablock),
      forall (HA : Z → option Z),
      forall (m : mem),
      forall (ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
      forall (FR : bvmap 5 word),
      forall (fc : bv 32),
      forall (lo pv flush inp outp out_cap hp : Z),
      forall (inb : list Z),
      forall (z : zstrm),
      forall (ist : inflate_state),
      forall (hd : gz_header),
      forall (junk : list byte),
      forall (PRE : @A_irwStmt.zi_hook_preA rc AI RESV L RNG d s LB LBL FK m ra sp (wz RATP_A) fc lo INFW_STACK_A),
      forall (SPL : @bv_unsigned 64 sp < 2 ^ 47),
      forall (TR1 : @In (list Z) [ABase.AMALLOC_PC; A_hookStmt.A_HOOK_MRA] (ABase.al_U L)),
      forall (TR2 : @In (list Z) [ABase.AMALLOC_PC] (ABase.al_U L)),
      forall (UAR : uar_on psegs m),
      forall (SHBo : shbase_ok psegs m),
      let L0 : list ablock := @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK in
      forall (SMF : FrameOccA.sm_free L L0 0),
      forall (AFK : AFake_iface.afake_rng L RNG),
      forall (FKA : @ABase.ablk rc (ABase.al_fake L) (ABase.al_fake L + AFake_iface.FAKESZ)),
      forall (SREP : ZiRepA.srep_infA m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z ist),
      forall (PV8 : pv mod 8 = 0),
      forall (PVB : in_blocksA (LB ++ LBL) pv 112),
      forall (ZAP : A_irwStmt.zi_apartA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist lo sp),
      forall (ZFP : A_irwStmt.zi_strm_fpA RNG m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) pv ist),
      forall (CARi : InflateCarDef.CAR ist),
      forall (CUR : zi_cursorsA m pv inp (@zlength Z inb) outp out_cap),
      forall (INB : bytes_at psegs m inp (Stdio.to_bytes inb)),
      forall (INBB : @Forall Z (λ b : Z, 0 <= b < 256) inb),
      forall (INL : @zlength Z inb + 4 < 2 ^ 31),
      forall (PAD : bytes_at psegs m (inp - 4) (Stdio.to_bytes [0; 0; 0; 0])),
      forall (IMGI : AddrA.img_hi <= inp - 4),
      forall (AMI : amem_rng (inp - 4) (@zlength Z inb + 4)),
      forall (INBK : in_blocksA (LB ++ LBL) (inp - 4) (@zlength Z inb + 4)),
      forall (INAP : inp + @zlength Z inb <= lo ∨ @bv_unsigned 64 sp <= inp - 4),
      forall (INSL : A_irwStmt.slice_okIA RNG m (inp - 4) (@zlength Z inb + 4)),
      forall (INDJ : ∀ a : Z, inp - 4 <= a < inp + @zlength Z inb → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a),
      forall (OUTC : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk]),
      forall (OCAP : 0 <= out_cap < 2 ^ 31),
      forall (OUT0 : 0 < outp),
      forall (OIMG : AddrA.img_hi <= outp),
      forall (OAP : outp + out_cap <= lo ∨ @bv_unsigned 64 sp <= outp),
      forall (ORNG : rng RNG outp out_cap),
      forall (OAM : amem_rng outp out_cap),
      forall (OPOS : 0 < out_cap → amem_rng outp out_cap ∧ in_blocksA (LB ++ LBL) outp out_cap ∧ A_irwStmt.slice_okIA RNG m outp out_cap),
      forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb ∧ (hp ≠ 0 → ¬ hfpA HA (is_head ist) hd a) ∧ ¬ A_hookStmt.hook_XA a),
      forall (ODJ0 : out_cap = 0 → ¬ pv < outp < pv + 112 ∧ ¬ inp - 4 < outp < inp + @zlength Z inb ∧ ¬ ∃ (b : N) (blk : ablk3), @In N b (LibRepA.inf_blksA ist) ∧ LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL b = @Some ablk3 blk ∧ ab3_addr blk < outp < ab3_addr blk + ab3_size blk),
      forall (FLR : Z_NO_FLUSH <= flush <= Z_TREES),
      forall (HAT : HA (is_head ist) = @Some Z hp),
      forall (HREP : hp ≠ 0 → hrepA m HA (is_head ist) hd),
      forall (HFIT : is_head ist ≠ 0 → hfitA hd),
      let RGE : list (Z * Z) := ZtRepA.head_rangesA HA (is_head ist, hd) in
      forall (HRNG : is_head ist ≠ 0 → ∀ r : Z * Z, @In (Z * Z) r RGE → in_blocksA (LB ++ LBL) r.1 r.2 ∧ amem_rng r.1 r.2 ∧ AddrA.img_hi <= r.1 ∧ (r.1 + r.2 <= lo ∨ @bv_unsigned 64 sp <= r.1) ∧ A_irwStmt.slice_okIA RNG m r.1 r.2),
      forall (HAPT : is_head ist ≠ 0 → ZtRepA.ranges_apartA RGE),
      forall (HDJ : is_head ist ≠ 0 → ∀ a : Z, hfpA HA (is_head ist) hd a → ¬ LibRepA.fp_strmA pv a ∧ ¬ LibRepA.fp_blksA (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (LibRepA.inf_blksA ist) a ∧ ¬ inp - 4 <= a < inp + @zlength Z inb),
      forall (TLF : shz0 psegs m INF_LENFIX_A 2048),
      forall (TDF : shz0 psegs m INF_DISTFIX_A 128),
      forall (TOR : shz psegs m INF_ORDER_A 38),
      forall (TCK : Ck6aStmt.ck_tabs_shz0 m),
      forall (TLB : shz psegs m AddrA.d_inflate_table__lbase 62),
      forall (TLE : shz psegs m AddrA.d_inflate_table__lext 62),
      forall (TDB : shz0 psegs m AddrA.d_inflate_table__dbase 64),
      forall (TDE : shz0 psegs m AddrA.d_inflate_table__dext 64),
      forall (HP0 : nzW hp),
      forall (sz : Z),
      forall (EASKi : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (sT : inflate_state),
      forall (SQP : ZiSeqR.SEQr ist sT),
      forall (S W : Z),
      forall (SAt : ZiRepA.srep_infA_at_hz (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) (ZRepA.hka_hdr ZRepA.HKA_FA) m (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) HA pv z sT S W hp),
      forall (SQ : InflateIeq.SEQ ist sT),
      forall (ZS : ZRepA.zsrepA ZiRepA.zmsg_infA (ZRepA.hka_za ZRepA.HKA_FA) (ZRepA.hka_zf ZRepA.HKA_FA) m pv S z),
      forall (GA : ZRepA.gzh_addrA HA (is_head sT) hp),
      forall (EhT : is_head sT = is_head ist),
      forall (HAT0 : head_atA HA ist hp),
      forall (HI0 : nzW (is_head ist)),
      forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
      forall (N4' : @zlength Z (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
      forall (NSY : is_mode ist ≠ SYNC),
      forall (EASK : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2),
      forall (ZEQ : InflateIeqApi.zret_dteq (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2),
      forall (SQR : InflateIeq.SEQ (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1 (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.1),
      forall (EDT : zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2) = zs_data_type (zr_strm (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2)),
      forall (EASKT : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (EHP : HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush = (let '(s', z, a) := HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush in (iset_head s' 0, z, a))),
      forall (EASKJ : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = @Some Z sz),
      forall (RGT : ZiRepA.isk_rangesA sT),
      forall (CART : InflateCarDef.CAR sT),
      forall (CART0 : InflateCarDef.CAR (iset_head sT 0)),
      forall (HEAP : AHEAPa L RNG (psa_m s) L0 m),
      forall (MI : mem_inv psegs m),
      forall (RT : RtCellsA.rt_cellsA m),
      forall (STK : stk psegs m lo (@bv_unsigned 64 sp)),
      forall (ATL : @ATOP rc + 4096 <= lo),
      forall (HML : HIGHMEM_LO <= lo),
      forall (LOSP : lo + (768 + 16384) <= @bv_unsigned 64 sp),
      forall (SPT : @bv_unsigned 64 sp <= ABase.al_top L),
      forall (SP16 : @bv_unsigned 64 sp mod 16 = 0),
      forall (STZ : stk_shz0 psegs m (@bv_unsigned 64 sp) (768 + 16384)),
      forall (RAE : @bv_unsigned 64 ra mod 2 = 0),
      forall (FRM0 : frm0 fc),
      forall (RLO : rng RNG lo (ABase.al_top L - lo)),
      forall (RIMG : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)),
      forall (PVA : pv + 112 <= @ATOP rc),
      forall (AHI : @ATOP rc <= 140737479966720),
      forall (PV0 : 0 < pv),
      forall (UPV : @bv_unsigned 64 (wz pv) < 2 ^ 63),
      forall (UFL : @bv_unsigned 64 (wz flush) <= 6),
      forall (ILO : AddrA.img_hi <= lo),
      forall (m' : mem),
      forall (F : Z),
      forall (R : bvmap 5 word),
      forall (HRF : RegsFull.rfull R),
      forall (R1 : PropExec.getr R 1 = SymEx2Expr.zw InflA_En1a.en_SMRET),
      forall (R2 : PropExec.getr R 2 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R8 : PropExec.getr R 8 = SymEx2Expr.zw (@bv_unsigned 64 sp)),
      forall (R9 : PropExec.getr R 9 = SymEx2Expr.zw (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      forall (R10 : PropExec.getr R 10 = SymEx2Expr.zw F),
      forall (R18 : PropExec.getr R 18 = wz pv),
      forall (R21 : PropExec.getr R 22 = wz flush),
      forall (R25 : PropExec.getr R 21 = SymEx2Expr.zw SHB),
      forall (R3 : PropExec.getr R 3 = gp),
      forall (R4 : PropExec.getr R 4 = wz RATP_A),
      forall (Csv : ∀ r o : Z, @In (Z * Z) (r, o) InflCtx6a.ia_saved → MemRel.cell Segs6a.s6a_segs m' (@bv_unsigned 64 sp - InflCtx6a.IA_SAVE + o) 8 (@bv_unsigned 64 (PropExec.getr (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 5 r)))),
      forall (AG : MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m'),
      forall (GR : ∀ x : word, m x ≠ @None byte → m' x ≠ @None byte),
      forall (MI' : mem_inv psegs m'),
      forall (RT' : RtCellsA.rt_cellsA m'),
      forall (STK' : stk psegs m' lo (@bv_unsigned 64 sp)),
      forall (STZ' : stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK),
      forall (F0 : 0 < F),
      forall (F64 : F mod 64 = 0),
      forall (FBK : @ABase.ablk rc F (F + 64)),
      forall (FLO : ABase.al_fake L <= F),
      forall (FHI : F + 64 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (HEAP' : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m'),
      forall (SHZ : shz0 psegs m' F 64),
      forall (SHW : ShadowWrA.shw psegs m' F 64),
      let flagp : Z := AFake_iface.fflag L 0 F in
      forall (RWF : ∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz flagp)]),
      forall (KP : FrameA.fk_keep L0 m m'),
      forall (FOK : @A_infwEntry.infw_fkokA rc L F),
      forall (EN : ∀ (m' : mem) (F : Z), MemRel.agree_out ([(@bv_unsigned 64 sp - 640, 640)] ++ FrameA.fake_out L ++ stk_out (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK) m m' → FrameA.fk_keep L0 m m' → (∀ x : word, m x ≠ @None byte → m' x ≠ @None byte) → mem_inv psegs m' → RtCellsA.rt_cellsA m' → stk psegs m' lo (@bv_unsigned 64 sp) → stk_shz0 psegs m' (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) FrameA.SM_STK → @A_infwEntry.infw_fkokA rc L F → AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) m' → shz0 psegs m' F 64 → ShadowWrA.shw psegs m' F 64 → (∃ (j0 j1 j2 : word) (jk : list byte), rw_cells psegs m' F [C8 j0; C8 j1; C8 j2; CB 32 jk; C8 (wz (AFake_iface.fflag L 0 F))]) → ∃ hb : InflHdSA.hbufsA, A_infwHWE.hb_ofA HA (is_head ist) hd hb ∧ InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd ∧ ZiHdKept.hfit hd ∧ InflHdSA.hrepA6 m' hp hb hd ∧ InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG ∧ InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m' ∧ InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) ∧ HEAD <= is_mode sT <= MEM ∧ InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG (AFake_iface.fflag L 0 F) ∧ (∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 (AFake_iface.fflag L 0 F) ∧ Ck6aStmt.ck_tabs_shz0 M2) ∧ @arr_len Z (is_window sT) <= 2 ^ 15 ∧ (0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))) ∧ (∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n) ∧ (outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp) ∧ InflateInvC.UIc (iset_head sT 0) ∧ InflateInvW.WCL (iset_head sT 0) ∧ ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      forall (hb : InflHdSA.hbufsA),
      forall (HBOF : A_infwHWE.hb_ofA HA (is_head ist) hd hb),
      forall (HCX : InflHdSA.hctxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG hb hd),
      forall (HFT : ZiHdKept.hfit hd),
      forall (HR6 : InflHdSA.hrepA6 m' hp hb hd),
      forall (C : InflCtx6a.ictxA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)),
      forall (FP : InflCtx6a.IAFP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG),
      forall (HM : InflA_En5a.CMEMA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) m'),
      forall (HX : InflCtx6a.LXA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (Hmode : HEAD <= is_mode sT <= MEM),
      forall (FKP : InflA_CallB.fkpA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) RNG flagp),
      forall (KEEP : ∀ (M2 : mem) (g' : gz_header) (put1 : Z), put1 <= out_cap → (∀ x : Z, InflHdSA.hfpA6 hp hb g' x → InflHdSA.hfpA6 hp hb hd x) → (∀ x : word, ¬ InflA_CallAh.bodyXAH (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) hb g' (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M2 x = m' x) → (∀ x : word, m' x ≠ @None byte → M2 x ≠ @None byte) → InflA_CallB.fkfA (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) M2 flagp ∧ Ck6aStmt.ck_tabs_shz0 M2),
      forall (W15 : @arr_len Z (is_window sT) <= 2 ^ 15),
      forall (WSW : 0 < @arr_len Z (is_window sT) → CalleeF6a.win_shad_rng RNG W (@arr_len Z (is_window sT))),
      forall (WSO : ∀ P n : Z, outp <= P → P + n <= outp + out_cap → 0 < n → CalleeF6a.win_shad_rng RNG P n),
      forall (HPC : outp + out_cap <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - InflCtx6a.IA_CSTK ∨ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= outp),
      forall (UIs : InflateInvC.UIc (iset_head sT 0)),
      forall (WCLs : InflateInvW.WCL (iset_head sT 0)),
      forall (WSH : ∀ x : word, shadow_of F <= @bv_unsigned 64 x < shadow_of F + 8 → m' x ≠ @None byte),
      let v : InflCtx6a.icvA := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp in
      let vB : InflCtx6a.icvA := A_infwK.icv_lbA v (FKBo0 F :: L0) in
      forall (CM : InflA_CallH.callmA vB (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} [0; 0; 0; 0]),
      forall (rhF8 : ABase.al_fake L mod 8 = 0),
      forall (rhBKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (rhBKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (rhIV : ZiRepA.isk_invA sT S W pv),
      forall (rhH0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (rhSZ : stk_shz0 Segs6a.s6a_segs m' (InflCtx6a.ca_CSP (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp)) InflCtx6a.IA_CSTK),
      forall (rhHPm : @A_infwHPA.HPI rc AI vB RNG m'),
      forall (rhPUT : 0 <= ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))),
      forall (rhHFB : @Forall (Z * Z) (λ iv : Z * Z, A_infwHPA.inblkI (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) iv.1 (iv.2 - iv.1)) (A_infwHPA.hfp_ivlsA hp hb hd)),
      forall (rhHPK : InflA_CallAh.hpkAH vB (@A_infwHPA.HPI rc AI) hb RNG m' hd (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))))),
      forall (sJ0 : inflate_state),
      forall (cJ0 : icall),
      forall (rJ0 : iregs),
      let r1 : iregs := InflCallC.rpad rJ0 in
      let wJ : iw := {| w_s := sJ0; w_c := InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0); w_r := r1 |} in
      forall (ELU : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sJ0; w_c := cJ0; w_r := rJ0 |})),
      forall (ELJ : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, wJ)),
      forall (Esz : sz = mul32 (shl32 1 (is_wbits sJ0)) 1),
      forall (EDEN : (HarnessFacts.inflate_p ivar_16 (@None (Prog.blk * (Z → Z))) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = (iset_mode (Infl6B.sR sJ0 rJ0) MEM, zret_of_icall (Infl6B.cR cJ0 rJ0) Z_MEM_ERROR)),
      forall (EGRT : ∀ (b : Prog.blk) (g0 : Z → Z), (HarnessFacts.inflate_p ivar_16 (@Some (Prog.blk * (Z → Z)) (b, g0)) (iset_head sT 0) {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} (InflCtx6a.ca_flush vB)).1 = HarnessFacts.leave_tail (InflCtx6a.ca_flush vB) (HarnessFacts.uw_core (HarnessFacts.uw_fresh (Infl6B.sR sJ0 rJ0) b g0) (ic_outbuf (Infl6B.cR cJ0 rJ0)) (ic_next_out (Infl6B.cR cJ0 rJ0)) (wrap32 (ir_out rJ0 - ic_avail_out (Infl6B.cR cJ0 rJ0)))) (Infl6B.cR cJ0 rJ0) rJ0),
      forall (LRJ : InflateInv.LRNGq (InflCtx6a.ca_NI vB) (InflCtx6a.ca_NO vB) (InflCtx6a.ca_WN vB) (InflCtx6a.ca_TOT0 vB) wJ),
      forall (SIJ : InflateInv.sinv sJ0),
      forall (x' : InflateHead.hw),
      forall (EQH : InflateHead.inf_loop_h ivar_16 flush (InflatePHead.whd (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) hp, hd) = (InflateArms.SLeave, x')),
      forall (Lh : Z),
      forall (EWL : InflatePHead.whd x'.1 0 = InflateHmBridge.wl wJ Lh),
      forall (HLen : Lh = is_length sJ0 ∨ InflateHmBridge.live_mode (is_mode sJ0) = false ∧ 0 <= Lh < 2 ^ 32),
      forall (HLXJ : InflCtx6a.LXA vB (InflatePHead.whd x'.1 0)),
      forall (HLSJ : InflCtx6a.same_blocksA (w_s (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))) (w_s (InflatePHead.whd x'.1 0))),
      let sl : inflate_state := InflA_CallG.slA (InflatePHead.whd x'.1 0) in
      forall (EWBJ : is_window_blk sl = @None Prog.blk),
      forall (HWB : W = 0),
      forall (HWN : @arr_len Z (is_window sT) = 0),
      forall (EWS : is_wsize sl = 0),
      forall (EWH : is_whave sl = 0),
      forall (EWX : is_wnext sl = 0),
      forall (EWL0 : @arr_len Z (is_window sl) = 0),
      forall (W815 : 8 <= is_wbits sl <= 15),
      forall (WDWJ : InflateIeq.WDW sl),
      forall (CP1 : 0 <= ir_out r1 - ir_left r1 < 2 ^ 31),
      let put1 : Z := ir_put r1 in
      forall (CP2 : ir_out r1 - ir_left r1 <= put1),
      forall (CP3 : 0 <= put1 <= out_cap),
      forall (n0 rt : Z),
      forall (y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 : word),
      forall (M4 : mem),
      forall (MSU : mstepsF Segs6a.s6a_segs RNG (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} R (SymEx2Expr.zw InflA_En1a.en_SMRET) m' Segs6a.s6a_rom) (@PropExec.mkst {| ZiInflRHU.OP.fp_regs := FR; ZiInflRHU.OP.fp_csr := fc |} (mkR (SymEx2Expr.zw InflA_Lv5a.lv5_RU) (SymEx2Expr.zw (InflCtx6a.ca_CSP vB)) (PropExec.getr (InflCtx6a.ca_R0 vB) 3) (PropExec.getr (InflCtx6a.ca_R0 vB) 4) y5 y6 y7 (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) (SymEx2Expr.zw (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (InflCtx6a.ca_P0 vB + put1)) (SymEx2Expr.zw (ir_out r1 - ir_left r1)) y13 y14 y15 y16 y17 (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) y28 y29 y30 y31) (SymEx2Expr.zw AddrA.f_updatewindow) M4 Segs6a.s6a_rom)),
      let cl : icall := InflA_CallG.clA vB (InflatePHead.whd x'.1 0) in
      let rU : iregs := irset_ret (irset_next r1 n0) rt in
      forall (HM4 : InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} M4),
      forall (BK4 : ∀ x : word, ¬ InflA_CallAh.bodyXAH vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → M4 x = m' x),
      forall (GR4 : ∀ x : word, m' x ≠ @None byte → M4 x ≠ @None byte),
      forall (FKF4 : InflA_CallB.fkfA vB M4 flagp),
      forall (CKT4 : Ck6aStmt.ck_tabs_shz0 M4),
      forall (BK04 : ∀ x : word, ¬ InflA_CallAh.bodyXAH0 vB hb x'.2 (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})))) put1 (@bv_unsigned 64 x) → InflCtx6a.scr_keepA vB (@bv_unsigned 64 x) → M4 x = m' x),
      forall (HHD : is_head (w_s x'.1) = InflCtx6a.ca_hd vB),
      forall (HRP : InflHdSA.hrepA6 M4 (InflCtx6a.ca_hd vB) hb x'.2),
      forall (HREL : ZiHdKept.hrel hd x'.2),
      forall (EW1h : InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflatePHead.whd (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) (is_head sT)),
      forall (ELUs : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB) (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := iset_head sJ0 (is_head sT); w_c := cJ0; w_r := rJ0 |})),
      forall (EWRJ : is_window_blk (Infl6B.sR sJ0 rJ0) = @None Prog.blk),
      forall (LNWJ : HarnessFacts.leave_need (InflCtx6a.ca_flush vB) (Infl6B.sR sJ0 rJ0) (Infl6B.cR cJ0 rJ0) rJ0 = true),
      forall (Ui : InflateInvC.UIc (iset_head ist 0)),
      forall (WCi : InflateInvW.WCL ist),
      forall (GRG : InflateHmBridge.RG (InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})).2),
      forall (Esz' : sz = mul32 (shl32 1 (is_wbits sl)) 1),
      forall (wh wp : iw),
      forall (hd1 : gz_header),
      forall (ELi : InflateArms.inf_loop ivar_16 flush (A_infwWm.HB.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
      forall (SRL : A_infwWm.HB.srel wh wp),
      forall (NNi : HarnessFacts.leave_need flush (w_s (RESTORE wp)) (w_c (RESTORE wp)) (w_r (RESTORE wp)) = true),
      forall (WNi : is_window_blk (w_s (RESTORE wp)) = @None Prog.blk),
      forall (EALL : ∀ g : zghost, @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd g = @Prog.MRet (inflate_state * ZRet * gz_header * zghost) (A_infwWm.HB.lv_fin flush wh (A_infwWm.HB.lv_so flush wh (A_infwWm.HW.hk_ans G0 g)), hd1, A_infwWm.HW.hk_after req_fa (shl32 1 (is_wbits sl)) 1 g)),
      forall (EP : @InflateHead.inflate_hm ivar_16 zghost (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd (A_infwWm.g0A d) = @sbind zghost (option inflate_state) (inflate_state * ZRet * gz_header) (@Inflate.updatewindow zghost (hooksD req_fa G0) sl (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)) (λ so : option inflate_state, @sret zghost (inflate_state * ZRet * gz_header) (A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 so)) (A_infwWm.g0A d)),
      forall (EW1 : InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}))),
      forall (HcI0 : Inflate.inflateStateCheck ist = false),
      forall (HDx : hd1 = x'.2),
      forall (HLT : ∀ a : option (Prog.blk * (Z → Z)), let s := (A_infwHWt.HB.lv_fin flush wh (A_infwHWt.HB.lv_so flush wh a)).1 in InflateIeq.live_length s = true ∨ InflateIeq.hlen_live (is_mode s) = true → is_length s = is_length (w_s x'.1)),
      forall (LXh : is_length (w_s x'.1) = Lh),
      forall (LRG : 0 <= Lh < 2 ^ 32),
      forall (RSV : AMalloc_iface.aresv_ok L RESV),
      forall (HCI : A_hookStmt.hook_ciA (@AMalloc_iface.aci rc AI)),
      forall (AEF : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m d),
      forall (SCH : 0 <= @d_sched32 aptrA zt zobj d < 2 ^ 32),
      forall (AN0 : 0 <= @d_alloc_n aptrA zt zobj d),
      forall (AN1 : @d_alloc_n aptrA zt zobj d + 1 < 2 ^ 31),
      forall (CFG : @Forall Z (λ b : Z, 0 <= b < 256) (@d_cfg aptrA zt zobj d)),
      forall (BKS : ZRepA.grant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_self_blk sT) S ZiRepA.IS_SIZE_A),
      forall (BKW : ZRepA.ogrant_atA (ZRepA.hka_hdr ZRepA.HKA_FA) (LibRepA.bmapA (@d_blocks aptrA zt zobj d) LBL) (is_window_blk sT) W (@arr_len Z (is_window sT))),
      forall (IV : ZiRepA.isk_invA sT S W pv),
      forall (S16 : S mod 16 = 0),
      forall (SIMG : AddrA.img_hi <= S),
      forall (S47 : S + 7176 <= 2 ^ 47),
      forall (SAM : amem_rng S 7176),
      forall (PIMG : AddrA.img_hi <= pv),
      forall (PAM : amem_rng pv 112),
      forall (WIFF : W = 0 ↔ is_window_blk sT = @None Prog.blk),
      forall (WFACT : W ≠ 0 → 0 <= is_wbits sT <= 23 ∧ @arr_len Z (is_window sT) = 2 ^ is_wbits sT ∧ W mod 16 = 0 ∧ AddrA.img_hi <= W ∧ W + @arr_len Z (is_window sT) <= 2 ^ 47 ∧ amem_rng W (@arr_len Z (is_window sT))),
      forall (FLB : @ABase.ablk rc flagp (flagp + 1)),
      forall (FLT : flagp + 1 <= @ATOP rc),
      forall (FLR1 : ABase.al_fake L + 4096 <= flagp < ABase.al_fake L + 36864),
      forall (FFL : ABase.al_fake L + 36864 <= F),
      forall (FFH : F + AFake_iface.fk_fsize 0 <= ABase.al_fake L + AFake_iface.FAKESZ),
      forall (ALF : ABase.AIMG_HI <= ABase.al_fake L),
      forall (AFT : ABase.al_fake L + 11571200 <= @ATOP rc),
      forall (ALo : 140735332483072 <= @ATOP rc),
      forall (EKS : AFake_iface.FAKESZ = 11571200),
      forall (FG : @A_infwX1.fgeoA rc L),
      forall (XL : A_infwX1.xlayA L (@bv_unsigned 64 sp) F flagp),
      forall (FAT : F + 64 <= @ATOP rc),
      forall (CWB : 0 <= InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) + InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) < 2 ^ 63 ∧ (InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) = 0 ∨ 0 < InflCtx6a.ca_WN (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) <= 2 ^ 23 ∧ 0 < InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) ∧ InflCtx6a.ca_WB (A_infwHWE.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L hp) mod 16 = 0)),
      forall (PU : 0 <= put1 <= out_cap),
      forall (WN0 : 0 <= @arr_len Z (is_window sT)),
      forall (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA),
      forall (BS : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) S ZiRepA.IS_SIZE_A),
      forall (BP : A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) pv 112),
      forall (BO : 0 < out_cap → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) outp out_cap),
      forall (BW : 0 < @arr_len Z (is_window sT) → A_infwX5.inblkA (FKBo0 F :: @map ablk3 ablock to_ablock (LB ++ LBL) ++ FK) W (@arr_len Z (is_window sT))),
      forall (LOSP' : lo + 17152 <= @bv_unsigned 64 sp),
      forall (SPH : @bv_unsigned 64 sp <= 2 ^ 47),
      forall (APART : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 36864 → ¬ S <= a < S + 7176 ∧ ¬ pv <= a < pv + 112 ∧ ¬ outp <= a < outp + out_cap ∧ ¬ W <= a < W + @arr_len Z (is_window sT)),
      forall (SUBR : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → MemRel.in_franges RGE x),
      forall (RECAP : ∀ x : Z, InflHdSA.hfpA6 hp hb x'.2 x → ¬ ABase.al_fake L + 88 <= x < ABase.al_fake L + 36864),
      let MP : mem := A_infwHJRp.patchA hp hb x'.2 m' M4 in
      forall (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (@bv_unsigned 64 sp) pv S inp outp W (@zlength Z inb) out_cap (@arr_len Z (is_window sT)) flush (zs_total_out z) F L L0 put1 m' MP),
      forall (HDS0 : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → MP (wa a) = m' (wa a)),
      forall (FLS0 : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → MP (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (HDS : ∀ a : Z, ABase.al_fake L + 88 <= a < ABase.al_fake L + 97 → M4 (wa a) = m' (wa a)),
      forall (FLS : ∀ c pos : Z, 0 <= c < AFake_iface.FK_NCLS → 0 <= pos < AFake_iface.fk_nframes c → M4 (wa (AFake_iface.fk_flag L c pos)) = m' (wa (AFake_iface.fk_flag L c pos))),
      forall (IMGR : ∀ a : Z, a < AddrA.img_hi → ¬ MemRel.in_franges RGE a),
      forall (GR4P : ∀ x : word, m' x ≠ @None byte → MP x ≠ @None byte),
      forall (GRPM : ∀ x : word, MP x ≠ @None byte → M4 x ≠ @None byte),
      forall (FRMP : ∀ x : word, ¬ InflA_CallF.bodyXA vB 0 put1 (@bv_unsigned 64 x) → ¬ W <= @bv_unsigned 64 x < W + @arr_len Z (is_window sT) → MP x = m' x),
      forall (TBh : ∀ b : ablk3, @In ablk3 b (LB ++ LBL) → @In ablock (to_ablock b) L0),
      forall (HEAP4P : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) MP),
      forall (HEAP4 : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) M4),
      forall (GRM : ∀ x : word, m x ≠ @None byte → M4 x ≠ @None byte),
      forall (STK4 : stk psegs M4 lo (@bv_unsigned 64 sp)),
      forall (KA : MemRel.agree_out (A_infwX1.xbigA L (@bv_unsigned 64 sp) (InflCtx6a.fa_ofA (@bv_unsigned 64 sp)) S pv outp put1 W (@arr_len Z (is_window sT))) m MP),
      forall (FAB : @bv_unsigned 64 sp - 640 - 31 <= InflCtx6a.fa_ofA (@bv_unsigned 64 sp) <= @bv_unsigned 64 sp - 640 ∧ InflCtx6a.fa_ofA (@bv_unsigned 64 sp) mod 32 = 0),
      forall (WMA4 : wmono psegs m M4),
      forall (WIMG : 0 < @arr_len Z (is_window sT) → AddrA.img_hi <= W),
      forall (d' : DS),
      forall (st' : PStateA),
      forall (RNG' : footprint),
      forall (m3 : mem),
      forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
      forall (nb : list (N * (aptrA * Z))),
      forall (NL : list ablock),
      forall (FPL : ITreeAU2.fp_le RNG RNG'),
      forall (ED : d' = @sd_alloc_n aptrA zt zobj (@sd_blocks aptrA zt zobj d (nb ++ @d_blocks aptrA zt zobj d)) (m32 (@d_alloc_n aptrA zt zobj d + 1))),
      forall (HEAP3 : AHEAPa L RNG' (psa_m st') (NL ++ FKBo0 F :: L0) m3),
      forall (SO3 : psa_so st' = psa_so s),
      forall (AEF3 : @aef_cells zt zobj psegs PAEF_BLOCK PAEF_EXT m3 d'),
      forall (MI3 : mem_inv psegs m3),
      forall (RT3 : RtCellsA.rt_cellsA m3),
      forall (STK3 : stk psegs m3 lo (InflCtx6a.ca_CSP vB)),
      forall (FR3 : ∀ a : Z, 0 <= a < 2 ^ 64 → @AMalloc_iface.aclient_addr rc (@AMalloc_iface.aci rc AI) (FKBo0 F :: L0) (InflCtx6a.ca_CSP vB) a → ¬ A_hookStmt.hook_XA a → ¬ InflCtx6a.ca_S vB + 68 <= a < InflCtx6a.ca_S vB + 96 → ¬ shadow_of (InflCtx6a.ca_CSP vB - InflCtx6a.IA_CSTK) <= a < shadow_of (InflCtx6a.ca_CSP vB) → A_infwUwc.eqonUA M4 m3 a),
      forall (CASE : nb = [] ∧ NL = [] ∧ InflCtx6a.LMEMA vB {| w_s := sl; w_c := cl; w_r := rU |} m3),
      forall (FP' : InflCtx6a.IAFP vB RNG'),
      forall (FKP' : InflA_CallB.fkpA vB RNG' flagp),
      forall (HBL : @A_infwX4.hblA rc L0 F flagp),
      forall (APS : S + 7176 <= F ∨ F + 64 <= S),
      forall (FLagb : AddrA.img_hi <= flagp < 2 ^ 63),
      forall (FKF3 : InflA_CallB.fkfA vB m3 flagp),
      forall (RECB : ∀ a : Z, hfpA HA (is_head ist) hd a → 0 <= a < 2 ^ 64 ∧ ABase.in_block (FKBo0 F :: L0) a ∧ AddrA.img_hi <= a ∧ ¬ S <= a < S + 7176 ∧ ¬ MemRel.in_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] a ∧ ¬ shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp) - 16384) <= a < shadow_of (InflCtx6a.fa_ofA (@bv_unsigned 64 sp))),
      evtF psegs RNG' (@infw_postA rc AI ra sp gp (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L RNG d s LB LBL FK HA lo pv inp outp out_cap hp inb ist hd m (A_infwWm.kfWA flush wh hd1 (@d_alloc_n aptrA zt zobj d) G0 (@None inflate_state), d') st' RNG') (MS (mkR (wz InflA_Lv5a.lv5_RU) (wz (InflCtx6a.ca_CSP vB)) (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) t0' t1' t2' (wz (InflCtx6a.ca_sp vB)) (wz (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB))) (wz 1) a1' a2' a3' a4' a5' a6' a7' (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1)) (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26 (SymEx2Expr.zw (ir_have r1)) t3' t4' t5' t6') FR (ret_pc (wz InflA_Lv5a.lv5_RU)) fc (@None word) m3 (seg_rom psegs)).
  Proof.
    intros L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo L0 SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT RGE HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW flagp RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH v vB CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 r1 wJ ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ sl EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 put1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU cl rU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi GRG Esz' wh wp hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP MP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' nb NL FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 CASE FP' FKP' HBL APS FLagb FKF3 RECB.
        destruct CASE as (-> & -> & HM3).
        cbn [app] in HEAP3.
        change (ret_pc (wz InflA_Lv5a.lv5_RU)) with (ret_pc (Z_to_bv 64 InflA_Lv5a.lv5_RU)).
        rewrite (ret_pc_even InflA_Lv5a.lv5_RU) by (unfold InflA_Lv5a.lv5_RU; first [lia | reflexivity]).
        match goal with |- evtF _ _ _ (MS ?Rg _ _ _ _ _ _) => set (RL := Rg) end.
        pose proof LRJ as LRJ'. apply InflateInv.LRNGq_iff in LRJ'. destruct LRJ' as (_ & _ & RIJ & _ & _).
        destruct RIJ as (_ & _ & _ & _ & RLf0 & _ & _ & (RLo & RoN) & _).
        assert (Hlft : 0 <= ir_left rU < 2 ^ 31).
        { change (ir_left rU) with (ir_left r1). change (InflCtx6a.ca_NO vB) with out_cap in RoN. clear - RLf0 RLo RoN OCAP.
          lia. }
        destruct (@InflA_CallD.uw_ret_failA (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.mkFP FR fc) vB
                    (A_infwK.ictxA_lb v _ C) RNG' sl cl rU RL m3 flagp 1 FP' HM3 eq_refl
                    ltac:(change (InflCtx6a.ca_sp vB) with (bv_unsigned sp); exact SPL) FKF3 FKP'
                    ltac:(change (ir_put rU) with put1; change (InflCtx6a.ca_NO vB) with out_cap; exact PU)
                    (* zlib 1.4 (      's uw_ret_failA): seven register facts *)
                    Hlft ltac:(lia) ltac:(lia) eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl)
          as (RD & MSD & HM5 & D2 & D10 & Dsv & D3 & D4).
        set (M5 := CatExec.wbytes m3 (SymEx2Expr.zw (InflCtx6a.ca_S vB + 8)) (Z_to_le_bytes 4 MEM)) in *.
        set (m2 := InflA_Lv7a.lv_memEF M5 (InflCtx6a.ca_NF vB) (shadow_of (InflCtx6a.ca_NF vB)) flagp) in *.
        (* the model: the denied result against the machine's MEM state *)
        rewrite ELi in GRG. cbn [snd] in GRG.
        assert (HI : ir_in rJ0 = InflCtx6.cv_NI (InflFr6a.iaU vB) - 4).
        { pose proof LRJ as LRJ2. apply InflateInv.LRNGq_iff in LRJ2. destruct LRJ2 as (_ & _ & RI2 & _ & _).
          destruct RI2 as (_ & _ & _ & _ & _ & _ & Rin & _).
          change (InflCtx6.cv_NI (InflFr6a.iaU vB)) with (InflCtx6a.ca_NI vB).
          assert (E : ir_in r1 = ir_in rJ0 + 4) by reflexivity. clear - Rin E. lia. }
        assert (HO : 0 <= ir_out rJ0 - ir_left rJ0 < 2 ^ 32)
          by (change (ir_out rJ0) with (ir_out r1); change (ir_left rJ0) with (ir_left r1); clear - CP1; lia).
        destruct (A_infwWDm.w_deny_modelA (InflFr6a.iaU vB) ist sT (mkZCall inb out_cap z) flush
                    (iset_head sJ0 (is_head sT)) cJ0 rJ0 wh wp hd1
                    (d_alloc_n d) G0 CARi ZC N4' SQ GRG ELi SRL NNi WNi ELUs HI HO) as (EXs & EXz & EXh & SQX & EZX).
        assert (HcI : Inflate.inflateStateCheck ist = false).
        { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso.
          unfold HarnessFacts.inflate_p in EASKi. rewrite Hc in EASKi. cbn in EASKi. discriminate EASKi. }
        destruct (A_infwHWm.w_deny_factsAh req_fa G0 ist (mkZCall inb out_cap z) flush hd wh wp hd1 _ CARi ZC N4'
                    HcI GRG ELi SRL NNi WNi EALL) as (CARX & RFX & IBX).
        unfold InflateResFacts.res_facts in RFX. cbn [zc_input zc_avail_out] in RFX.
        destruct RFX as (Rti & Rto & Rad & Rdt & _ & Rcons & Rolen & Rbytes).
        destruct (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0 None) as [[istX zrX] hdX] eqn:EX.
        cbn [fst snd] in EXs, EXz, EXh, SQX, EZX.
        (* the return state *)
        exists (@PropExec.mkst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.mkFP FR fc) RD
                  (SymEx2Expr.zw (Z.land (bv_unsigned (getr (InflCtx6a.ca_R0 vB) 1)) (-2))) m2 Segs6a.s6a_rom).
        split; [exact MSD|].
        (* ---- the post ---- *)
        unfold infw_postA. cbn beta iota.
        split; [exact FPL|].
        pose proof (RegsFull.msteps_rfull Segs6a.s6a_segs _ _ (mstepsF_msteps Segs6a.s6a_segs RNG' _ _ MSD)
                      ltac:(unfold RL; apply RegsFull.rfull_mkR)) as HRD.
        cbn [ms_regs PropExec.mkst] in HRD.
        destruct HRD as (z1 & z2 & z3 & z4 & z5 & z6 & z7 & z8 & z9 & z10 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z18
                         & z19 & z20 & z21 & z22 & z23 & z24 & z25 & z26 & z27 & z28 & z29 & z30 & z31 & ERD).
        subst RD.
        (* the exit registers: the saved ones read back, sp, gp / tp, a0 = Z_MEM_ERROR *)
        destruct (BridgeKit.getr_mkR z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23
                    z24 z25 z26 z27 z28 z29 z30 z31)
          as (g1 & g2 & g3 & g4 & g5 & g6 & g7 & g8 & g9 & g10 & g11 & g12 & g13 & g14 & g15 & g16 & g17 & g18 & g19
              & g20 & g21 & g22 & g23 & g24 & g25 & g26 & g27 & g28 & g29 & g30 & g31).
        destruct (BridgeKit.getr_mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          as (h1 & h2 & h3 & h4 & h5 & h6 & h7 & h8 & h9 & h10 & h11 & h12 & h13 & h14 & h15 & h16 & h17 & h18 & h19
              & h20 & h21 & h22 & h23 & h24 & h25 & h26 & h27 & h28 & h29 & h30 & h31).
        change (InflCtx6a.ca_R0 vB) with (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) in Dsv.
        assert (E1 : z1 = ra) by (svW Dsv 1 632 g1 h1).
        assert (E8 : z8 = s0) by (svW Dsv 8 624 g8 h8).
        assert (E9 : z9 = s1) by (svW Dsv 9 616 g9 h9).
        assert (E18 : z18 = s2) by (svW Dsv 18 608 g18 h18).
        assert (E19 : z19 = s3) by (svW Dsv 19 600 g19 h19).
        assert (E20 : z20 = s4) by (svW Dsv 20 592 g20 h20).
        assert (E21 : z21 = s5) by (svW Dsv 21 584 g21 h21).
        assert (E22 : z22 = s6) by (svW Dsv 22 576 g22 h22).
        assert (E23 : z23 = s7) by (svW Dsv 23 568 g23 h23).
        assert (E24 : z24 = s8) by (svW Dsv 24 560 g24 h24).
        assert (E25 : z25 = s9) by (svW Dsv 25 552 g25 h25).
        assert (E26 : z26 = s10) by (svW Dsv 26 544 g26 h26).
        assert (E27 : z27 = s11) by (svW Dsv 27 536 g27 h27).
        assert (E2 : z2 = sp)
          by (rewrite <- g2, D2; change (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) with (Z_to_bv 64 (bv_unsigned sp));
              apply Z_to_bv_bv_unsigned).
        unfold RL in D3, D4.
        (* zlib 1.4: the registers at lv5_RU are read off the goal (no register is named here) *)
        lazymatch eval unfold RL in RL with
        | mkR ?q1 ?q2 ?q3 ?q4 ?q5 ?q6 ?q7 ?q8 ?q9 ?q10 ?q11 ?q12 ?q13 ?q14 ?q15 ?q16 ?q17 ?q18 ?q19 ?q20 ?q21
              ?q22 ?q23 ?q24 ?q25 ?q26 ?q27 ?q28 ?q29 ?q30 ?q31 =>
            destruct (BridgeKit.getr_mkR q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 q15 q16 q17 q18 q19 q20 q21 q22
                        q23 q24 q25 q26 q27 q28 q29 q30 q31) as (_ & _ & l3 & l4 & _)
        end.
        assert (E3 : z3 = gp) by (rewrite <- g3, D3, l3; exact h3).
        assert (E4 : z4 = wz RATP_A) by (rewrite <- g4, D4, l4; exact h4).
        assert (EZR : zr_rc zrX = Z_MEM_ERROR) by (rewrite EXz; reflexivity).
        assert (E10 : z10 = wz (zr_rc zrX)) by (rewrite <- g10, D10, EZR; apply SymEx2Expr.zw_mod).
        pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
        pose proof (ret_pc_even (bv_unsigned ra) ltac:(clear - RR; lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.   (*       pruned as l.1133 (2.7 s u) *)
        (*      (as A_infwHJRp): the getr / D-facts are spent; the subst then rewrites RUN only (smaller Qed) *)
        clear g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 g15 g16 g17 g18 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 g30 g31
              Dsv D2 D3 D4 D10.
        subst z1 z2 z3 z4 z8 z9 z10 z18 z19 z20 z21 z22 z23 z24 z25 z26 z27.
        subst hdX.
        (* ---- the return memory m2: m3 -> M5 (mode := MEM at S + 8) -> m2 (the epilogue) ---- *)
        pose proof (IbPostA.sh_rng F) as RF.
        assert (FB : 0 <= F /\ F + 8 <= 2 ^ 64 /\ 0 <= shadow_of F /\ shadow_of F + 8 <= 2 ^ 64 /\ 0 <= flagp
                     /\ flagp + 1 <= 2 ^ 64) by (clear - F0 FHI AFT AHI EKS RF FLagb; lia).
        assert (AG5 : MemRel.agree_out [(S + 8, 4)] m3 M5).
        { unfold M5. change (InflCtx6a.ca_S vB) with S.
          apply MemRel.agree_out_wbytes; [apply MemRel.agree_out_refl | clear - SIMG; lia
                                          | rewrite Mem.length_Z_to_le_bytes; clear - S47; lia |].
          rewrite Mem.length_Z_to_le_bytes. intros x Hx. cbn [MemRel.in_franges]. left. cbn in Hx. clear - Hx; lia. }
        assert (G5 : forall x, m3 x <> None -> M5 x <> None) by (intros x H; unfold M5; apply StoreOk.wbytes_grows; exact H).
        pose proof (A_infwX1.lv_memEF_agree M5 F (shadow_of F) flagp ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)
                      ltac:(apply FB) ltac:(apply FB) ltac:(apply FB)) as AG3.
        pose proof (A_infwX1.lv_memEF_grows M5 F (shadow_of F) flagp) as GR3.
        pose proof (A_infwX1.lv_memEF_flag M5 F (shadow_of F) flagp FLagb) as FL0.
        change (InflA_Lv7a.lv_memEF M5 F (shadow_of F) flagp) with m2 in AG3, GR3, FL0.
        assert (AG2 : MemRel.agree_out ([(S + 8, 4)] ++ [(F, 8); (shadow_of F, 8); (flagp, 1)]) m3 m2).
        { apply (MemRel.agree_out_trans _ m3 M5 m2).
          - apply (MemRel.agree_out_weaken _ _ m3 M5 AG5). intros x Hx. cbn [app MemRel.in_franges] in Hx |- *.
            clear - Hx; lia.
          - apply (MemRel.agree_out_weaken _ _ M5 m2 AG3). intros x Hx. cbn [app MemRel.in_franges] in Hx |- *.
            clear - Hx; lia. }
        assert (WM2 : wmono psegs m3 m2) by exact (ShadowKitA.wmono_grow psegs m3 m2 (fun x H => GR3 x (G5 x H))).
        assert (WXS : forall a, MemRel.in_franges [(S + 8, 4)] a -> S <= a < S + 7176)
          by (intros a0 H0; cbn [MemRel.in_franges] in H0; clear - H0; lia).
        (* LMEMA at M5 (the MEM state) and at M4 *)
        pose proof HM5 as HM5'.
        destruct HM5' as [Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Lzs5 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lsh5 Lrt5
                          Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5].
        pose proof Lsh5 as (Ss5 & Sz5 & Si5 & Sp5 & Sw5 & Slf5 & Sdf5 & Sor5 & Shb5 & Sstk5).
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk5.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk5.
        pose proof HM4 as HM4'.
        destruct HM4' as [_ _ _ _ _ _ _ _ _ _ _ _ _ _ Lsh4 _ _ _ _ _ _ _ _ _ _].
        pose proof Lsh4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & Sstk4).
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in Sstk4.
        unfold StackA.stk_shz0, InflCtx6a.IA_CSTK in Sstk4.
        change (InflCtx6a.ca_sp vB) with (bv_unsigned sp) in LmapF5.
        change (InflCtx6a.ca_NF vB) with F in LmapN5. unfold InflCtx6a.IA_NFR in LmapN5.
        change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)) in STK3.
        (* the callees' stack shadow is zero at m2 *)
        destruct FAB as (FAB1 & FAB2).
        destruct (IbPostA.mod_ex (InflCtx6a.fa_ofA (bv_unsigned sp)) 32 ltac:(clear; lia) FAB2) as (qa & Eqa).
        pose proof (IbPostA.sh_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384)) as RA.
        assert (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384) = 2048).
        { replace (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) with (8 * (4 * qa - 2048)) by (clear - Eqa; lia).
          change 16384 with (8 * 2048). apply IbPostA.nshz_al8; clear - Eqa FAB1 LOSP' ATL ALo; lia. }
        assert (ZC5 : shz0 psegs m2 (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
        { apply (ShadowE1.shz0_agree psegs _ M5 m2 _ _ AG3); [| exact Sstk5].
          intros y Hy D. rewrite E2048 in Hy. cbn [MemRel.in_franges] in D.
          unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI,
            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.KLS in FBK, FLB.
          clear - Hy D RA RF FBK FLB FAT ATL LOSP' FAB1 SPH ALo. lia. }
        (* M4's stack window shadow (case R's x_stz at M' = m2 = M4) *)
        assert (OAMp : 0 < put1 -> amem_rng outp put1) by (intros _; clear - OAM PU; unfold amem_rng in *; lia).
        assert (WAM : 0 < arr_len (is_window sT) -> amem_rng W (arr_len (is_window sT)))
          by (intros H; exfalso; clear - H HWN; lia).
        change (768 + 16384) with 17152 in STZ.
        (* the stack's shadow at M4: case W's at the patched memory, moved off the record's ranges (as case G) *)
        assert (AGP : MemRel.agree_out RGE M4 MP).
        { intros x Hx. unfold MP. apply A_infwHX2.patchA_off. intros B. exact (Hx (SUBR _ B)). }
        assert (AGP' : MemRel.agree_out RGE MP M4).
        { intros x Hx. unfold MP. symmetry. apply A_infwHX2.patchA_off. intros B. exact (Hx (SUBR _ B)). }
        assert (RGAM : forall r, In r RGE -> amem_rng (fst r) (snd r))
          by (intros r Hr; exact (proj1 (proj2 (HRNG HI0 r Hr)))).
        assert (RGSH : forall P n, amem_rng P n -> 0 < n -> MemRel.disj_franges RGE (shadow_of P) (Z.of_nat (nshz P n))).
        { intros P n AP0 N0 y Hy Hin. destruct (InflHdFrA.in_franges_In RGE y Hin) as (b & k & Hi & Hr).
          exact (InflHdFrA.client_not_shadow P n b k y AP0 (RGAM (b, k) Hi) N0 Hr Hy). }
        assert (AMCS : amem_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
        { pose proof (InflCtx6a.ia_am _ C) as (AMC & _). unfold v in AMC.
          cbn [A_infwHJRe.infw_cvAh A_infwEntry.infw_cvA InflCtx6a.ca_CSP InflCtx6a.ca_sp] in AMC.
          unfold InflCtx6a.IA_CSTK in AMC. exact AMC. }
        assert (Sstk4P : shz0 psegs MP (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384)
          by exact (ShadowE1.shz0_agree psegs _ M4 MP _ _ AGP (RGSH _ _ AMCS ltac:(clear; lia)) Sstk4).
        pose proof (A_infwX1.x_stz L m MP MP (bv_unsigned sp) lo F flagp S pv outp put1 W (arr_len (is_window sT)) KA
                      (MemRel.agree_out_refl _ MP) STZ Sstk4P XL FG ATL HML LOSP' SAM PAM OAMp WAM) as Z4P.
        assert (AMST : amem_rng (bv_unsigned sp - 17152) 17152)
          by (unfold amem_rng; right; clear - HML LOSP' SPH; unfold HIGHMEM_LO in *; lia).
        assert (Z4 : stk_shz0 psegs M4 (bv_unsigned sp) 17152)
          by exact (ShadowE1.shz0_agree psegs _ MP M4 _ _ AGP' (RGSH _ _ AMST ltac:(clear; lia)) Z4P).
        (* the hbuf frame's cells at M5 *)
        pose proof FKF3 as FK3'. unfold InflA_CallB.fkfA in FK3'. change (InflCtx6a.ca_NF vB) with F in FK3'.
        destruct FK3' as (FN3 & _ & FL3).
        (* the stack, the runtime cells, the image invariant (case R's x_misc at m = M5) *)
        pose proof (A_infwWX.wx_stk m3 M5 M5 lo (InflCtx6a.fa_ofA (bv_unsigned sp)) (bv_unsigned sp) STK3 ILO G5 LmapF5
                      (fun x H => H) ltac:(clear - FAB1 LOSP'; lia) ltac:(clear - SPH; lia)) as STK5.
        destruct (A_infwX1.x_misc M5 M5 m2 lo (bv_unsigned sp) F flagp AG3
                    ltac:(intros x Hx; apply LmapN5; clear - Hx; lia) (fun x H => G5 x (FN3 x H)) (fun x H => G5 x (FL3 x H))
                    ltac:(unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.ablk,
                            OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in FBK; clear - FBK; lia)
                    ltac:(clear - FLagb; lia) Linv5 Lrt5 STK5 ILO GR3)
          as (MI2 & RT2 & STK2).
        (* the frame rule's inputs *)
        pose proof (A_infwK.keep_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' MP KC (proj2 PU) HBL ATL LOSP' SPH) as KEEPX.
        assert (HCIr : forall iv, In iv (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) ->
                                  0 <= fst iv /\ snd iv <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI)
          by (intros iv Hiv; split; [exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv)
                                    | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv)]).
        assert (OBJ : forall a, (S <= a < S + 7176) \/ (pv <= a < pv + 112) \/ (outp <= a < outp + out_cap)
                                \/ (W <= a < W + arr_len (is_window sT)) \/ A_hookStmt.hook_XA a ->
                      infXA (LibRepA.bmapA (d_blocks d) LBL) HA pv ist outp out_cap hp (snd x') a).
        { pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
          destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
          intros a [Ha | [Ha | [Ha | [Ha | Ha]]]]; unfold infXA.
          - right; left. pose proof BKS as (blk & Eb & ESb & ENb). exists (is_self_blk ist), blk.
            split; [unfold LibRepA.inf_blksA; left; reflexivity|]. rewrite <- ESB0. split; [exact Eb|].
            unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ESb.
            unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. clear - Ha ESb ENb. lia.
          - left. unfold LibRepA.fp_strmA. exact Ha.
          - right; right; left. exact Ha.
          - exfalso. clear - Ha HWN. lia.
          - right; right; right; right. exact Ha. }
        assert (AF0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L
                      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 36864 <= 2 ^ 64)
          by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ALF; clear - ALF AFT AHI EKS; lia).
        (* ---- the model's MEM result against the machine's MEM state (the pads drop out) ---- *)
        { exact (hwj_cutD2 L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi wp GRG Esz' wh hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB1 FAB2 WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 HM3 FP' FKP' HBL APS FLagb FKF3 RECB RLf0 RLo RoN Hlft z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 zrX MSD HM5 HI HO istX EX EXs EXz SQX EZX HcI CARX Rti Rto Rad Rdt Rcons Rolen Rbytes IBX h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 h28 h29 h30 h31 l3 l4 EZR RR ERP RF FB AG5 G5 AG3 GR3 FL0 AG2 WM2 WXS Lrod5 Lsc5 Llens5 Lwork5 Lcodes5 Lwin5 Lin5 Lout5 Lzs5 Lfr5 Lputc5 Lnextc5 Loutc5 Lretc5 Lsh5 Lrt5 Linv5 Lawin5 LmapF5 LmapN5 LmapZ5 LmapS5 LmapP5 LmapW5 Lmapcs5 Ss5 Sz5 Si5 Sp5 Sw5 Slf5 Sdf5 Sor5 Shb5 Sstk5 Lsh4 Sstk4 qa Eqa RA E2048 ZC5 OAMp WAM AGP AGP' RGAM RGSH AMCS Sstk4P Z4P AMST Z4 FN3 FL3 STK5 MI2 RT2 STK2 KEEPX HCIr OBJ AF0). }
  Qed.

  Theorem inflate_HW_A : A_infwHWStmt.inflate_HW_stmtA AI RESV.
  Proof.
    unfold A_infwHWStmt.inflate_HW_stmtA.
    intros L RNG d s LB LBL FK HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      FR fc lo pv flush inp outp out_cap hp inb z ist hd junk
      PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ
      OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 ASKW.
    (* the twin srep_infA keeps in memory, and its header address hp (as A_infwH) *)
    pose proof SREP as (sT & SQP & S & W & h & SAt).
    (* zlib 1.4: the twin's relation is ZiSeqR.SEQr (SEQ and the same requested pair) *)
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zi.ZiSeqR.seqr_seq _ _ SQP) as SQ.
    pose proof SAt as (ZS & GA & _).
    assert (EhT : is_head sT = is_head ist).
    { destruct SQ as (ECh & _). unfold InflateIeq.icoreq in ECh. congruence. }
    pose proof HAT as HAT0. unfold head_atA in HAT.
    destruct (Z.eqb_spec (is_head ist) 0) as [E0|HI0]; [exfalso; exact (HP0 HAT)|].
    assert (Eh : h = hp).
    { unfold ZRepA.gzh_addrA in GA. rewrite EhT in GA.
      destruct (Z.eqb_spec (is_head ist) 0) as [E'|E']; [exfalso; exact (HI0 E')|].
      destruct GA as (_ & GA & _). rewrite HAT in GA. injection GA as <-. reflexivity. }
    subst h.
    change (nzW hp) in HP0. change (nzW (is_head ist)) in HI0.
    (* the call's model facts; the ask on ist, on the twin and on the head-erased twin; no SYNC entry *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4 & _).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm].
      repeat split; try exact INBB; lia. }
    assert (N4' : ZIface.zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    destruct (snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush)) as [sz|] eqn:EASKi;
      [| exfalso; exact (ASKW eq_refl)].
    clear ASKW.
    assert (NSY : is_mode ist <> SYNC).
    { intros HS. rewrite (A_infwJSp.inflate_p_syncA ivar_16 None ist (mkZCall inb out_cap z) flush HS ltac:(cbn; lia))
        in EASKi. discriminate EASKi. }
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ)
      as (EASK & (ZEQ & SQR) & EDT).
    assert (EASKT : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite EASK; exact EASKi).
    pose proof (InflatePHead.inflate_p_head ivar_16 None sT (mkZCall inb out_cap z) flush 0) as EHP.
    assert (EASKJ : snd (HarnessFacts.inflate_p ivar_16 None (iset_head sT 0) (mkZCall inb out_cap z) flush) = Some sz).
    { rewrite EHP. destruct (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) as [[sx zx] ax].
      exact EASKT. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & RGT & _).
    pose proof (A_ientX.car_twinX ist sT CARi SQ RGT) as CART.
    assert (CART0 : InflateCarDef.CAR (iset_head sT 0)) by exact CART.
    (* the machine: from A_INFLATE to __asan_stack_malloc_0's return (as A_infwJRp) *)
    pose proof PRE as (HEAP & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & RT & STK & ATL & HML & LOSP & SPT & SP16 & STZ
                       & TP & RAE & FRM0 & RLO & _ & RIMG & _).
    subst tp.
    assert (PVA : pv + 112 <= ATOP) by exact (in_blocks_atopW L RNG (psa_m s) (LB ++ LBL) FK m pv 112 HEAP PVB).
    pose proof (@ATOP_hi rc) as AHI.
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & PV0 & _).
    assert (UPV : bv_unsigned (wz pv) < 2 ^ 63)
      by (change (wz pv) with (SymEx2Expr.zw pv); rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (UFL : bv_unsigned (wz flush) <= 6)
      by (unfold Z_NO_FLUSH, Z_TREES in FLR; change (wz flush) with (SymEx2Expr.zw flush);
          rewrite SymEx2Expr.u_zw_small by lia; lia).
    assert (ILO : AddrA.img_hi <= lo) by (unfold HIGHMEM_LO in HML; lia).
    unfold INFW_STACK_A in LOSP, STZ.
    apply A_zallocA.implMDA_prefix.
    eapply evtF_eq; [| eapply (InflA_CallE.inf_entryA AI HSM0 _ m L RNG (psa_m s) (map to_ablock (LB ++ LBL) ++ FK)
                                (bv_unsigned sp) lo ra gp t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc ILO ATL ltac:(lia) SP16 SPL SPT UPV UFL
                                STK MI RT HEAP STZ SMF RLO RIMG AFK)].
    { rewrite Z_to_bv_bv_unsigned. reflexivity. }
    intros m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF
      KP.
    rewrite Z_to_bv_bv_unsigned in Csv.
    assert (FOK : A_infwEntry.infw_fkokA L F) by (split; [exact F0|]; split; [exact F64|]; split; [exact FBK|]; split; lia).
    (* the J6A world at the entry, the record's buffers (the H-W entry bridge, ENT-H without the ask) *)
    pose proof (ENTWH L RNG d s LB LBL FK HA m ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                  s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk sT S W None
                  PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP
                  INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT0 HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK
                  HP0 SQ NSY SAt) as EN.
    cbv zeta in EN.
    destruct (EN m' F AG KP GR MI' RT' STK' STZ' FOK HEAP' SHZ SHW RWF)
      as (hb & HBOF & HCX & HFT & HR6 & C & FP & HM & HX & Hmode & FKP & KEEP & W15 & WSW & WSO & HPC & UIs & WCLs & WSH).
    set (v := A_infwHJRe.infw_cvAh (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush
                (zs_total_out z) F L hp) in *.
    set (L0 := map to_ablock (LB ++ LBL) ++ FK) in *.
    set (vB := A_infwK.icv_lbA v (FKBo0 F :: L0)).
    set (flagp := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F) in *.
    assert (CM : InflA_CallH.callmA vB (iset_head sT 0) (mkZCall inb out_cap z) [0; 0; 0; 0]).
    { unfold InflA_CallH.callmA. cbn [vB A_infwK.icv_lbA v A_infwHJRe.infw_cvAh A_infwEntry.infw_cvA InflCtx6a.ca_NI
                                      InflCtx6a.ca_NO InflCtx6a.ca_TOT0 InflCtx6a.ca_WN zc_input zc_avail_out zc_strm].
      split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [exact UIs|]. split; [exact WCLs|]. split; [exact ZC|]. split; [lia|]. split; [lia|].
      split; [exact InflatePadOk.pad_bytes_zero | right; reflexivity]. }
    (* rH: HPI at __asan_stack_malloc_0's return memory, then the header loop's read-through premise *)
    assert (rhF8 : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L mod 8 = 0).
    { destruct (FGEO _ _ _ _ _ HEAP') as (G1 & _). clear - G1. Z.to_euclidean_division_equations; lia. }
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & (rhBKS & rhBKW) & _ & _ & rhIV & _).
    assert (rhH0 : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbv; discriminate).
    pose proof (InflA_En5a.cm_sh _ _ _ _ HM) as (_ & _ & _ & _ & _ & _ & _ & _ & rhSZ).
    pose proof (A_infwHPtop.HPI_entryA AI FHB FFA vB RNG
                  (psa_m s) LB LBL FK m m' lo eq_refl eq_refl eq_refl (A_infwK.ictxA_lb v _ C) HEAP' FOK FKA rhF8 AFK
                  eq_refl ATL HML LOSP SPT (A_infwHPtop.inblocks_of_grantA _ LB LBL _ _ S _ rhBKS rhH0) PVB
                  (fun _ => INBK) (fun H => proj1 (proj2 (OPOS H)))
                  (A_infwHPtop.win_okA _ LB LBL _ sT S W pv rhBKW rhH0 rhIV W15)
                  TLB TLE TDB TDE AG rhSZ) as rhHPm.
    assert (rhPUT : 0 <= ir_put (w_r (InflA_En5a.W1A (iset_head sT 0)
                                       (InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z)))))
      by (change (ir_put (w_r (InflA_En5a.W1A (iset_head sT 0)
                                  (InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z))))) with 0; apply Z.le_refl).
    pose proof (A_infwHPtop.hfp_inblkA HA (is_head ist) hp hd hb LB LBL FK F HAT HBOF
                  (fun r Hr => proj1 (HRNG HI0 r Hr))) as rhHFB.
    pose proof (A_infwHPtop.HPKH_ofA AI FSH FBLK vB RNG LB
                  LBL FK hb hd m' _ eq_refl FOK rhF8 rhHFB (A_infwK.ictxA_lb v _ C) rhHPm rhPUT) as rhHPK.
    (* the J6A run over the header loop to updatewindow's entry, at vB *)
    pose proof (@InflA_CallWbh.inflate_call_uwAh (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.mkFP FR fc) vB
                  (A_infwK.ictxA_lb v _ C) (A_infwHPA.HPI AI) (LOOPHTH _) HP0 (ADLER _) (CRC _) DISPATCH ENTRYC PADC hb
                  RNG (iset_head sT 0) (mkZCall inb out_cap z) [0; 0; 0; 0] None sz R m' flagp hd CM Hmode CART0 EASKJ
                  HRF (A_infwK.iafpA_lb v _ RNG FP) (A_infwK.cmemA_lb v _ (iset_head sT 0) _ m' HM) Csv WSH R2 R8 R9 R18 R21
                  R25 R10 R3 R4 F0 eq_refl eq_refl ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity) HX HCX HFT
                  HR6 KEEP rhHPK) as CU.
    destruct CU as (sJ0 & cJ0 & rJ0 & CU). cbv zeta in CU.
    set (wJ := mkW sJ0 (InflatePadObliv.cpad [0; 0; 0; 0] (InflCallC.cpad cJ0)) (InflCallC.rpad rJ0)) in *.
    destruct CU as (ELU & ELJ & Esz & EDEN & EGRT & LRJ & SIJ & HDR).
    destruct (InflateHead.inf_loop_h ivar_16 (InflCtx6a.ca_flush vB)
                (InflatePHead.whd (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z)))
                   (InflCtx6a.ca_hd vB), hd)) as [stop x'] eqn:EQH.
    cbv beta iota zeta in HDR.
    destruct HDR as (-> & (Lh & EWL & HLen) & HLXJ & HLSJ & EWBJ & HWB & HWN & EWS & EWH & EWX & EWL0 & W815 & WDWJ
                     & CP1 & CP2 & CP3 & n0 & rt & y5 & y6 & y7 & y13 & y14 & y15 & y16 & y17 & y20 & y22 & y26
                     & y28 & y29 & y30 & y31 & M4
                     & MSU & HM4 & BK4 & GR4 & FKF4 & CKT4 & BK04 & HHD & HRP & HREL).
    set (sl := InflA_CallG.slA (InflatePHead.whd (fst x') 0)) in *.
    set (cl := InflA_CallG.clA vB (InflatePHead.whd (fst x') 0)) in *.
    set (r1 := InflCallC.rpad rJ0) in *. set (rU := irset_ret (irset_next r1 n0) rt) in *.
    (* the twin's plain run with its head (case W's model lemmas read sT, not the head-erased twin) *)
    pose proof (InflateIeqHW.W1M_head (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)) (is_head sT)) as EW1h.
    rewrite iset_head_idW in EW1h.
    assert (ELUs : InflateArms.inf_loop ivar_16 (InflCtx6a.ca_flush vB)
                     (InflateInvApi.W1M sT (icall_of_zcall (mkZCall inb out_cap z)))
                   = (InflateArms.SLeave, mkW (iset_head sJ0 (is_head sT)) cJ0 rJ0)).
    { rewrite EW1h, (InflatePHead.inf_loop_head ivar_16 (InflCtx6a.ca_flush vB)), ELU. reflexivity. }
    destruct (InflA_CallWm.loopW_factsA vB DISPATCH ENTRYC PADC (iset_head sT 0) (mkZCall inb out_cap z) [0; 0; 0; 0]
                None sz CM Hmode EASKJ)
      as (s0' & c0' & r0' & EL0' & _ & _ & _ & _ & _ & _ & _ & LNWJ & EWRJ).
    rewrite ELU in EL0'. injection EL0' as <- <- <-.
    (* to updatewindow's entry *)
    exists (@PropExec.mkst (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.mkFP FR fc)
              (mkR (SymEx2Expr.zw InflA_Lv5a.lv5_RU) (SymEx2Expr.zw (InflCtx6a.ca_CSP vB))
                   (getr (InflCtx6a.ca_R0 vB) 3) (getr (InflCtx6a.ca_R0 vB) 4) y5 y6 y7
                   (SymEx2Expr.zw (InflCtx6a.ca_sp vB)) (SymEx2Expr.zw (InflCtx6a.fa_ofA (InflCtx6a.ca_sp vB)))
                   (SymEx2Expr.zw (InflCtx6a.ca_ZP vB)) (SymEx2Expr.zw (InflCtx6a.ca_P0 vB + ir_put r1))
                   (SymEx2Expr.zw (ir_out r1 - ir_left r1)) y13 y14 y15 y16 y17 (SymEx2Expr.zw (InflCtx6a.ca_ZP vB))
                   (SymEx2Expr.zw (ir_left r1)) y20 (SymEx2Expr.zw SHB) y22 (SymEx2Expr.zw (ir_ret r1))
                   (SymEx2Expr.zw (shadow_of (InflCtx6a.ca_NF vB))) (SymEx2Expr.zw (InflCtx6a.ca_NF vB)) y26
                   (SymEx2Expr.zw (ir_have r1)) y28 y29 y30 y31)   (* zlib 1.4:       's registers at the entry *)
              (SymEx2Expr.zw AddrA.f_updatewindow) M4 Segs6a.s6a_rom).
    split; [exact MSU|].
    (* the model at updatewindow's entry: the socket's goal *)
    pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
    pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as GRG.
    assert (Esz' : sz = mul32 (shl32 1 (is_wbits sl)) 1).
    { rewrite Esz. unfold sl. rewrite EWL, InflA_CallWbh.slA_wlW.
      change (is_wbits (iset_length (InflA_CallG.slA wJ) Lh)) with (is_wbits (InflA_CallG.slA wJ)).
      unfold InflA_CallG.slA.
      pose proof (InflA_CallWb.sL_winW (w_s wJ) (Infl6B.cR (w_c wJ) (w_r wJ)) (w_r wJ)) as (_ & _ & _ & _ & _ & Fb & _).
      cbv zeta in Fb. rewrite Fb. reflexivity. }
    destruct (A_infwWm.infw_W_modelA req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd d None sz sl (ic_outbuf cl)
                (ir_put rU) (ir_out rU - ir_left rU) GRG EASKi EWBJ Esz')
      as (wh & wp & hd1 & ELi & SRL & NNi & WNi & EALL & EP).
    (* the model's record and live exit length are the machine header run's (A_infwHWt.hw_tieA; the J6A run is J6U's
       padded one, as A_infwHJRp) *)
    assert (EW1 : InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z))
                  = InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))).
    { change (InflA_En5a.W1A (iset_head sT 0) (InflA_CallH.cpA [0; 0; 0; 0] (mkZCall inb out_cap z)))
        with (InflatePadObliv.spad [0; 0; 0; 0] (InflateInvC.wpad (InflateInvApi.W1M (iset_head sT 0)
                                                    (icall_of_zcall (mkZCall inb out_cap z))))).
      exact (InflatePadOk.spad_zero_wpad (InflateInvApi.W1M (iset_head sT 0) (icall_of_zcall (mkZCall inb out_cap z)))
               (zc_input (mkZCall inb out_cap z)) eq_refl). }
    rewrite EW1 in EQH. change (InflCtx6a.ca_flush vB) with flush in EQH. change (InflCtx6a.ca_hd vB) with hp in EQH.
    assert (HcI0 : Inflate.inflateStateCheck ist = false).
    { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso.
      unfold HarnessFacts.inflate_p in EASKi. rewrite Hc in EASKi. cbn in EASKi. discriminate EASKi. }
    destruct (A_infwHWt.hw_tieA flush ist sT (mkZCall inb out_cap z) hd hp req_fa G0 wh hd1 _ x' CARi ZC N4' SQ HI0 HP0
                HcI0 (fun g => ex_intro _ _ (EALL g)) EQH) as (HDx & HLT).
    assert (LXh : is_length (w_s (fst x')) = Lh)
      by (change (is_length (w_s (InflatePHead.whd (fst x') 0)) = Lh); rewrite EWL; reflexivity).
    (* Lh is a u32: the plain run's length (its SRNGq) or a dead one in range *)
    assert (LRG : 0 <= Lh < 2 ^ 32).
    { destruct HLen as [-> | (_ & HL)]; [| exact HL].
      pose proof LRJ as LRJ2. apply InflateInv.LRNGq_iff in LRJ2. destruct LRJ2 as (SR & _).
      destruct SR as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SL & _). exact SL. }
    apply (A_infwWm.infw_W_splitA (amallocD RESV) afreeD req_fa G0 _ sl (ic_outbuf cl) (ir_put rU) (ir_out rU - ir_left rU)
             (A_infwWm.kfWA flush wh hd1 (d_alloc_n d) G0) d RNG s _ _ EWBJ EP).
    (* ---- the socket's PRE at updatewindow's entry ---- *)
    pose proof PRE as (_ & RSV & HCI & _ & AEF & SCH & AN0 & AN1 & CFG & _).
    pose proof SAt as (_ & _ & _ & _ & _ & _ & _ & _ & BK & _ & _ & IV & _).
    pose proof IV as (S16 & SIMG & S47 & SAM & PIMG & PAM & WIFF & WFACT & _).
    destruct BK as (BKS & BKW).
    pose proof (FFA L RNG (psa_m s) (FKBo0 F :: L0) m' 0 F
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0) HEAP' (or_introl eq_refl))
      as (_ & _ & FLB & FLT & _ & _ & FLR1 & FFL & FFH).
    change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F) with flagp in FLB, FLT, FLR1.
    pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.AI_layout AI L RNG (psa_m s) _ m' HEAP')
      as (_ & _ & _ & _ & _ & _ & ALF & AFT).
    pose proof (@ATOP_lo rc) as ALo.
    assert (EKS : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.FAKESZ = 11571200) by reflexivity.
    assert (FG : A_infwX1.fgeoA L) by (split; [exact FKA | clear - AFT EKS; lia]).
    assert (XL : A_infwX1.xlayA L (bv_unsigned sp) F flagp).
    { unfold A_infwX1.xlayA. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ALF.
      clear - SP16 LOSP ATL ALo SPL FLO FHI F64 FLR1 ALF. lia. }
    assert (FAT : F + 64 <= ATOP).
    { unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize in FFH. change (2 ^ (6 + 0)) with 64 in FFH.
      clear - FFH AFT EKS. lia. }
    pose proof (InflCtx6a.ia_WB _ C) as CWB. unfold v in CWB.
    cbn [A_infwHJRe.infw_cvAh A_infwEntry.infw_cvA InflCtx6a.ca_WB InflCtx6a.ca_WN] in CWB.
    change (InflCtx6a.ca_WN vB) with (arr_len (is_window sT)) in HWN.
    change (InflCtx6a.ca_WB vB) with W in HWB.
    change (InflCtx6a.ca_NO vB) with out_cap in CP3.
    set (put1 := ir_put r1) in *.
    assert (PU : 0 <= put1 <= out_cap) by (clear - CP3; lia).
    assert (WN0 : 0 <= arr_len (is_window sT)) by (clear - HWN; lia).
    assert (H0hdr : 0 <= ZRepA.hka_hdr ZRepA.HKA_FA) by (cbv; discriminate).
    assert (BS := A_infwX6.inblk_of_grant _ LB LBL FK F _ _ S _ BKS H0hdr).
    assert (BP := A_infwX6.inblk_of_blocks LB LBL FK F pv 112 PVB).
    assert (BO : 0 < out_cap -> A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) outp out_cap)
      by (intros H; exact (A_infwX6.inblk_of_blocks LB LBL FK F outp out_cap (proj1 (proj2 (OPOS H))))).
    assert (BW : 0 < arr_len (is_window sT) ->
                 A_infwX5.inblkA (FKBo0 F :: map to_ablock (LB ++ LBL) ++ FK) W (arr_len (is_window sT)))
      by (intros H; exfalso; clear - H HWN; lia).
    assert (LOSP' : lo + 17152 <= bv_unsigned sp) by (clear - LOSP; lia).
    assert (SPH : bv_unsigned sp <= 2 ^ 47) by (clear - SPL; lia).
    assert (APART : forall a, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 88 <= a
                              < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 36864 ->
              ~ (S <= a < S + 7176) /\ ~ (pv <= a < pv + 112) /\ ~ (outp <= a < outp + out_cap)
              /\ ~ (W <= a < W + arr_len (is_window sT))).
    { intros a Ha.
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' S 7176 FBLK HEAP' BS a Ha)|].
      split; [exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' pv 112 FBLK HEAP' BP a Ha)|].
      split.
      - destruct (Z_lt_le_dec 0 out_cap) as [Hp|Hp]; [| clear - Hp; lia].
        exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' outp out_cap FBLK HEAP' (BO Hp) a Ha).
      - clear - HWN. lia. }
    (* the record: its final footprint in the entry record's ranges, off the fake region (as A_infwHJRp) *)
    assert (SUBR : forall x, InflHdSA.hfpA6 hp hb (snd x') x ->
                   MemRel.in_franges (ZtRepA.head_rangesA HA (is_head ist, hd)) x).
    { intros x Hx. apply (A_infwHJRp.hfpA6_in_ranges HA (is_head ist) hp hb hd x HAT HBOF).
      exact (InflHdFrA.hfpA6_hrel M4 hp hb hd (snd x') HREL HRP x Hx). }
    assert (RECAP : forall x, InflHdSA.hfpA6 hp hb (snd x') x ->
              ~ (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 88 <= x
                 < OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.al_fake L + 36864)).
    { intros x Hx Ha. destruct (InflHdFrA.in_franges_In _ x (SUBR x Hx)) as (a & n & Hi & Hr).
      destruct (HRNG HI0 (a, n) Hi) as (IB & _). cbn [fst snd] in IB.
      exact (A_infwK.apart_of_blkA AI L RNG (psa_m s) _ m' a n FBLK HEAP'
               (A_infwX6.inblk_of_blocks LB LBL FK F a n IB) x Ha Hr). }
    (* the patched memory: the entry memory on the final record, M4 elsewhere; it meets case W's frame facts *)
    set (MP := A_infwHJRp.patchA hp hb (snd x') m' M4).
    assert (KC : A_infwK.keep_clA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                   (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z)
                   F L L0 put1 m' MP).
    { exact (A_infwHJRp.keep_patchA (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap (arr_len (is_window sT)) flush (zs_total_out z)
               F L L0 hp hb (snd x') _ put1 m' M4 eq_refl (fun x H1 H2 _ => BK04 x H1 H2)). }
    destruct (A_infwK.flags_extA _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m' MP KC (proj2 PU) ATL LOSP' SPH FFL FAT FG APART)
      as (HDS0 & FLS0).
    destruct (A_infwHJRp.flags_patchA L m' M4 hp hb (snd x') FG RECAP HDS0 FLS0) as (HDS & FLS).
    (* the heap at M4: case W's at the patched memory, then FSH over the entry record's ranges (as A_infwHX) *)
    set (RGE := ZtRepA.head_rangesA HA (is_head ist, hd)) in *.
    assert (IMGR : forall a, a < AddrA.img_hi -> ~ MemRel.in_franges RGE a).
    { intros a Ha Hin. destruct (InflHdFrA.in_franges_In RGE a Hin) as (b & k & Hi & Hr).
      destruct (HRNG HI0 (b, k) Hi) as (_ & _ & IH & _). cbn [fst snd] in IH. clear - Ha Hr IH. lia. }   (*       pruned lia (79 s u in the full context) *)
    destruct (A_infwHX2.patchA_grow hp hb (snd x') m' M4 GR4) as (GR4P & GRPM).
    fold MP in GR4P, GRPM.
    assert (FRMP : forall x : word, ~ InflA_CallF.bodyXA vB 0 put1 (bv_unsigned x) ->
                   ~ (W <= bv_unsigned x < W + arr_len (is_window sT)) -> MP x = m' x).
    { intros x Hx _. unfold MP. destruct (A_infwHX2.hfpA6_dec hp hb (snd x') (bv_unsigned x)) as [B|B].
      - exact (A_infwHX2.patchA_on hp hb (snd x') m' M4 x B).
      - rewrite (A_infwHX2.patchA_off hp hb (snd x') m' M4 x B). apply BK4.
        intros [B'|B']; [exact (Hx B') | exact (B B')]. }
    assert (TBh : forall b : ablk3, In b (LB ++ LBL) -> In (to_ablock b) L0)
      by (intros b Hb; apply in_or_app; left; apply in_map; exact Hb).
    assert (HEAP4P : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) MP)
      by exact (A_infwWh.x_heap0 AI FSH L RNG (psa_m s) L0 m' MP
                  (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  (bv_unsigned sp) lo pv S inp outp W (zlength inb)
                  out_cap (arr_len (is_window sT)) flush (zs_total_out z) F flagp put1 HEAP' FRMP GR4P HDS0 FLS0 XL ATL
                  LOSP' PU WN0 BS BP BO BW).
    assert (HEAP4 : AHEAPa L RNG (psa_m s) (FKBo0 F :: L0) M4).
    { apply (FSH L RNG (psa_m s) _ MP M4 (map (fun r => (fst r, fst r + snd r)) RGE) HEAP4P).
      - intros x Hx. unfold MP.
        rewrite (A_infwHX2.patchA_off hp hb (snd x') m' M4 x
                   ltac:(intros B; exact (A_infwHX2.outside_map_nin RGE _ Hx (SUBR _ B)))).
        reflexivity.
      - exact (ShadowKitA.wmono_grow _ MP M4 GRPM).
      - apply Forall_forall. intros iv Hiv. apply in_map_iff in Hiv. destruct Hiv as (r & <- & Hr). cbn [fst snd].
        destruct (HRNG HI0 r Hr) as ((b & Hb & B1 & B2) & _). left. right. left. exists (to_ablock b).
        split; [right; exact (TBh b Hb)|]. unfold to_ablock, ab3_addr, ab3_size in *. cbn. clear - B1 B2. lia.
      - intros a Ha. rewrite (HDS a Ha), (HDS0 a Ha). reflexivity.
      - intros c0 pos Hc Hp. rewrite (FLS c0 pos Hc Hp), (FLS0 c0 pos Hc Hp). reflexivity. }
    (* the stack and the D-state cells at M4 (the cells through the patched memory) *)
    assert (GRM : forall x, m x <> None -> M4 x <> None) by (intros x H; apply GR4, GR, H).
    pose proof (A_allocinjXF.stk_grow m M4 lo (bv_unsigned sp) STK ltac:(unfold HIGHMEM_LO in HML; lia) GRM) as STK4.
    pose proof (A_infwX1.x_chain L m m' MP MP
                  (mkR ra sp gp (wz RATP_A) t0 t1 t2 s0 s1 (wz pv) (wz flush) a2 a3 a4 a5 a6 a7
                       s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                  (bv_unsigned sp) pv S inp outp W (zlength inb) out_cap
                  (arr_len (is_window sT)) flush (zs_total_out z) F flagp 0 put1 AG FRMP (MemRel.agree_out_refl _ MP)
                  XL (Z.le_refl 0)) as KA.
    pose proof (InflMem6a.fa_ofA_bounds (bv_unsigned sp)) as FAB. unfold InflCtx6a.IA_SAVE in FAB.
    assert (WMA4 : wmono psegs m M4) by exact (ShadowKitA.wmono_grow psegs m M4 GRM).
    assert (WIMG : 0 < arr_len (is_window sT) -> AddrA.img_hi <= W) by (intros H; exfalso; clear - H HWN; lia).
    eapply (UWC _ L RNG d s (FKBo0 F :: L0) vB sl cl rU M4 FR fc lo _ _ _ _ y5 y6 y7 y13 y14 y15 y16 y17
              _ _ _ _ _ _ _ _ _ _ y28 y29 y30 y31).
    - exact (A_infwK.ictxA_lb v _ C).
    - exact (A_infwK.iafpA_lb v _ RNG FP).
    - exact HM4.
    - exact CP1.
    - exact CP2.
    - exact (conj (proj1 PU) (proj2 PU)).
    - exact HPC.
    - change (ir_put rU) with put1. change (ir_out rU) with (ir_out r1). change (ir_left rU) with (ir_left r1).
      change (InflCtx6a.ca_P0 vB) with outp.
      eapply rng_sub; [exact ORNG | clear - CP1 CP2 PU; lia | clear - CP1 CP2 PU; lia].
    - change (ir_put rU) with put1. change (ir_out rU) with (ir_out r1). change (ir_left rU) with (ir_left r1).
      change (InflCtx6a.ca_P0 vB) with outp.
      intros Hc. apply WSO; clear - CP1 CP2 PU Hc; lia.
    - exact EWBJ.
    - exact HWB.
    - exact HWN.
    - exact EWS.
    - exact EWH.
    - exact EWX.
    - exact EWL0.
    - exact W815.
    - exact WDWJ.
    - exact HEAP4.
    - exact RSV.
    - exact HCI.
    - exact TR1.
    - exact TR2.
    - exact ATL.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)).
      unfold A_hookStmt.HOOK_STACK_A, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AMALLOC_STACK.
      clear - FAB LOSP'. lia.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)). clear - FAB SPT. lia.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)).
      exact (proj1 (stk_split psegs M4 lo (InflCtx6a.fa_ofA (bv_unsigned sp)) (bv_unsigned sp) STK4
                      ltac:(clear - FAB LOSP'; lia))).
    - exact RLO.
    - apply (A_uwhookA.aef_cells_eqonU m M4 d AEF). intros a Ha. unfold A_uwhookA.eqonU.
      split; [| exact (WMA4 (Mem.wa a))].
      transitivity (MP (Mem.wa a)).
      + unfold MP. symmetry. apply A_infwHX2.patchA_off. intros B. apply (IMGR a (proj2 Ha)).
        rewrite Mem.wa_unsigned in B by (clear - Ha; lia). exact (SUBR _ B).
      + apply KA. rewrite Mem.wa_unsigned by (clear - Ha; lia).
        exact (A_infwX1.x_img_off L (bv_unsigned sp) S pv outp put1 W (arr_len (is_window sT)) lo a Ha HML LOSP' ALF
                 SIMG PIMG OIMG WIMG).
    - exact SCH.
    - clear - AN0 AN1. lia.
    - exact CFG.
    - reflexivity.
    - reflexivity.
    - reflexivity.
    - vm_compute. reflexivity.
    - left. reflexivity.
    - change (InflCtx6a.ca_CSP vB) with (InflCtx6a.fa_ofA (bv_unsigned sp)). unfold InflCtx6a.IA_CSTK.
      clear - FAB LOSP'. lia.
    - exact (hb_of_grantW _ LB LBL FK F _ _ S _ BKS H0hdr).
    - exact (hb_of_blocksW LB LBL FK F pv 112 PVB).
    - exact (hb_of_blocksW LB LBL FK F (inp - 4) (zlength inb + 4) INBK).
    - intros Hn. exact (hb_of_blocksW LB LBL FK F outp out_cap (proj1 (proj2 (OPOS Hn)))).
    - (* ---- the continuation at lv5_RU, per outcome ---- *)
      intros so d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' nb NL FPL ED HEAP3 SO3 AEF3 MI3
        RT3 STK3 FR3 CASE.
      cbv beta. apply A_zallocA.implMDA_retD.
      pose proof (iafpA_le vB RNG RNG' (A_infwK.iafpA_lb v _ RNG FP) FPL) as FP'.
      pose proof (fkpA_le vB RNG RNG' flagp FKP FPL) as FKP'.
      (* the live blocks' places; the state's block apart from the hbuf frame *)
      pose proof (A_infwX6.x_hbl AI FFA L RNG (psa_m s) L0 m' F HEAP' FKA) as HBL.
      change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F) with flagp in HBL.
      unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in S47, SAM.
      assert (APS : S + 7176 <= F \/ F + 64 <= S).
      { pose proof BKS as (blk & Eb & ESb & ENb).
        assert (Hb : In (to_ablock blk) L0)
          by (apply in_or_app; left; apply in_map; apply in_or_app; right; exact (A_infwX6.bmapA_InX _ _ _ _ Eb)).
        pose proof (HBL _ Hb) as (_ & _ & _ & B5 & _). unfold to_ablock in B5. cbn in B5.
        unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ESb. unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb.
        unfold ab3_addr, ab3_size in *. clear - B5 ESb ENb. lia. }
      assert (FLagb : AddrA.img_hi <= flagp < 2 ^ 63)
        by (unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.AIMG_HI in ALF; clear - FLR1 ALF AFT AHI EKS; lia).
      (* the hbuf frame's cells at m3: its shadow and NF + 56 kept by the socket, the flag byte by FFA *)
      assert (FKF3 : InflA_CallB.fkfA vB m3 flagp).
      { pose proof FKF4 as FK4. unfold InflA_CallB.fkfA in FK4 |- *.
        change (InflCtx6a.ca_NF vB) with F in FK4 |- *.
        destruct FK4 as (FK1 & FK2 & _).
        destruct (A_infwWX.wx_fkf (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AMalloc_iface.aci AI) L0 M4 m3 F flagp S
                    (InflCtx6a.fa_ofA (bv_unsigned sp)) FK1 FK2 FR3 F64 FBK ltac:(clear - FAT ATL LOSP' FAB; lia)
                    ltac:(clear - FAB SPH; lia) APS SAM) as (N3 & C3).
        split; [exact N3|]. split; [exact C3|].
        pose proof (FFA L RNG' (psa_m st') (NL ++ FKBo0 F :: L0) m3 0 F
                      (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fk_fsize 0) HEAP3
                      (in_or_app NL (FKBo0 F :: L0) (FKBo0 F) (or_intror (or_introl eq_refl))))
          as (RW3 & _).
        change (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AFake_iface.fflag L 0 F) with flagp in RW3.
        destruct RW3 as ((_ & _) & (_ & _ & WR3)).
        intros x Hx. pose proof (WR3 0 ltac:(clear; cbn; lia)) as W0. rewrite Z.add_0_r in W0.
        change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.AImg.asegs with psegs in W0.
        assert (Ux : x = Mem.wa flagp) by (rewrite <- Hx; unfold Mem.wa; symmetry; apply Z_to_bv_bv_unsigned).
        rewrite ref_wview_overlay in W0 by (rewrite Mem.wa_unsigned by (clear - FLagb; lia); clear - FLagb; lia).
        rewrite Ux. exact W0. }
      (* an entry record byte (each final one is, A_infwHWr.hfpA_keptW): in a client block apart from the hbuf frame,
         its shadow and the slot flag, above the image, off the state's block and off the callees' stack shadow *)
      assert (RECB : forall a, hfpA HA (is_head ist) hd a ->
                0 <= a < 2 ^ 64
                /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW.ABase.in_block (FKBo0 F :: L0) a
                /\ AddrA.img_hi <= a /\ ~ (S <= a < S + 7176)
                /\ ~ MemRel.in_franges [(F, 8); (shadow_of F, 8); (flagp, 1)] a
                /\ ~ (shadow_of (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) <= a
                      < shadow_of (InflCtx6a.fa_ofA (bv_unsigned sp)))).
      { intros a Hf. pose proof Hf as (r & Hi & Hr).
        destruct (HRNG HI0 r Hi) as ((b & Hb & B1 & B2) & AMr & IMr & _).
        assert (TBb : In (to_ablock b) L0) by (apply in_or_app; left; apply in_map; exact Hb).
        pose proof (HBL _ TBb) as (_ & _ & _ & H1 & H2).
        unfold to_ablock, ab3_addr, ab3_size in B1, B2, H1, H2. cbn in H1, H2.
        assert (F47r : 0 <= F /\ F + 64 <= 2 ^ 47) by (clear - F0 FHI AFT AHI EKS; lia).
        split; [unfold amem_rng, SHB, HIGHMEM_LO in AMr; clear - AMr Hr; lia|].
        split.
        { exists (to_ablock b). split; [right; exact TBb|]. unfold to_ablock. cbn. clear - B1 B2 Hr. lia. }
        split; [clear - IMr Hr; lia|].
        split.
        { intros HS. apply (proj1 (proj2 (HDJ HI0 a Hf))).
          pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
          destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0r _ _ _ _ _ _ _ ESB0r.
          pose proof BKS as (blk & Eb & ESb & ENb). exists (is_self_blk ist), blk.
          split; [unfold LibRepA.inf_blksA; left; reflexivity|]. rewrite <- ESB0r. split; [exact Eb|].
          unfold ab3_addr, ab3_size. unfold ZRepA.hka_hdr, ZRepA.HKA_FA, A_hookStmt.HOOK_HDR_A in ESb.
          unfold ZiRepA.IS_SIZE_A, ISLayout.isl_SIZE in ENb. clear - HS ESb ENb. lia. }
        split.
        { exact (A_infwX3.obj_disj (fst r) (snd r) F flagp AMr ltac:(clear - H1 B1 B2; lia) ltac:(clear - H2 B1 B2; lia)
                   (proj1 F47r) (proj2 F47r) a Hr). }
        intros HS.
        pose proof FAB as (FAB1 & FAB2).
        destruct (IbPostA.mod_ex (InflCtx6a.fa_ofA (bv_unsigned sp)) 32 ltac:(clear; lia) FAB2) as (qa & Eqa).
        assert (E2048 : Z.of_nat (nshz (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384) = 2048).
        { replace (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) with (8 * (4 * qa - 2048)) by (clear - Eqa; lia).
          change 16384 with (8 * 2048). apply IbPostA.nshz_al8; clear - Eqa FAB1 LOSP' ATL ALo; lia. }
        assert (AMCS : amem_rng (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) 16384).
        { pose proof (InflCtx6a.ia_am _ C) as (AMC & _). unfold v in AMC.
          cbn [A_infwHJRe.infw_cvAh A_infwEntry.infw_cvA InflCtx6a.ca_CSP InflCtx6a.ca_sp] in AMC.
          unfold InflCtx6a.IA_CSTK in AMC. exact AMC. }
        assert (ES : shadow_of (InflCtx6a.fa_ofA (bv_unsigned sp))
                     = shadow_of (InflCtx6a.fa_ofA (bv_unsigned sp) - 16384) + 2048).
        { replace (InflCtx6a.fa_ofA (bv_unsigned sp)) with (8 * (4 * qa - 2048) + 8 * 2048) by (clear - Eqa; lia).
          replace (8 * (4 * qa - 2048) + 8 * 2048 - 16384) with (8 * (4 * qa - 2048)) by ring.
          apply A_infwHWr.shadow_of_8W. }
        refine (InflHdFrA.client_not_shadow _ 16384 (fst r) (snd r) a AMCS AMr ltac:(clear; lia) Hr _).
        rewrite E2048, <- ES. exact HS. }
      destruct so as [sU1|].
      + (* G: the grant *)
        { exact (hwj_cutG1 L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi GRG Esz' wh wp hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB WMA4 WIMG sU1 d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' nb NL FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 CASE FP' FKP' HBL APS FLagb FKF3 RECB). }
      + (* D: the denial *)
        { exact (hwj_cutD1 L RNG d s LB LBL FK HA m ra sp gp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc lo pv flush inp outp out_cap hp inb z ist hd junk PRE SPL TR1 TR2 UAR SHBo SMF AFK FKA SREP PV8 PVB ZAP ZFP CARi CUR INB INBB INL PAD IMGI AMI INBK INAP INSL INDJ OUTC OCAP OUT0 OIMG OAP ORNG OAM OPOS ODJ ODJ0 FLR HAT HREP HFIT HRNG HAPT HDJ TLF TDF TOR TCK TLB TLE TDB TDE HP0 sz EASKi sT SQP S W SAt SQ ZS GA EhT HAT0 HI0 ZC N4' NSY EASK ZEQ SQR EDT EASKT EHP EASKJ RGT CART CART0 HEAP MI RT STK ATL HML LOSP SPT SP16 STZ RAE FRM0 RLO RIMG PVA AHI PV0 UPV UFL ILO m' F R HRF R1 R2 R8 R9 R10 R18 R21 R25 R3 R4 Csv AG GR MI' RT' STK' STZ' F0 F64 FBK FLO FHI HEAP' SHZ SHW RWF KP FOK EN hb HBOF HCX HFT HR6 C FP HM HX Hmode FKP KEEP W15 WSW WSO HPC UIs WCLs WSH CM rhF8 rhBKS rhBKW rhIV rhH0 rhSZ rhHPm rhPUT rhHFB rhHPK sJ0 cJ0 rJ0 ELU ELJ Esz EDEN EGRT LRJ SIJ x' EQH Lh EWL HLen HLXJ HLSJ EWBJ HWB HWN EWS EWH EWX EWL0 W815 WDWJ CP1 CP2 CP3 n0 rt y5 y6 y7 y13 y14 y15 y16 y17 y20 y22 y26 y28 y29 y30 y31 M4 MSU HM4 BK4 GR4 FKF4 CKT4 BK04 HHD HRP HREL EW1h ELUs EWRJ LNWJ Ui WCi GRG Esz' wh wp hd1 ELi SRL NNi WNi EALL EP EW1 HcI0 HDx HLT LXh LRG RSV HCI AEF SCH AN0 AN1 CFG BKS BKW IV S16 SIMG S47 SAM PIMG PAM WIFF WFACT FLB FLT FLR1 FFL FFH ALF AFT ALo EKS FG XL FAT CWB PU WN0 H0hdr BS BP BO BW LOSP' SPH APART SUBR RECAP KC HDS0 FLS0 HDS FLS IMGR GR4P GRPM FRMP TBh HEAP4P HEAP4 GRM STK4 KA FAB WMA4 WIMG d' st' RNG' m3 t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' nb NL FPL ED HEAP3 SO3 AEF3 MI3 RT3 STK3 FR3 CASE FP' FKP' HBL APS FLagb FKF3 RECB). }
  Qed.
End HWJ.
