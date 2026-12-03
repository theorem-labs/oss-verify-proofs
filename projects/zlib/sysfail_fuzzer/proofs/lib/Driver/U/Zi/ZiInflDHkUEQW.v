(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZRepU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMalloc_ifaceP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiRepU HookRawU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zi Require ZiInflHmWU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHkUEW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require H_updwinU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflWHkUEW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflMsgU ZiInflRHkUEW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksSFacts.                                                          
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.                                                    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmt2DUE.                                                              
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflMsgU ZiInflRHkUEW.                                       
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateResultOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflLiftU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflInvC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP Require Import BridgeKit RegsFull.
Require OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtZcEQWU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require StoreOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier
     InflateCarInflate InflateInvCall InflateIeqApi InflateIeqHarness InflateIeq16 InflateIeq16D InflateInvApi InflatePHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepQ.                                                               
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICallN6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6U Require InflCallC. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Infl6B. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInitCellU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiStmtHkU HookGU HookGUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOk.                         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadAt.                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiInflProofHkUEQW ZiInflWHkUEQW.                      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U Require ICall6Any ICallN6Any.                                             
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zi Require InflPadPlace.                                 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RHeapHdr4.                                 
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
                                                                                         
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.
Module OC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CatSim.

                                                                      
Lemma zret_mem_eq : forall c1 c2 r1 r2 r, zret_of_icall c1 r1 = zret_of_icall c2 r2 -> zret_of_icall c1 r = zret_of_icall c2 r.
Proof.
  intros c1 c2 r1 r2 r H.
  pose proof (f_equal zr_consumed H) as H1. pose proof (f_equal zr_output H) as H2. pose proof (f_equal zr_strm H) as H3.
  unfold zret_of_icall in *. cbn [zr_consumed zr_output zr_strm] in H1, H2, H3. rewrite H1, H2, H3. reflexivity.
Qed.

 
                                                                                                                      
                                                                                                               
Lemma zret_strm_rc : forall c r1 r2, zr_strm (zret_of_icall c r1) = zr_strm (zret_of_icall c r2).
Proof. intros c r1 r2. reflexivity. Qed.
Lemma zret_output_rc : forall c r1 r2, zr_output (zret_of_icall c r1) = zr_output (zret_of_icall c r2).
Proof. intros c r1 r2. reflexivity. Qed.

                                                                                                   
Lemma lv_pre_leave : forall (v : InflCtx6.icv) sx cx rx,
  ir_in rx = InflCtx6.cv_NI v - 4 -> 0 <= ir_out rx - ir_left rx < 2 ^ 32 ->
  fst (InflateHmBridge.lv_pre (mkW sx cx rx)) = Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx
  /\ zret_of_icall (snd (InflateHmBridge.lv_pre (mkW sx cx rx))) Z_MEM_ERROR
     = zret_of_icall (Infl6C.cL v (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR.
Proof.
  intros v sx cx rx HI HO.
  pose proof (InflateHmBridge.leave_tail_U 0 (mkW sx cx rx) (fun s => s)
                (fun _ _ => eq_refl) (fun _ _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)
                (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl) (fun _ => eq_refl)) as E1.
  rewrite Infl6B.RESTORE_eq in E1. cbn [w_s w_c w_r] in E1.
  rewrite (Infl6C.leave_tail_eq v 0 (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx eq_refl eq_refl eq_refl HI HO) in E1.
  pose proof (f_equal fst E1) as EA. pose proof (f_equal snd E1) as EB. cbn [fst snd] in EA, EB.
  split; [symmetry; exact EA|].
  symmetry. exact (zret_mem_eq _ _ _ _ Z_MEM_ERROR EB).
Qed.

                                                               
Lemma ibw_sL_mem : forall s c r, ZiInflHmU.ibw (iset_mode (Infl6C.sL (Infl6B.sR s r) c r) MEM) = ZiInflHmU.ibw s.
Proof. intros s c r. unfold Infl6C.sL, Infl6B.sT, Infl6B.sR. destruct (Infl6B.noupd _ _); destruct s; reflexivity. Qed.

Lemma head_sL_mem : forall s c r, is_head (iset_mode (Infl6C.sL (Infl6B.sR s r) c r) MEM) = is_head s.
Proof. intros s c r. unfold Infl6C.sL, Infl6B.sT, Infl6B.sR. destruct (Infl6B.noupd _ _); destruct s; reflexivity. Qed.
Lemma head_set : forall s h, is_head (iset_head s h) = h. Proof. intros [] h; reflexivity. Qed.
Lemma whd_head0 : forall w, is_head (w_s w) = 0 -> InflatePHead.whd w 0 = w.
Proof. intros [s c r] H. unfold InflatePHead.whd. cbn [w_s w_c w_r] in *. rewrite (ZiInflWHkUEW.iset_head0 s H). reflexivity. Qed.
Lemma went_head : forall s zc, is_head (w_s (InflateHmBridge.went s zc)) = is_head s.
Proof.
  intros s zc. unfold InflateHmBridge.went, LOAD, wset_r. cbv zeta. cbn [w_s].
  destruct (is_mode s =? TYPE); [destruct s; reflexivity| reflexivity].
Qed.
                              
Lemma loop_head0 : forall iv flush w w', is_head (w_s w) = 0 -> snd (InflateArms.inf_loop iv flush w) = w' -> is_head (w_s w') = 0.
Proof.
  intros iv flush w w' H E. pose proof (InflatePHead.inf_loop_head iv flush w 0) as HL. rewrite (whd_head0 w H) in HL.
  pose proof (f_equal (fun p => is_head (w_s (snd p))) HL) as HH. cbv beta in HH. rewrite E in HH.
  unfold InflatePHead.whd in HH. cbn [w_s snd] in HH. rewrite head_set in HH. exact HH.
Qed.
Lemma live_length_mem0 : forall X, InflateIeq.live_length (iset_mode X MEM) = false. Proof. intros []; reflexivity. Qed.
Lemma live_length_mem : forall X l, InflateIeq.live_length (iset_length (iset_mode X MEM) l) = false.
Proof. intros [] l; reflexivity. Qed.
Lemma length_mem : forall X, is_length (iset_mode X MEM) = is_length X. Proof. intros []; reflexivity. Qed.
Lemma length_sR : forall s r, is_length (Infl6B.sR s r) = is_length s. Proof. intros [] r; reflexivity. Qed.
Lemma length_twice : forall X l, iset_length (iset_length X l) (is_length X) = X. Proof. intros [] l; reflexivity. Qed.
Lemma sd_blocks_selfD : forall dd : DS, sd_blocks dd (d_blocks dd) = dd. Proof. intros []. reflexivity. Qed.
 
Local Lemma snd_pair_dhk : forall (A B : Type) (a : A) (b : B), snd (a, b) = b.
Proof. reflexivity. Qed.
Local Lemma fst_pair_dhk : forall (A B : Type) (a : A) (b : B), fst (a, b) = a.
Proof. reflexivity. Qed.
Local Ltac inlk := cbn [In]; repeat (first [ left; reflexivity | right ]).

Section ZiInflD.
  Context {rc : runConstT}.
                                                                                                                      
                                                                                                                   
                                                  
  Context {hi : ZiStmtHkU.hook_inst} {HKOK : HookGU.HkOk hi}.
  Variable den_err : word -> word.                                                                         
  #[local] Abbreviation zaH := (ZRepU.hk_za (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation zfH := (ZRepU.hk_zf (ZiStmtHkU.hi_kind hi)).
  #[local] Abbreviation hdrH := (ZRepU.hk_hdr (ZiStmtHkU.hi_kind hi)).
  Let HDR_lo : 0 <= hdrH <= 32 := proj1 HookGU.hk_hdr_ok.
                                                               
  Let REQ1 : forall n, 0 <= n <= 2 ^ 23 -> ZiStmtHkU.hi_req hi n 1 = hdrH + n := HookGU.hk_req1.
                                                                              
  Let HX_sub : forall a, ZiStmtHkU.hi_X hi a -> HookU.hook_X a := HookGU.hk_x_sub.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).

                                                                                                                   
                                
    Lemma infl_D_model : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      exists wh wp hd1 items, sz = mul32 items 1 /\ 0 <= items < 2 ^ 32
        /\ InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist (mkZCall inb out_cap z)) = (InflateArms.SLeave, wp)
        /\ InflateHmBridge.srel wh wp
        /\ InflateHead.inflate_hm ivar_16 (hooksD (ZiStmtHkU.hi_req hi) G0) ist (mkZCall inb out_cap z) flush hd
             (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
           = Prog.MRet (((iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM,
                          zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR), hd1),
                        ZiInflHmWU.hk_after (ZiStmtHkU.hi_req hi) items 1 (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
    Proof using.
      intros ans sz CARi ZC N4 ASK AEB.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      exact (ZiInflHmWU.hm_ask_den (ZiStmtHkU.hi_req hi) G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
               (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB).
    Qed.

    Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).                                                                                      
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.                                                                   
    Hypothesis SAt : srep_inf_at_hz zaH zfH hdrH m (bmap (d_blocks d) LBL) HA pv z sT S W 0.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk].
                                                                                      
    Hypothesis CBRK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st)) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried.

    #[local] Abbreviation wR0 := (ZiInflWHkUEW.wR0 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             pv flush).

                                                                                                                       
                                                                                                                       
    Lemma infl_D_P : forall (m1 m3 m4 : mem) (ist' : inflate_state) (zr : ZRet) (hd' : GzHeader.gz_header) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = 0 -> ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 ->
      wmono psegsUS m m1 -> StoreOk.mem_grows m m1 ->
      rpres (LB ++ LBL) (bv_unsigned sp - 320) (ZiStmtHkU.hi_X hi) m1 m3 -> wmono psegsUS m3 m4 -> StoreOk.mem_grows m3 m4 ->
      FL_IREP m4 (IP pv S W) sJ ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S zaH zfH ->
      MemRel.cell Segs6u.s6u_segs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds Segs6u.s6u_segs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap -> -4 <= zr_consumed zr <= zlength inb ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (pv + 112 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv 112 ->
      ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      (forall a, outp <= a < outp + out_cap -> ~ ZiStmtHkU.hi_X hi a) ->
      0 <= out_cap ->
      Permutation (inf_blks ist) (inf_blks ist')
      /\ ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m4 (bmap (d_blocks d) LBL) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegsUS m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']).
    Proof using HDR_lo HX_sub OUT PRE SAt SQ.
      intros m1 m3 m4 ist' zr hd' sJ CARJ H0J IBJ SQJ RQJ W0 WM1 MG1 RP3 WM4 MG4 IR4 IZ4 DT4 HO4 OL CR MSG Q1 Q2 Q3 Q4 FB PVI
             PVR OUI OUTR ONX OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE in ES, ENS.
      pose proof IVT as (V1 & V2 & V3 & V4 & _).
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as SBJ WBJ LNJ.
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in SCJ, WCJ, WLJ.
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrUS.img_lo \/ AddrUS.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) y /\ ~ (ZiStmtHkU.hi_X hi) y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWHkUEW.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - let HXs := fresh "HXs" in intro HXs; apply HX_sub in HXs; revert HXs; unfold HookU.hook_X, PAEF_BLOCK. lia. }
                                                                                          
      assert (SKP : stk psegsUS m4 pv (pv + 112)).
      { eapply ZiInflWHkUEW.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 PVR PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| lia]).
      assert (SO : S + 7176 <= AddrUS.img_lo \/ AddrUS.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegsUS m4 S (S + 7176)).
      { eapply ZiInflWHkUEW.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegsUS m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegsUS m4 outp (outp + out_cap)).
      { destruct OUI as [OUI|(_ & MAPO)].
        - eapply ZiInflWHkUEW.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI).
        -  
          eapply ZiInflWHkUEQW.stk_chain_rw; [exact WRO| exact WM1| exact MG1| exact RP3| exact WM4| exact MG4| | exact MAPO].
          intros y Hy. split; [| exact (ONX y Hy)].
          eapply ZiInflWHkUEW.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ OUTR Hy)| auto| lia]. }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWHkUEW.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split.
      {                                                       
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        unfold inf_blks. rewrite <- ESBq, <- EWBq, SBJ, WBJ, ESB0, EWB0. apply Permutation_refl. }
      split.
      {                                                                                      
        unfold ZiRepU.srep_inf_h, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, W, 0.
        unfold ZiRepU.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [unfold ZRepU.gzh_addr; rewrite H0J; reflexivity|].
        split; [rewrite (ZiInflWHkUEW.iset_head0 _ H0J); exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarU.isk_ranges_of_car _ CARJ)|].
        split; [unfold ZiRepU.isk_blocks_hz in *; rewrite SBJ, WBJ, LNJ; exact BLK|].
        split.
        { unfold ZiRepU.isk_wr, IS_SIZE, ISLayout.isl_SIZE.
          split; [exact (ZiInflWHkUEW.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros HW; exfalso; exact (HW W0)| exact (ZiInflWHkUEW.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepU.isk_apart. split; [exact APS|]. intros HW. exfalso. exact (HW W0). }
        exact (ZiInflCarU.isk_inv_of_car _ sT S W CARJ IVT WBJ LNJ). }
      split; [exact CUJ|].
      destruct (ZiInflWHkUEW.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

                                                               
    Lemma infl_D_coreQ : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      @RHeapHdr4.rheap_hdr4_stmt rc ->
      (HookGUE.zalloc_hook_denied_gE hi den_err) ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflProofHkUEQW.infl_JWQ (hi := hi) m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
        pv flush inp outp out_cap inb z sT S W sz ->
      ZiInflProofHkUEW.infl_APX sp pv inp outp out_cap inb sT S W ->
      ArmStmtSU.prelro_cells0 m ->
                                              
      (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> 0 < pv -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      InflPadPlace.pad_place psegsUS m inp ->    
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      (forall a, outp <= a < outp + out_cap -> ~ ZiStmtHkU.hi_X hi a) ->
      outp + out_cap <= ab ->


      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      ZiInflProofHkUEW.infl_goal (hi := hi) den_err d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd.
    Proof using CBRK HDR_lo HX_sub OUT PRE RQ SAt SQ.
      intros ans sz LAW ZAD CARi ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR HS PAD ODJ ONX OAB MR.
                                                                                                
      change (ZiInflProofHkUEW.hideP (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp)) in HS.
      destruct (infl_D_model ans sz CARi ZC N4 ASK AEB) as (wh & wp & hd1 & items & Esz & IR32 & ELp & SRL & RUN).
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      unfold ZiInflProofHkUEW.infl_goal, zliftD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksSFacts.zlog. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS))
        with (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegsUS)).
      eapply (ZiInflWHkUEW.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 320)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
                                                       
      assert (IB : 0 <= items <= 2 ^ 23).
      { pose proof TW as TW'. destruct TW' as (M0x & (spx & sx0 & cx0 & rx0 & pdx & T) & _). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (ZiInflWHkUEQW.infl_W_hookpre d st LB LBL HA m ra sp tp fc lo ab pv outp out_cap errv z sT S W PRE SAt m1 nout
                  NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & HPRE).
                                                                    
      eapply evt_cut.
      { exact (ZAD d st (LB ++ LBL) m1 (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp x5 x6 x7
                 x8 x9 x10 (Z_to_bv 64 zaH) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                 x30 x31 FR fc lo ab items 1 errv HPRE ltac:(lia) ltac:(lia) ltac:(idtac; lia) AEB). }
      intros ms3 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3
                  & E3' & FRM3 & HP3 & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      set (RH := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6').
                                                        
      assert (TW3 : ICall6Any.TWFQ wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
                      zaH zfH items m3).
      { exact (ZiInflWHkUEQW.infl_W_twf3Q d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3 t4 t5 t6 fc lo ab pv flush inp outp out_cap errv inb z sT S W PRE SAt regs' items m1 m3
                 TW RP3' ST3' PVI PVR OPL OUTR ONX INI INR). }
                                                                                                                 
      assert (HMP : MemRel.mapped m3 (inp - InflInvC.IPAD) InflInvC.IPAD).
      { apply (ZiInflWHkUEQW.infl_W_padmapQ den_err d st LB LBL HA m ra sp tp fc lo ab pv inp outp out_cap errv inb z sT S W PRE SAt
                 m1 m3 nout MU1 RP3' NO APX PAD INR HS INI).
        intros b Hb. exact (proj2 (LAW _ _ m3 b HP3 Hb)). }
      assert (RK : FlGen6u.rkeep regs' RH FlGen6u.FL_KEEP).
      { intros r Hr. rewrite ER. unfold FlGen6u.FL_KEEP in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr. }
      assert (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
                                                                               
      assert (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
        by (rewrite ret_pc_even by (unfold H_updwinU.U_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
      rewrite EPC. fold RH.
      destruct (@ICallN6Any.inflate_fl_deniedQ (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush
                  (bv_unsigned sp) (bv_unsigned ra) inp outp zaH zfH items
                  TW3 HMP RK G2 G1 eq_refl eq_refl ltac:(lia) ltac:(lia)) as (regs4 & m4 & sx & cx & rx & DEN).
      cbv zeta in DEN.
      destruct DEN as (EL2 & LN2 & WB2 & MS4 & FM4 & E10 & E2' & E1' & RK4 & NO4 & EN4 & CR4 & IR4 & IZ4 & HO4 & DT4).
                                                                                        
      destruct CR4 as (CR4a & CR4b). pose proof (conj (Z.le_trans (-4) 0 _ ltac:(lia) CR4a) CR4b) as CR4. clear CR4a CR4b.
      eapply (evt_of_msteps_mkR psegsUS _ RH FR' _ _ fc' m3 m4 (seg_rom psegsUS) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
      intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done. cbv beta.
                                                                    
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateInvCall.zcall_NO _ ZC) as HNO. cbn [zc_avail_out] in HNO.
                                                                                        
      pose proof TW3 as TW3'. destruct TW3' as (M0x & (sp0 & sx0 & cx0 & rx0 & pdx & T) & _). cbv zeta in T.
      destruct T as (_ & _ & EQL & _ & _ & _ & _ & _ & _ & SRx & RIv & _).
      rewrite EL2 in EQL. injection EQL as Ex Ec Er. subst sx0 cx0 rx0.
      unfold InflateInv.RINV in RIv.
      cbn [InflCallC.rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIv.
      destruct RIv as (_ & _ & _ & _ & RL0 & _ & Rin & Rlo & _).
      set (vD := ICallN6.cvD wR0 (FlGen6u.IP pv S W) (mkZCall inb out_cap z) flush (bv_unsigned sp) inp outp
                   zaH zfH) in *.
      assert (HI : ir_in rx = InflCtx6.cv_NI vD - 4).
      { unfold vD, ICallN6.cvD, ICall6.cvW. cbn [InflCtx6.cv_NI zc_input zc_avail_out]. cbn [zc_input zc_avail_out] in Rin. lia. }
      assert (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32).
      { cbn [zc_avail_out] in Rlo. lia. }
      destruct (lv_pre_leave vD sx cx rx HI HO) as (LS & LZ).
      assert (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                    = (InflateArms.SLeave, mkW sx cx rx)) by (rewrite InflateHmBridge.went_W1M; exact EL2).
      destruct (InflateIeq16D.SEQ_INFL16D ist sT (mkZCall inb out_cap z) flush wp (mkW sx cx rx) CARi ZC N4' SQ ELp ELt)
        as ((ZEQ & SQR) & EDT).
                                                                             
      assert (BR : InflateHmBridge.brel
                     (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR)
                     (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wp)) Z_MEM_ERROR)).
      { destruct SRL as [-> | (l & -> & _ & Ll)]; [apply InflateHmBridge.brel_refl|].
        rewrite InflateHmBridge.lv_pre_len, fst_pair_dhk, snd_pair_dhk. rewrite InflateCarInflate.mode_length.
        apply InflateHmBridge.brel_len. right. split; [apply live_length_mem0| exact Ll]. }
      assert (ESN : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp)).
      { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. rewrite InflateHmBridge.lv_pre_len, snd_pair_dhk. reflexivity. }
      pose proof (ZiInflHmU.brel_SEQ _ _ _ BR (fun X => ltac:(discriminate X)) SQR) as SQJ.                                      rewrite !fst_pair_dhk in SQJ. rewrite LS in SQJ.
      assert (EZ : zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR
                   = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR).
      { rewrite ESN, <- LZ. symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT). }
      set (ist' := iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) in *.
      set (zr := zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR) in *.
      set (sJ := iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM) in *.
      rewrite <- EZ in E10, EN4, CR4, IZ4, HO4, DT4.
                                                                                                      
      assert (Hc : Inflate.inflateStateCheck ist = false).
      { destruct (Inflate.inflateStateCheck ist) eqn:Hc; [| reflexivity]. exfalso. unfold HarnessFacts.inflate_p in ASK.
        rewrite Hc in ASK. cbn in ASK. discriminate ASK. }
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as RGp.
      rewrite ELp in RGp. cbn [snd] in RGp.
      assert (NN : InflateHmBridge.lv_so flush wp (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) <> None).
      { unfold InflateHmBridge.lv_so. destruct (InflateHmBridge.lv_need flush wp); [| discriminate].
        destruct (is_window_blk (fst (InflateHmBridge.lv_pre wp))); discriminate. }
      assert (ERM : snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                (mkZCall inb out_cap z) flush))
                    = zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)).
      { rewrite (InflateHmBridge.inflate_p_went ivar_16 _ ist (mkZCall inb out_cap z) flush Hc), ELp. cbv beta iota.
        rewrite <- (InflateHmBridge.leave_same flush wp _ RGp NN).
        destruct (InflateHmBridge.lv_so flush wp _) as [s'|]; [reflexivity| exfalso; exact (NN eq_refl)]. }
      assert (ZS1 : zr_strm (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_strm zr)
        by (unfold zr; rewrite ESN; apply zret_strm_rc).
      assert (ZO1 : zr_output (zret_of_icall (snd (InflateHmBridge.lv_pre wp)) (InflateHmBridge.lv_ret flush wp)) = zr_output zr)
        by (unfold zr; rewrite ESN; apply zret_output_rc).
      cbv zeta in MR. rewrite ERM, ZS1, ZO1 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & FB).
                                                                                                          
      pose proof SAt as (_ & GA0 & _ & _ & _ & RGT & _).
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA0. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
      destruct (InflateIeq16.SEQ_INFL16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _ & _).
      assert (ASKt : snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some items)
        by (rewrite EASK; exact ASK).
      pose proof (proj1 (InflateCarrier.CAR_UIc sT) CART) as (UT & WCT & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush sT (mkZCall inb out_cap z) UT ZC N4' WCT) as RGt.
      destruct (ZiInflHmWU.hm_ask_den (ZiStmtHkU.hi_req hi) G0 ivar_16 sT (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans items RGt ASKt AEB)
        as (wh' & wp' & hd1' & items' & _ & _ & ELt' & SRt & RUNt).
      rewrite ELt in ELt'. injection ELt' as Ewp. subst wp'.
      pose proof (InflateCarInflate.car_inflate ivar_16 (hooksD (ZiStmtHkU.hi_req hi) G0) sT (mkZCall inb out_cap z) flush hd _ _ _ eq_refl
                    ZC N4' RUNt CART) as CW.
      cbn [fst] in CW.
      assert (CARJ : InflateCarDef.CAR sJ).
      { unfold sJ. rewrite <- LS.
        destruct SRt as [-> | (l & -> & _ & _)]; [exact CW|].
        rewrite InflateHmBridge.lv_pre_len, fst_pair_dhk in CW. rewrite InflateCarInflate.mode_length in CW.
        assert (LR : 0 <= is_length (iset_mode (fst (InflateHmBridge.lv_pre (mkW sx cx rx))) MEM) < 2 ^ 32).
        { destruct (InflateHmBridge.lv_pre_fields (mkW sx cx rx)) as (_ & _ & _ & _ & ELn & _).
          rewrite Infl6B.RESTORE_eq in ELn. cbn [w_s] in ELn. rewrite length_mem, ELn, length_sR.
          destruct SRx as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LNR & _). exact LNR. }
        pose proof (InflateCarInflate.car_set_length _ _ CW (live_length_mem _ _) LR) as C2.
        rewrite length_twice in C2. exact C2. }
      assert (H0J : is_head sJ = 0).
      { unfold sJ. rewrite head_sL_mem.
        exact (loop_head0 ivar_16 flush _ (mkW sx cx rx) ltac:(rewrite went_head; exact H0T) ltac:(rewrite ELt; reflexivity)). }
      assert (IBJ : ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT).
      { unfold sJ. rewrite ibw_sL_mem.
        pose proof (ZiInflHmU.inf_loop_ibw ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))) as K.
        rewrite ELt, ZiInflHmU.ibw_went in K. cbn [snd w_s] in K. exact K. }
                                                                                        
      assert (KP : forall r, In r FL_KEEP ->
                PropExec.getr (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25
                                   y26 y27 y28 y29 y30 y31) r = PropExec.getr wR0 r)
        by (intros r Hr; rewrite <- EY; exact (RK4 r Hr)).
      assert (Y1 : y1 = ra) by (rewrite EY in E1'; rewrite Z_to_bv_bv_unsigned in E1'; exact E1').
      assert (Y2 : y2 = sp) by (rewrite EY in E2'; rewrite Z_to_bv_bv_unsigned in E2'; exact E2').
      assert (Y10 : y10 = Z_to_bv 64 (zr_rc zr)) by (rewrite EY in E10; exact E10).
      assert (Y3 : y3 = gp) by exact (KP 3%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y4 : y4 = tp) by exact (KP 4%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y8 : y8 = s0) by exact (KP 8%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y9 : y9 = s1) by exact (KP 9%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y18 : y18 = s2) by exact (KP 18%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y19 : y19 = s3) by exact (KP 19%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y20 : y20 = s4) by exact (KP 20%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y21 : y21 = s5) by exact (KP 21%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y22 : y22 = s6) by exact (KP 22%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y23 : y23 = s7) by exact (KP 23%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y24 : y24 = s8) by exact (KP 24%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y25 : y25 = s9) by exact (KP 25%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y26 : y26 = s10) by exact (KP 26%bv ltac:(unfold FL_KEEP; inlk)).
      assert (Y27 : y27 = s11) by exact (KP 27%bv ltac:(unfold FL_KEEP; inlk)).
      subst y1 y2 y3 y4 y8 y9 y10 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27.
      replace (Z_to_bv 64 (bv_unsigned ra)) with (ret_pc ra).
      2:{ pose proof (bv_unsigned_in_range 64 ra) as RR. change (bv_modulus 64) with (2 ^ 64) in RR.
          pose proof (ret_pc_even (bv_unsigned ra) ltac:(lia) RAE) as ERP. rewrite Z_to_bv_bv_unsigned in ERP.
          rewrite Z_to_bv_bv_unsigned. exact ERP. }
                                                                       
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
      pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE in SI, S47, ES, ENS.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
        as (RS1 & RS2 & RS3 & RS4 & RS5).
      clear RS2 SP16 RAE.
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      set (W4 := [(S, S + 7176)]).
      assert (MU4' : munch W4 m3 m4).
      { revert MU4. unfold U2Kit.fm_ivs, FlGen6u.wz, FlGen6u.iblocks, FlGen6u.FL_ISTATE_N.
        cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm]. rewrite W0. cbn [Z.eqb map fst snd app].
        rewrite !unsigned_lit by lia. intros MU; exact MU. }
      assert (DJ4 : forall A0 n, AddrUS.img_lo <= A0 -> A0 + n <= AddrUS.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
      { intros A0 n H1 H2 H3. unfold W4. cbn [disjoint_from]. repeat split; lia. }
      assert (OFF4 : forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> outside W4 a).
      { intros a Ha. unfold W4. cbn [outside]. repeat split; lia. }
      unfold ZiInflProofHkUEW.zi_hook_postD, ZiStmt2DUE.zi_hook_post_e.
      exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4.
      exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact CBRK|]. split; [exact FRM3|]. split; [unfold zr; cbn [zr_rc zret_of_icall]; try unfold Z_MEM_ERROR; lia|].
      split; [cbn [fold_right app]; rewrite d_alloc_n_sd, sd_blocks_selfD; reflexivity|].
      split; [unfold ZI2_TICKS in *; rewrite d_alloc_n_sd, m32_small by lia; lia|].
      split; [intros b []|].
      split; [constructor|].
      split; [cbn; first [exact I | constructor | reflexivity]|].
      split; [cbn [fold_right]; exact LBR|]. split; [reflexivity|].
      split.
      { cbn [app].
        eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP3| exact MU4'| exact WM4|].
        unfold W4. constructor; [right; right; exists blkS; split; [apply in_or_app; right; exact INS| cbn [fst snd]; lia]|].
        constructor. }
      split; [reflexivity|].
      split.
      { destruct AEF3 as (AR3 & NC3 & EL3 & (rest3 & RL3 & EXT3)).
        unfold dd_tick, PAEF_BLOCK, PAEF_EXT in AR3, NC3, EL3, EXT3.
        unfold aef_cells, PAEF_BLOCK, PAEF_EXT. cbn [d_sched32 d_alloc_n d_cfg sd_alloc_n sd_blocks] in *.
        split; [eapply rw_cells_transport; [exact AR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact NC3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        split; [eapply rw_cells_transport; [exact EL3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
        exists rest3. split; [exact RL3|].
        eapply (rw_cells_transport_n _ _ _ _ _ 4096); [reflexivity| exact EXT3| exact MU4'| exact WM4| apply DJ4; lia]. }
      split; [eapply U2Kit.mem_inv_munch; [exact MI3| exact MU4'|]; intros a Ha; apply OFF4; lia|].
      split.
      {                                                                                                 
        assert (ST1 : stk psegsUS m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
        assert (ST3h : stk psegsUS m3 (bv_unsigned sp - 320) (bv_unsigned sp)).
        { destruct ST1 as (_ & _ & STW1). split; [lia|]. split; [lia|]. intros a Ha.
          destruct (STW1 a ltac:(first [solve [clear - Ha LOSP; lia] | lia])) as (WV1 & bb & MR1).
          assert (CLa : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) a) by (left; first [solve [clear - Ha; lia] | lia]).
          assert (NXa : ~ (ZiStmtHkU.hi_X hi) a) by (let HXs := fresh "HXs" in intro HXs; apply HX_sub in HXs; revert HXs; unfold HookU.hook_X, PAEF_BLOCK; first [solve [clear - Ha ATL LOSP AL; lia] | lia]).
          destruct (RP3' a ltac:(first [solve [clear - Ha RSP; lia] | lia]) CLa NXa) as (E3 & W3).
          split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
        apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
        exact (stk_merge psegsUS m3 lo (bv_unsigned sp - 320) (bv_unsigned sp) ST3' ST3h ltac:(lia)). }
      split; [unfold RERRNO; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.has_deny]; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
      split.
      { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4, RAUXV_CELL.
        repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
      split.
      {                                                                                                                
                                                                                                                          
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        eapply rpres_trans.
        { eapply ZiInflProofHkUEQW.infl_rpres_R; try eassumption; try lia; congruence. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
        eapply rpres_of_munch'; [exact MU4'| exact WM4|].
        intros a Ha HC HX. unfold W4. cbn [outside].
        assert (XS : ~ (S <= a < S + 7176)).
        { intros Hx. apply HX. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| first [solve [clear - Hx ES ENS; lia] | lia]]. }
        repeat split; first [solve [clear - XS; lia] | lia]. }
                                                                   
      rewrite <- EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
                                                                                                                      
                                                                                                         
      assert (EZL_ : forall (A : Type) (l : list A), ZIface.zlength l = Prelim.zlength l) by reflexivity.
      rewrite (EZL_ _ inb), (EZL_ _ (zr_output zr)) in IZ4. rewrite (EZL_ _ (zr_output zr)) in NO4. clear EZL_.
      cbn [ip_strm ip_p] in IZ4.    
      

                                                                                                                 
                                                                                                                      
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - unfold sJ. rewrite <- LS. rewrite ZiKeepRq.rqp_set_mode, ZiKeepRq.lv_pre_rqp.
          exact (ZiKeepRq.went_loop_rqp _ _ _ _ _ _ ELt).
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      destruct (infl_D_P m1 m3 m4 ist' zr hd1 sJ CARJ H0J IBJ SQJ RQJ W0 WM1 (proj2 FM) RP3' WM4 (proj2 FM4) IR4 IZ4 DT4 HO4
                  NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR ONX (proj1 OCAP)) as (PM & SR4 & CU4 & OC4).
      split; [reflexivity|]. split; [exact PM|]. split; [exact SR4|]. split; [exact CU4|]. split; [exact OC4|].
      split; [exact CR4|]. split; [first [exact (proj2 NO4) | unfold ZIface.zlength, Prelim.zlength in *; lia]|].
      split; [intros NE; exfalso; exact (NE eq_refl)| exact FB].
    Qed.
  End Case.

  


                                                                                                                   
                                                                            
  Lemma infl_D_hp0Q :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (sz : Z),
                                                                           
      @RHeapHdr4.rheap_hdr4_stmt rc ->
                                             
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.c_brk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.s_ctx (ps_m st)) <> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Malloc.BrkUntried ->
                                                                                                                      
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      (HookGUE.zalloc_hook_denied_gE hi den_err) ->
                                              
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepU.srep_inf_h (ZiStmtHkU.hi_kind hi) m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      InflateCarDef.CAR ist -> ArmStmtSU.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrUS.img_lo \/ AddrUS.img_hi <= pv) -> rclient_range (LB ++ LBL) (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegsUS m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      InflPadPlace.pad_place psegsUS m inp ->
      (inp + zlength inb <= AddrUS.img_lo \/ AddrUS.img_hi <= inp - 4) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp)inp (zlength inb) ->
      (bv_unsigned sp <= inp -> bv_unsigned sp + 4 <= inp) ->
      inp + zlength inb <= ab ->                   
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegsUS m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ ((outp + out_cap <= AddrUS.img_lo \/ AddrUS.img_hi <= outp) \/ (ZiStmtZcEQWU.zi_out_rw_ok outp out_cap /\ MemRel.mapped m outp out_cap)) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (forall a, outp <= a < outp + out_cap -> ~ ZiStmtHkU.hi_X hi a) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
                                                                                                
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflProofHkUEW.infl_goal (hi := hi) den_err d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd.
  Proof using HDR_lo HX_sub.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk sz LAW CB0
           FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD
           PRE SR HAT CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR HS IAB INDJ OUT OCAP OPL OUTR OAB FLR ODJ ONX E0
           LXi ASKi AEB.
                                                
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
                                    
    unfold ZiRepU.srep_inf_h, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
                                                                                  
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    assert (Eh : h = 0).
    { pose proof SAt as (_ & GA & _). unfold ZRepU.gzh_addr in GA. unfold head_at in HAT. rewrite EHD in GA.
      revert GA HAT. destruct (is_head ist =? 0); intros GA HAT; [exact GA|].
      destruct GA as (_ & GA1 & GA2). rewrite HAT in GA1. injection GA1 as E1. lia. }
    subst h.
                                          
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgU.zmsgU_msg6 (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegsUS m (pv + AddrUS.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
                                                                
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite EASK; exact ASKi).
                                                                          
    destruct (ZiInflProofHkUEQW.infl_L1Q d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist sT S W junk PRE SQ SAt CUR OUT
                FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR HS INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI)
      as (_ & LW & APX).
                                                                                                                         
    assert (MR : let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                                      (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)).
    { pose proof (InflateResultOk.infl_result_ok (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist (mkZCall inb out_cap z)
                    flush CARi ZC N4') as RO.
      cbv zeta in RO |- *. destruct RO as (Q1 & Q2 & Q3 & Q4 & Q5 & FB & MS).
      split.
      { apply ZiInflMsgU.zmsgU_msg6. destruct MS as [EM|LM].
        - rewrite EM. cbn [zc_strm]. rewrite ZM. discriminate.
        - exact (ZiInflRHkUEW.zmsgU_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4 | exact FB]. }
    exact (infl_D_coreQ d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ RQ SAt OUT CB0
             None sz LAW ZAD CARi ZC N4G ASKi AEB (LW ASKWB None sz HASK) APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR HS PAD
             (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) ONX OAB MR).
  Qed.
End ZiInflD.
