(*        (Part D, the inflate DU lift's D case,           ;        's YES       ): the denied window request of
   ZiStmt2DU.inflate_stmtU at hp = 0, the twin of        's ZiInflWU.infl_G_core. zliftD replays [ZD tick] (no malloc);
   the machine runs J6U to the zalloc call (L1-W's infl_JW), the hook's denial (HookRawU.zalloc_hook_denied: a0 = 0,
   the client cells kept), then ICallN6.inflate_fl_denied to ra with Z_MEM_ERROR. The model's hooked result is the MEM
   return over the leave's lv_pre (ZiInflHmWU.hm_ask_den); SEQ_INFL16D carries it to the twin, whose leave is J6U's
   (lv_pre_leave). The exit keeps the blocks: no grant, no free. infl_D_hp0 then proves it from inflate_stmtU's own
   premises at hp = 0, as        's ZiInflGU does for G. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface InflateState Inflate InflateIeq InflateHead GzHeader Prog.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU RMalloc_ifaceP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require ZtHrepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpPres. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslZlibD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import LibRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZiStmtDU ZiStmt2DU HookU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiRepU HookRawU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflLiftU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiInflHmWU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflProofU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require H_updwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflWU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflMsgU ZiInflRU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateResultOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_LenF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_Cl3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflA_ClS. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflInvC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflWb0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require Import ZiCopyWalkULem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CkP Require Import BridgeKit RegsFull.
Require OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Import FlGen6u FlInf6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require StoreOk.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require HarnessFacts InflateHmBridge InflateCarDef InflateCarrier
     InflateCarInflate InflateInvCall InflateIeqApi InflateIeqHarness InflateIeq16 InflateIeq16D InflateInvApi InflatePHead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInflCarU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiSeqR. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zi Require ZiKeepRq.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU Require ZtKeepQ.   (*       's keeps of the requested pair on the hooked row *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICall6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICall6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require ICallN6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6U Require InflCallC. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflCtx6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6B. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require Infl6C.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require InflateArms InflateInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zi Require ZiInitCellU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
(*           speed (     step 1): lia without the div/mod cleanup pass *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
Module OP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.
Module OC := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.

(** two returns over icalls that agree as returns agree at any code *)
Lemma zret_mem_eq : forall c1 c2 r1 r2 r, zret_of_icall c1 r1 = zret_of_icall c2 r2 -> zret_of_icall c1 r = zret_of_icall c2 r.
Proof.
  intros c1 c2 r1 r2 r H.
  pose proof (f_equal zr_consumed H) as H1. pose proof (f_equal zr_output H) as H2. pose proof (f_equal zr_strm H) as H3.
  unfold zret_of_icall in *. cbn [zr_consumed zr_output zr_strm] in H1, H2, H3. rewrite H1, H2, H3. reflexivity.
Qed.

(** J6U's leave (Infl6C.sL / cL over Infl6B's RESTORE) is the bridge's lv_pre, at the MEM return *)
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

(** the windows and blocks of J6U's MEM exit are the leave's *)
Lemma ibw_sL_mem : forall s c r, ZiInflHmU.ibw (iset_mode (Infl6C.sL (Infl6B.sR s r) c r) MEM) = ZiInflHmU.ibw s.
Proof. intros s c r. unfold Infl6C.sL, Infl6B.sT, Infl6B.sR. destruct (Infl6B.noupd _ _); destruct s; reflexivity. Qed.

Lemma head_sL_mem : forall s c r, is_head (iset_mode (Infl6C.sL (Infl6B.sR s r) c r) MEM) = is_head s.
Proof. intros s c r. unfold Infl6C.sL, Infl6B.sT, Infl6B.sR. destruct (Infl6B.noupd _ _); destruct s; reflexivity. Qed.
Lemma head_set : forall s h, is_head (iset_head s h) = h. Proof. intros [] h; reflexivity. Qed.
Lemma whd_head0 : forall w, is_head (w_s w) = 0 -> InflatePHead.whd w 0 = w.
Proof. intros [s c r] H. unfold InflatePHead.whd. cbn [w_s w_c w_r] in *. rewrite (ZiInflWU.iset_head0 s H). reflexivity. Qed.
Lemma went_head : forall s zc, is_head (w_s (InflateHmBridge.went s zc)) = is_head s.
Proof.
  intros s zc. unfold InflateHmBridge.went, LOAD, wset_r. cbv zeta. cbn [w_s].
  destruct (is_mode s =? TYPE); [destruct s; reflexivity| reflexivity].
Qed.
(** the loop keeps the head *)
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
Local Ltac inlk := cbn [In]; repeat (first [ left; reflexivity | right ]).

(*           speed: a return's output and z_stream do not depend on its code; stated over a variable icall, so using them
   costs no conversion on the model's concrete icall (ZS1 / ZO1's reflexivity there: 1.7 s, and again in the Qed) *)
Lemma zret_out_rc : forall c r1 r2, zr_output (zret_of_icall c r1) = zr_output (zret_of_icall c r2).
Proof. reflexivity. Qed.
Lemma zret_strm_rc : forall c r1 r2, zr_strm (zret_of_icall c r1) = zr_strm (zret_of_icall c r2).
Proof. reflexivity. Qed.

Section ZiInflD.
  Context {rc : runConstT}.

  Section Case.
    Variables (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
              (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
              (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
              (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header).

    (** the goal's model step: the hooked run asks once, the schedule denies; the result is the MEM return over the
        hooked leave's lv_pre *)
    Lemma infl_D_model : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      exists wh wp hd1 items, sz = mul32 items 1 /\ 0 <= items < 2 ^ 32
        /\ InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist (mkZCall inb out_cap z)) = (InflateArms.SLeave, wp)
        /\ InflateHmBridge.srel wh wp
        /\ InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist (mkZCall inb out_cap z) flush hd
             (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])
           = Prog.MRet (((iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM,
                          zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR), hd1),
                        ZiInflHmWU.hk_after req_fa items 1 (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) [])).
    Proof.
      intros ans sz CARi ZC N4 ASK AEB.
      pose proof (proj1 (InflateCarrier.CAR_UIc ist) CARi) as (Ui & WCi & _ & _).
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush ist (mkZCall inb out_cap z) Ui ZC N4' WCi) as G.
      exact (ZiInflHmWU.hm_ask_den req_fa G0 ivar_16 ist (mkZCall inb out_cap z) flush hd
               (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans sz G ASK AEB).
    Qed.

    Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
    Variables (sT : inflate_state) (S W : Z) (junk : list byte).   (* sT: the twin's state (srep_inf's SEQ witness) *)
    Hypothesis PRE : zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab.
    Hypothesis SQ : InflateIeq.SEQ ist sT.
    Hypothesis RQ : ZiSeqR.rqp sT = ZiSeqR.rqp ist.   (* zlib 1.4: the twin holds the model's requested pair (SEQr) *)
    Hypothesis SAt : srep_inf_at m (bmap (d_blocks d) LBL) HA pv z sT S W 0.
    Hypothesis CUR : zi_cursors m pv inp (zlength inb) outp out_cap.
    Hypothesis OUT : rw_cells psegs m outp [CB (Z.to_nat out_cap) junk].

    #[local] Abbreviation wR0 := (ZiInflWU.wR0 ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                             pv flush).

    (** the D post's P half: J6U's MEM exit state sJ as srep's twin over the same blocks (no window); the z_stream, the
        state block and the output are writable and defined at the exit (entry wr_at, J6U's wmono, the hook's rpres) *)
    Lemma infl_D_P : forall (m1 m3 m4 : mem) (ist' : inflate_state) (zr : ZRet) (hd' : GzHeader.gz_header) (sJ : inflate_state),
      InflateCarDef.CAR sJ -> is_head sJ = 0 -> ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT ->
      InflateIeq.SEQ ist' sJ -> ZiSeqR.rqp sJ = ZiSeqR.rqp ist' -> W = 0 ->
      wmono psegs m m1 -> rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3 -> wmono psegs m3 m4 ->
      FL_IREP m4 (IP pv S W) sJ ->
      izs_cells FL_MSGA m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                (out_cap - zlength (zr_output zr)) (zr_strm zr) S AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook ->
      MemRel.cell Segs6u.s6u_segs m4 (pv + 88) 4 (zs_data_type (zr_strm zr)) ->
      ExSmallIface.holds Segs6u.s6u_segs m4 outp (zr_output zr) ->
      0 <= zlength (zr_output zr) <= out_cap -> -4 <= zr_consumed zr <= zlength inb ->
      ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr))) ->
      0 <= zs_total_in (zr_strm zr) < 2^64 -> 0 <= zs_total_out (zr_strm zr) < 2^64 -> 0 <= zs_adler (zr_strm zr) < 2^64 ->
      -2^31 <= zs_data_type (zr_strm zr) < 2^31 -> Forall (fun b => 0 <= b < 256) (zr_output zr) ->
      (pv + 112 <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv 112 ->
      (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) -> rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      0 <= out_cap ->
      Permutation (inf_blks ist) (inf_blks ist')
      /\ srep_inf m4 (bmap (d_blocks d) LBL) HA pv (zr_strm zr) ist'
      /\ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr))
                    (out_cap - zlength (zr_output zr))
      /\ (exists junk', rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr));
                                             CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']).
    Proof.
      intros m1 m3 m4 ist' zr hd' sJ CARJ H0J IBJ SQJ RQJ W0 WM1 RP3 WM4 IR4 IZ4 DT4 HO4 OL CR MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI
             OUTR OC0.
      pose proof PRE as (HP & _ & _ & _ & _ & _ & _ & ATL & LOSP & _ & _ & _ & _ & _ & _ & _ & AN0 & _ & _ & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL. pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (ZS0 & GA0 & _ & _ & _ & RGT & BLK & (WRS & _ & WRP) & (APS & _) & IVT).
      pose proof BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in ES, ENS.
      pose proof IVT as (_ & V2 & V3 & V4 & _).   (*           speed: the state block's alignment (S mod 8) unused *)
      unfold ZiInflHmU.ibw in IBJ. injection IBJ as SBJ WBJ LNJ.
      pose proof IR4 as ((SCJ & L1J & L2J & L3J & WCJ & _ & WLJ) & _ & _).
      cbn [FlGen6u.ip_p FlGen6u.ip_strm FlGen6u.ip_w] in SCJ, WCJ, WLJ.
      assert (LIB : forall b0, In b0 LB -> In b0 (LB ++ LBL)) by (intros b0 Hb0; apply in_or_app; left; exact Hb0).
      assert (CLR : forall a0 n0, rclient_range (LB ++ LBL) (bv_unsigned sp) a0 n0 ->
                      (a0 + n0 <= AddrU.img_lo \/ AddrU.img_hi <= a0) ->
                      forall y, a0 <= y < a0 + n0 -> rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) y /\ ~ hook_X y).
      { intros a0 n0 HRa HO y Hy. split.
        - eapply ZiInflWU.rcl_widen; [exact (RMalloc_iface.rclient_range_addr _ _ _ _ _ HRa Hy)| auto| lia].
        - unfold hook_X, PAEF_BLOCK. lia. }
      (* the z_stream, the state block and the output: writable and defined at the exit *)
      assert (SKP : stk psegs m4 pv (pv + 112)).
      { eapply ZiInflWU.stk_chain; [exact WRP| exact PVI| exact WM1| exact RP3| exact WM4|].
        exact (CLR pv 112 (ZiInflWU.rcr_widen _ _ _ _ _ PVR LIB) PVI). }
      assert (RS : rclient_range (LB ++ LBL) (bv_unsigned sp) S 7176)
        by (right; right; exists blkS; split; [apply in_or_app; right; exact INS| lia]).
      assert (SO : S + 7176 <= AddrU.img_lo \/ AddrU.img_hi <= S) by (unfold IS_SIZE, ISLayout.isl_SIZE in V2; lia).
      assert (SKS : stk psegs m4 S (S + 7176)).
      { eapply ZiInflWU.stk_chain; [exact WRS| exact SO| exact WM1| exact RP3| exact WM4|]. exact (CLR S 7176 RS SO). }
      assert (WRO : wr_at psegs m outp out_cap).
      { pose proof OUT as [_ WO]. cbn [cells_size csize Nat.add] in WO. rewrite Nat.add_0_r, Z2Nat.id in WO by lia.
        exact WO. }
      assert (SKO : stk psegs m4 outp (outp + out_cap)).
      { eapply ZiInflWU.stk_chain; [exact WRO| exact OUI| exact WM1| exact RP3| exact WM4|]. exact (CLR outp out_cap OUTR OUI). }
      pose proof ZS0 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & P0 & P8 & PB).
      destruct (ZiInflWU.zsrep_of_stk _ _ m4 pv S (zr_strm zr) _ _ _ _ SKP P0 P8 PB IZ4 DT4 MSG Q1 Q2 Q3 Q4) as [ZSJ CUJ].
      assert (OL' : 0 <= Z.of_nat (length (zr_output zr)) <= out_cap) by (unfold Prelim.zlength in OL; exact OL).
      split.
      { (* the ids: the twin's (SEQ) and J6U's exit's (ibw) *)
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        pose proof SQJ as SQJ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQJ0.
        destruct SQJ0 as (ECJ & _). injection ECJ as _ _ _ _ _ _ _ _ _ _ _ _ EWBq _ _ _ _ _ _ _ ESBq.
        unfold inf_blks. rewrite <- ESBq, <- EWBq, SBJ, WBJ, ESB0, EWB0. apply Permutation_refl. }
      split.
      { (* srep_inf at the exit: the twin is sJ, no window *)
        unfold srep_inf, ZiRepU.srep_inf_hz, ZiRepU.srep_inf_x_hz.
        exists sJ. split; [exact (conj SQJ RQJ)|]. exists S, W, 0.
        unfold ZiRepU.srep_inf_at_hz.
        split; [exact ZSJ|].
        split; [unfold ZRepU.gzh_addr; rewrite H0J; reflexivity|].
        split; [rewrite (ZiInflWU.iset_head0 _ H0J); exact SCJ|].
        split; [split; [exact L1J| split; [exact L2J| exact L3J]]|].
        split; [exact WCJ|].
        split; [exact (ZiInflCarU.isk_ranges_of_car _ CARJ)|].
        split; [unfold ZiRepU.isk_blocks_hz in *; rewrite SBJ, WBJ, LNJ; exact BLK|].
        split.
        { unfold ZiRepU.isk_wr, IS_SIZE, ISLayout.isl_SIZE.
          split; [exact (ZiInflWU.stk_wr _ _ _ SKS ltac:(lia))|].
          split; [intros HW; exfalso; exact (HW W0)| exact (ZiInflWU.stk_wr _ _ _ SKP ltac:(lia))]. }
        split.
        { unfold ZiRepU.isk_apart. split; [exact APS|]. intros HW. exfalso. exact (HW W0). }
        exact (ZiInflCarU.isk_inv_of_car _ sT S W CARJ IVT WBJ LNJ). }
      split; [exact CUJ|].
      destruct (ZiInflWU.out_cells_of_stk m4 outp out_cap (zr_output zr) SKO HO4 OL') as (junk' & OC). exists junk'. exact OC.
    Qed.

    (** THE D CASE: the hooked run asks, the schedule denies *)
  (*           speed: the Ltacs the moved suffixes define, hoisted *)

  (**           speed (     step 4): the suffix of infl_D_core from its S556 seam, a Section lemma of its own (own Qed) *)
  Lemma infl_D_core__s556 :
    forall (ans : option (Prog.blk * (Z → Z))),
    forall (ZAD : zalloc_hook_denied),
    forall (CARi : InflateCarDef.CAR ist),
    forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (N4 : zlength inb + 4 < 2 ^ 32),
    forall (items : Z),
    forall (ASK : (HarnessFacts.inflate_p ivar_16 ans ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = Some items),
    forall (AEB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    forall (regs' : bvmap 5 word),
    forall (m1 : mem),
    forall (nout : Z),
    forall (NO : 0 <= nout <= out_cap),
    forall (FM : Frame.frame_mod m m1 ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))),
    forall (W0 : W = 0),
    forall (MS1 : ZiInflProofU.OC.msteps psegs (@ZiInflProofU.OP.mkst (ZiInflProofU.OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs)) (@ZiInflProofU.OP.mkst (ZiInflProofU.OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) m1 (seg_rom psegs))),
    forall (R13 : getr regs' 13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook),
    forall (R10 : getr regs' 10 = Z_to_bv 64 0),
    forall (R11 : getr regs' 11 = Z_to_bv 64 items),
    forall (R12 : getr regs' 12 = Z_to_bv 64 1),
    forall (R2 : getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)),
    forall (R3 : getr regs' 3 = gp),
    forall (R4 : getr regs' 4 = tp),
    forall (TW : ICall6.TWF (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' {| ip_strm := pv; ip_p := S; ip_w := W |} inp outp sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m1),
    forall (APX : ZiInflProofU.infl_APX sp pv inp outp out_cap inb sT S W),
    forall (URO : ArmStmtP.prelro_cells0 m),
    forall (PVI : pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv),
    forall (PV0 : 0 < pv),
    forall (PVR : rclient_range LB (bv_unsigned sp) pv 112),
    forall (PVAB : pv + 112 <= ab),
    forall (OPL : 0 < outp ∧ (outp + out_cap <= AddrU.img_lo ∨ AddrU.img_hi <= outp)),
    forall (OUTR : rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap),
    forall (OCAP : 0 <= out_cap < 2 ^ 31),
    forall (INI : inp + zlength inb <= AddrU.img_lo ∨ AddrU.img_hi <= inp - 4),
    forall (INR : rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4)),
    forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ fp_strm pv a ∧ ¬ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a),
    forall (OAB : outp + out_cap <= ab),
    forall (wp wh : iw),
    let zr : ZRet := zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR in
    forall (MSG : ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr)))),
    forall (Q1 : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64),
    forall (Q2 : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64),
    forall (Q3 : 0 <= zs_adler (zr_strm zr) < 2 ^ 64),
    forall (Q4 : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31),
    forall (FB : Forall (λ b : Z, 0 <= b < 256) (zr_output zr)),
    forall (hd1 : GzHeader.gz_header),
    forall (IR32 : 0 <= items < 2 ^ 32),
    forall (ELp : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
    forall (SRL : InflateHmBridge.srel wh wp),
    let ist' : inflate_state := iset_mode (InflateHmBridge.lv_pre wh).1 MEM in
    forall (RUN : InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (ist', zr, hd1, ZiInflHmWU.hk_after req_fa items 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBR : lbl_rel (d_blocks d) LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m),
    forall (ST : stk psegs m lo (bv_unsigned sp)),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + ZI2_TICKS < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (AL : 140735332483072 <= ATOP),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (ER : regs' = mkR x1 (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 items) (Z_to_bv 64 1) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31),
    forall (IB : 0 <= items <= 2 ^ 23),
    forall (MU1 : munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)] ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1),
    forall (WM1 : wmono psegs m m1),
    forall (HPRE : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) tp fc lo ab),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR' : bvmap 5 word),
    forall (fc' : bv 32),
    forall (m3 : mem),
    forall (FRM3 : frm0 fc'),
    forall (HP3 : RHEAP st (LB ++ LBL) m3),
    forall (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)))),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv]),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (RP3 : rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320))) hook_X m1 m3),
    forall (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320),
    forall (RP3' : rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3),
    forall (ST3' : stk psegs m3 lo (bv_unsigned sp - 320)),
    let RH : bvmap 5 word := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6' in
    forall (TW3 : ICall6.TWF wR0 regs' {| ip_strm := pv; ip_p := S; ip_w := W |} inp outp sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m3),
    forall (RK : rkeep regs' RH FL_KEEP),
    forall (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)),
    forall (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)),
    forall (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB),
    forall (regs4 : bvmap 5 word),
    forall (m4 : mem),
    forall (sx : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (EL2 : InflateArms.inf_loop ivar_16 flush (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sx; w_c := cx; w_r := rx |})),
    forall (LN2 : HarnessFacts.leave_need flush (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx = true),
    forall (WB2 : is_window_blk sx = None),
    forall (MS4 : CatSim.msteps Segs6u.s6u_segs (@PropExec.mkst (PropExec.mkFP FR' fc') RH (Z_to_bv 64 FL_A_ZB) m3 (PropExec.seg_rom Segs6u.s6u_segs)) (@PropExec.mkst (PropExec.mkFP FR' fc') regs4 (Z_to_bv 64 (bv_unsigned ra)) m4 (PropExec.seg_rom Segs6u.s6u_segs))),
    forall (FM4 : Frame.frame_mod m3 m4 (wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))),
    let vD : InflCtx6.icv := ICallN6.cvD wR0 {| ip_strm := pv; ip_p := S; ip_w := W |} {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush (bv_unsigned sp) inp outp AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook in
    forall (E10 : PropExec.getr regs4 10 = Z_to_bv 64 (zr_rc zr)),
    forall (E2' : PropExec.getr regs4 2 = Z_to_bv 64 (bv_unsigned sp)),
    forall (E1' : PropExec.getr regs4 1 = Z_to_bv 64 (bv_unsigned ra)),
    forall (RK4 : rkeep wR0 regs4 FL_KEEP),
    forall (NO4 : 0 <= ir_put rx <= zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (EN4 : ZIface.zlength (zr_output zr) = ir_put rx),
    forall (CR4 : - (4) <= zr_consumed zr <= ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})),
    let sJ : inflate_state := iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM in
    forall (IR4 : FL_IREP m4 {| ip_strm := pv; ip_p := S; ip_w := W |} sJ),
    forall (IZ4 : izs_cells FL_MSGA m4 (ip_strm {| ip_strm := pv; ip_p := S; ip_w := W |}) (inp + zr_consumed zr) (ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) - zr_consumed zr) (outp + ir_put rx) (zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} - ir_put rx) (zr_strm zr) (ip_p {| ip_strm := pv; ip_p := S; ip_w := W |}) AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook),
    forall (HO4 : holds Segs6u.s6u_segs m4 outp (zr_output zr)),
    forall (DT4 : MemRel.cell Segs6u.s6u_segs m4 (ip_strm {| ip_strm := pv; ip_p := S; ip_w := W |} + 88) 4 (zs_data_type (zr_strm zr))),
    forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    forall (EY : regs4 = mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (zr_rc zr)) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31),
    forall (N4' : zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
    forall (HNO : 0 <= out_cap < 2 ^ 32),
    forall (sp0 : Z),
    forall (pdx : list Z),
    forall (SRx : InflateInv.SRNGq sx),
    forall (RL0 : 0 <= ir_left rx),
    forall (Rin : ir_in rx + 4 = ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4),
    forall (Rlo : ir_left rx <= ir_out rx <= zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (HI : ir_in rx = InflCtx6.cv_NI vD - 4),
    forall (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32),
    forall (LS : (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 = Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx),
    forall (LZ : zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR),
    forall (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, {| w_s := sx; w_c := cx; w_r := rx |})),
    forall (ZEQ : InflateIeqApi.zret_dteq (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR).2 (iset_mode (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 MEM, zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR).2),
    forall (SQR : InflateIeq.SEQ (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR).1 (iset_mode (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 MEM, zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR).1),
    forall (EDT : zs_data_type (zstrm_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2) = zs_data_type (zstrm_of_icall (InflateHmBridge.lv_pre wp).2)),
    forall (BR : InflateHmBridge.brel (ist', zr) (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR)),
    forall (ESN : (InflateHmBridge.lv_pre wh).2 = (InflateHmBridge.lv_pre wp).2),
    forall (SQJ : InflateIeq.SEQ ist' sJ),
    forall (EZ : zr = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR),
    forall (Hc : Inflate.inflateStateCheck ist = false),
    forall (Ui : InflateInvC.UIc (iset_head ist 0)),
    forall (WCi : InflateInvW.WCL ist),
    forall (RGp : InflateHmBridge.RG wp),
    forall (NN : InflateHmBridge.lv_so flush wp (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ≠ None),
    forall (ERM : (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 = zret_of_icall (InflateHmBridge.lv_pre wp).2 (InflateHmBridge.lv_ret flush wp)),
    forall (ZS1 : zr_strm (zret_of_icall (InflateHmBridge.lv_pre wp).2 (InflateHmBridge.lv_ret flush wp)) = zr_strm zr),
    forall (ZO1 : zr_output (zret_of_icall (InflateHmBridge.lv_pre wp).2 (InflateHmBridge.lv_ret flush wp)) = zr_output zr),
    forall (GA0 : ZRepU.gzh_addr HA (is_head sT) 0),
    forall (RGT : isk_ranges sT),
    forall (H0T : is_head sT = 0),
    forall (CART : InflateCarDef.CAR sT),
    forall (EASK : (HarnessFacts.inflate_p ivar_16 ans sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = (HarnessFacts.inflate_p ivar_16 ans ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2),
    forall (ASKt : (HarnessFacts.inflate_p ivar_16 ans sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = Some items),
    forall (UT : InflateInvC.UIc (iset_head sT 0)),
    forall (WCT : InflateInvW.WCL sT),
    forall (RGt : InflateHmBridge.RG (InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})).2),
    forall (wh' : iw),
    forall (hd1' : GzHeader.gz_header),
    forall (items' : Z),
    forall (SRt : ZiInflHmWU.HB.srel wh' {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (RUNt : InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_mode (ZiInflHmWU.HB.lv_pre wh').1 MEM, zret_of_icall (ZiInflHmWU.HB.lv_pre wh').2 Z_MEM_ERROR, hd1', ZiInflHmWU.hk_after req_fa items' 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})),
    forall (CW : InflateCarDef.CAR (iset_mode (ZiInflHmWU.HB.lv_pre wh').1 MEM)),
    forall (CARJ : InflateCarDef.CAR sJ),
    forall (H0J : is_head sJ = 0),
    forall (IBJ : ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT),
    forall (KP : ∀ r : reg, In r FL_KEEP → PropExec.getr (mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (zr_rc zr)) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) r = PropExec.getr wR0 r),
    forall (MU4 : munch (U2Kit.fm_ivs (wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (AH : ATOP <= 140737479966720),
    forall (blkS : block),
    forall (LBS : bmap (d_blocks d) LBL (is_self_blk sT) = Some blkS),
    forall (ES : S = blk_addr blkS + 32),
    forall (ENS : S + 7176 <= blk_addr blkS + blk_size blkS),
    forall (S0 : 0 < S),
    forall (SI : S + 7176 <= AddrU.img_lo ∨ AddrU.img_hi <= S),
    forall (S47 : S + 7176 <= 2 ^ 47),
    forall (INS : In blkS LBL),
    forall (RS1 : 0 < blk_addr blkS),
    forall (RS3 : 0 <= blk_size blkS),
    forall (RS4 : blk_addr blkS + blk_size blkS <= ATOP),
    forall (RS5 : blk_addr blkS + blk_size blkS <= AddrU.img_lo ∨ AddrU.img_hi <= blk_addr blkS),
    forall (OP0 : 0 < outp),
    forall (OUI : outp + out_cap <= AddrU.img_lo ∨ AddrU.img_hi <= outp),
    forall (AA : ATOP <= ab),
    let W4 : list (Z * Z) := [(S, S + 7176)] in
    forall (MU4' : munch W4 m3 m4),
    forall (DJ4 : ∀ A0 n : Z, AddrU.img_lo <= A0 → A0 + n <= AddrU.img_hi → 0 <= n → disjoint_from W4 A0 n),
    forall (OFF4 : ∀ a : Z, AddrU.img_lo <= a < AddrU.img_hi → outside W4 a),
    (@nil N) = (@nil N) ∧ Permutation (map fst (@nil (N * (bptr * Z))) ++ inf_blks ist) (inf_blks ist') ∧ srep_inf m4 (bmap (d_blocks (sd_alloc_n d (m32 (d_alloc_n d + 1)))) ((@nil block) ++ LBL)) HA pv (zr_strm zr) ist' ∧ zi_cursors m4 pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr)) ∧ (∃ junk' : list byte, rw_cells psegs m4 outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']) ∧ -4 <= zr_consumed zr <= zlength inb ∧ zlength (zr_output zr) <= out_cap ∧ (0 ≠ 0 → ZtHrepU.hrep m4 HA (is_head ist) hd1) ∧ Forall (λ b : Z, 0 <= b < 256) (zr_output zr).
  Proof.
    intros ans ZAD CARi ZC N4 items ASK AEB regs' m1 nout NO FM W0 MS1 R13 R10 R11 R12 R2 R3 R4 TW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB wp wh zr MSG Q1 Q2 Q3 Q4 FB hd1 IR32 ELp SRL ist' RUN HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB TP FRM SCH AN0 AN1 CFG IDS AL RSP x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER IB MU1 WM1 HPRE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 FRM3 HP3 AEF3 MI3 ST3 ERR3 AUX3 RP3 SPU RP3' ST3' RH TW3 RK G2 G1 EPC regs4 m4 sx cx rx EL2 LN2 WB2 MS4 FM4 vD E10 E2' E1' RK4 NO4 EN4 CR4 sJ IR4 IZ4 HO4 DT4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EY N4' HNO sp0 pdx SRx RL0 Rin Rlo HI HO LS LZ ELt ZEQ SQR EDT BR ESN SQJ EZ Hc Ui WCi RGp NN ERM ZS1 ZO1 GA0 RGT H0T CART EASK ASKt UT WCT RGt wh' hd1' items' SRt RUNt CW CARJ H0J IBJ KP MU4 WM4 AH blkS LBS ES ENS S0 SI S47 INS RS1 RS3 RS4 RS5 OP0 OUI AA W4 MU4' DJ4 OFF4.
      rewrite <- EN4 in IZ4, NO4. cbn [zc_input zc_avail_out] in IZ4, NO4, CR4.
      (* zlib 1.4 (       (b)): the exit twin's requested pair is the model's. The twin: the loop's exit from the
         twin's entry (ELt), then the leave's first part; the model: the hooked row keeps the pair (ZtKeepQ.ihm_rq) *)
      assert (RQJ : ZiSeqR.rqp sJ = ZiSeqR.rqp ist').
      { transitivity (ZiSeqR.rqp sT).
        - unfold sJ. rewrite <- LS. rewrite ZiKeepRq.rqp_set_mode, ZiKeepRq.lv_pre_rqp.
          exact (ZiKeepRq.went_loop_rqp _ _ _ _ _ _ ELt).
        - rewrite RQ. symmetry. exact (ZtKeepQ.ihm_rq _ _ _ _ _ _ _ _ _ _ _ _ RUN). }
      (*           speed: J6U's facts NO4 / IZ4 state ZIface.zlength, infl_D_P's premises this file's zlength (Prelim's):
         the same definition, but unifying them on the model's output list (zr) evaluated it (2.5 s each in the destruct
         below,       duP); rewrite them first by the equation over a variable list *)
      assert (ZLE : forall (A : Type) (l : list A), ZIface.zlength l = zlength l) by (intros; reflexivity).
      rewrite !ZLE in NO4. try rewrite !ZLE in IZ4.
      destruct (infl_D_P m1 m3 m4 ist' zr hd1 sJ CARJ H0J IBJ SQJ RQJ W0 WM1 RP3' WM4 IR4 IZ4 DT4 HO4
                  NO4 CR4 MSG Q1 Q2 Q3 Q4 FB PVI PVR OUI OUTR (proj1 OCAP)) as (PM & SR4 & CU4 & OC4).
      split; [reflexivity|]. split; [exact PM|]. split; [exact SR4|]. split; [exact CU4|]. split; [exact OC4|].
      (*           speed: the output bound straight from NO4; `unfold .. zlength in *` re-typed every hypothesis over
         the model's terms, 2.3 s of this Qed (stub copies t465 / t466) *)
      split; [exact CR4|]. split; [first [exact (proj2 NO4)| clear - NO4; unfold ZIface.zlength, Prelim.zlength in *; lia]|].
      split; [intros NE; exfalso; exact (NE eq_refl)| exact FB].
  Qed.

  (**           speed (     step 4): the suffix of infl_D_core from its S497 seam, a Section lemma of its own (own Qed) *)
  Lemma infl_D_core__s497 :
    forall (ans : option (Prog.blk * (Z → Z))),
    forall (ZAD : zalloc_hook_denied),
    forall (CARi : InflateCarDef.CAR ist),
    forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (N4 : zlength inb + 4 < 2 ^ 32),
    forall (items : Z),
    forall (ASK : (HarnessFacts.inflate_p ivar_16 ans ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = Some items),
    forall (AEB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    forall (regs' : bvmap 5 word),
    forall (m1 : mem),
    forall (nout : Z),
    forall (NO : 0 <= nout <= out_cap),
    forall (FM : Frame.frame_mod m m1 ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))),
    forall (W0 : W = 0),
    forall (MS1 : ZiInflProofU.OC.msteps psegs (@ZiInflProofU.OP.mkst (ZiInflProofU.OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs)) (@ZiInflProofU.OP.mkst (ZiInflProofU.OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) m1 (seg_rom psegs))),
    forall (R13 : getr regs' 13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook),
    forall (R10 : getr regs' 10 = Z_to_bv 64 0),
    forall (R11 : getr regs' 11 = Z_to_bv 64 items),
    forall (R12 : getr regs' 12 = Z_to_bv 64 1),
    forall (R2 : getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)),
    forall (R3 : getr regs' 3 = gp),
    forall (R4 : getr regs' 4 = tp),
    forall (TW : ICall6.TWF (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' {| ip_strm := pv; ip_p := S; ip_w := W |} inp outp sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m1),
    forall (APX : ZiInflProofU.infl_APX sp pv inp outp out_cap inb sT S W),
    forall (URO : ArmStmtP.prelro_cells0 m),
    forall (PVI : pv + 112 <= AddrU.img_lo ∨ AddrU.img_hi <= pv),
    forall (PV0 : 0 < pv),
    forall (PVR : rclient_range LB (bv_unsigned sp) pv 112),
    forall (PVAB : pv + 112 <= ab),
    forall (OPL : 0 < outp ∧ (outp + out_cap <= AddrU.img_lo ∨ AddrU.img_hi <= outp)),
    forall (OUTR : rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap),
    forall (OCAP : 0 <= out_cap < 2 ^ 31),
    forall (INI : inp + zlength inb <= AddrU.img_lo ∨ AddrU.img_hi <= inp - 4),
    forall (INR : rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4)),
    forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ fp_strm pv a ∧ ¬ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a),
    forall (OAB : outp + out_cap <= ab),
    forall (wp wh : iw),
    let zr : ZRet := zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR in
    forall (MSG : ZRepU.zmsgU (zs_msg (zr_strm zr)) = Some (FL_MSGA (zs_msg (zr_strm zr)))),
    forall (Q1 : 0 <= zs_total_in (zr_strm zr) < 2 ^ 64),
    forall (Q2 : 0 <= zs_total_out (zr_strm zr) < 2 ^ 64),
    forall (Q3 : 0 <= zs_adler (zr_strm zr) < 2 ^ 64),
    forall (Q4 : - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31),
    forall (FB : Forall (λ b : Z, 0 <= b < 256) (zr_output zr)),
    forall (hd1 : GzHeader.gz_header),
    forall (IR32 : 0 <= items < 2 ^ 32),
    forall (ELp : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
    forall (SRL : InflateHmBridge.srel wh wp),
    let ist' : inflate_state := iset_mode (InflateHmBridge.lv_pre wh).1 MEM in
    forall (RUN : InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (ist', zr, hd1, ZiInflHmWU.hk_after req_fa items 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBR : lbl_rel (d_blocks d) LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m),
    forall (ST : stk psegs m lo (bv_unsigned sp)),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + ZI2_TICKS < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (AL : 140735332483072 <= ATOP),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (ER : regs' = mkR x1 (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 items) (Z_to_bv 64 1) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31),
    forall (IB : 0 <= items <= 2 ^ 23),
    forall (MU1 : munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)] ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1),
    forall (WM1 : wmono psegs m m1),
    forall (HPRE : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) tp fc lo ab),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR' : bvmap 5 word),
    forall (fc' : bv 32),
    forall (m3 : mem),
    forall (FRM3 : frm0 fc'),
    forall (HP3 : RHEAP st (LB ++ LBL) m3),
    forall (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)))),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv]),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (RP3 : rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320))) hook_X m1 m3),
    forall (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320),
    forall (RP3' : rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3),
    forall (ST3' : stk psegs m3 lo (bv_unsigned sp - 320)),
    let RH : bvmap 5 word := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6' in
    forall (TW3 : ICall6.TWF wR0 regs' {| ip_strm := pv; ip_p := S; ip_w := W |} inp outp sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m3),
    forall (RK : rkeep regs' RH FL_KEEP),
    forall (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)),
    forall (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)),
    forall (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB),
    forall (regs4 : bvmap 5 word),
    forall (m4 : mem),
    forall (sx : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (EL2 : InflateArms.inf_loop ivar_16 flush (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sx; w_c := cx; w_r := rx |})),
    forall (LN2 : HarnessFacts.leave_need flush (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx = true),
    forall (WB2 : is_window_blk sx = None),
    forall (MS4 : CatSim.msteps Segs6u.s6u_segs (@PropExec.mkst (PropExec.mkFP FR' fc') RH (Z_to_bv 64 FL_A_ZB) m3 (PropExec.seg_rom Segs6u.s6u_segs)) (@PropExec.mkst (PropExec.mkFP FR' fc') regs4 (Z_to_bv 64 (bv_unsigned ra)) m4 (PropExec.seg_rom Segs6u.s6u_segs))),
    forall (FM4 : Frame.frame_mod m3 m4 (wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))),
    let vD : InflCtx6.icv := ICallN6.cvD wR0 {| ip_strm := pv; ip_p := S; ip_w := W |} {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush (bv_unsigned sp) inp outp AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook in
    forall (E10 : PropExec.getr regs4 10 = Z_to_bv 64 (zr_rc zr)),
    forall (E2' : PropExec.getr regs4 2 = Z_to_bv 64 (bv_unsigned sp)),
    forall (E1' : PropExec.getr regs4 1 = Z_to_bv 64 (bv_unsigned ra)),
    forall (RK4 : rkeep wR0 regs4 FL_KEEP),
    forall (NO4 : 0 <= ir_put rx <= zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (EN4 : ZIface.zlength (zr_output zr) = ir_put rx),
    forall (CR4 : - (4) <= zr_consumed zr <= ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})),
    let sJ : inflate_state := iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM in
    forall (IR4 : FL_IREP m4 {| ip_strm := pv; ip_p := S; ip_w := W |} sJ),
    forall (IZ4 : izs_cells FL_MSGA m4 (ip_strm {| ip_strm := pv; ip_p := S; ip_w := W |}) (inp + zr_consumed zr) (ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) - zr_consumed zr) (outp + ir_put rx) (zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} - ir_put rx) (zr_strm zr) (ip_p {| ip_strm := pv; ip_p := S; ip_w := W |}) AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook),
    forall (HO4 : holds Segs6u.s6u_segs m4 outp (zr_output zr)),
    forall (DT4 : MemRel.cell Segs6u.s6u_segs m4 (ip_strm {| ip_strm := pv; ip_p := S; ip_w := W |} + 88) 4 (zs_data_type (zr_strm zr))),
    forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    forall (EY : regs4 = mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (zr_rc zr)) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31),
    forall (N4' : zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
    forall (HNO : 0 <= out_cap < 2 ^ 32),
    forall (sp0 : Z),
    forall (pdx : list Z),
    forall (SRx : InflateInv.SRNGq sx),
    forall (RL0 : 0 <= ir_left rx),
    forall (Rin : ir_in rx + 4 = ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4),
    forall (Rlo : ir_left rx <= ir_out rx <= zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (HI : ir_in rx = InflCtx6.cv_NI vD - 4),
    forall (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32),
    forall (LS : (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 = Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx),
    forall (LZ : zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR),
    forall (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, {| w_s := sx; w_c := cx; w_r := rx |})),
    forall (ZEQ : InflateIeqApi.zret_dteq (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR).2 (iset_mode (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 MEM, zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR).2),
    forall (SQR : InflateIeq.SEQ (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR).1 (iset_mode (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 MEM, zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR).1),
    forall (EDT : zs_data_type (zstrm_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2) = zs_data_type (zstrm_of_icall (InflateHmBridge.lv_pre wp).2)),
    forall (BR : InflateHmBridge.brel (ist', zr) (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR)),
    forall (ESN : (InflateHmBridge.lv_pre wh).2 = (InflateHmBridge.lv_pre wp).2),
    forall (SQJ : InflateIeq.SEQ ist' sJ),
    forall (EZ : zr = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR),
    forall (Hc : Inflate.inflateStateCheck ist = false),
    forall (Ui : InflateInvC.UIc (iset_head ist 0)),
    forall (WCi : InflateInvW.WCL ist),
    forall (RGp : InflateHmBridge.RG wp),
    forall (NN : InflateHmBridge.lv_so flush wp (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ≠ None),
    forall (ERM : (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 = zret_of_icall (InflateHmBridge.lv_pre wp).2 (InflateHmBridge.lv_ret flush wp)),
    forall (ZS1 : zr_strm (zret_of_icall (InflateHmBridge.lv_pre wp).2 (InflateHmBridge.lv_ret flush wp)) = zr_strm zr),
    forall (ZO1 : zr_output (zret_of_icall (InflateHmBridge.lv_pre wp).2 (InflateHmBridge.lv_ret flush wp)) = zr_output zr),
    forall (GA0 : ZRepU.gzh_addr HA (is_head sT) 0),
    forall (RGT : isk_ranges sT),
    forall (H0T : is_head sT = 0),
    forall (CART : InflateCarDef.CAR sT),
    forall (EASK : (HarnessFacts.inflate_p ivar_16 ans sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = (HarnessFacts.inflate_p ivar_16 ans ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2),
    forall (ASKt : (HarnessFacts.inflate_p ivar_16 ans sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = Some items),
    forall (UT : InflateInvC.UIc (iset_head sT 0)),
    forall (WCT : InflateInvW.WCL sT),
    forall (RGt : InflateHmBridge.RG (InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})).2),
    forall (wh' : iw),
    forall (hd1' : GzHeader.gz_header),
    forall (items' : Z),
    forall (SRt : ZiInflHmWU.HB.srel wh' {| w_s := sx; w_c := cx; w_r := rx |}),
    forall (RUNt : InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_mode (ZiInflHmWU.HB.lv_pre wh').1 MEM, zret_of_icall (ZiInflHmWU.HB.lv_pre wh').2 Z_MEM_ERROR, hd1', ZiInflHmWU.hk_after req_fa items' 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})),
    forall (CW : InflateCarDef.CAR (iset_mode (ZiInflHmWU.HB.lv_pre wh').1 MEM)),
    forall (CARJ : InflateCarDef.CAR sJ),
    forall (H0J : is_head sJ = 0),
    forall (IBJ : ZiInflHmU.ibw sJ = ZiInflHmU.ibw sT),
    forall (KP : ∀ r : reg, In r FL_KEEP → PropExec.getr (mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (zr_rc zr)) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) r = PropExec.getr wR0 r),
    forall (MU4 : munch (U2Kit.fm_ivs (wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))) m3 m4),
    forall (WM4 : wmono psegs m3 m4),
    forall (AH : ATOP <= 140737479966720),
    forall (blkS : block),
    forall (LBS : bmap (d_blocks d) LBL (is_self_blk sT) = Some blkS),
    forall (ES : S = blk_addr blkS + 32),
    forall (ENS : S + 7176 <= blk_addr blkS + blk_size blkS),
    forall (S0 : 0 < S),
    forall (SI : S + 7176 <= AddrU.img_lo ∨ AddrU.img_hi <= S),
    forall (S47 : S + 7176 <= 2 ^ 47),
    forall (INS : In blkS LBL),
    forall (RS1 : 0 < blk_addr blkS),
    forall (RS3 : 0 <= blk_size blkS),
    forall (RS4 : blk_addr blkS + blk_size blkS <= ATOP),
    forall (RS5 : blk_addr blkS + blk_size blkS <= AddrU.img_lo ∨ AddrU.img_hi <= blk_addr blkS),
    forall (OP0 : 0 < outp),
    forall (OUI : outp + out_cap <= AddrU.img_lo ∨ AddrU.img_hi <= outp),
    forall (AA : ATOP <= ab),
    let W4 : list (Z * Z) := [(S, S + 7176)] in
    forall (MU4' : munch W4 m3 m4),
    forall (DJ4 : ∀ A0 n : Z, AddrU.img_lo <= A0 → A0 + n <= AddrU.img_hi → 0 <= n → disjoint_from W4 A0 n),
    forall (OFF4 : ∀ a : Z, AddrU.img_lo <= a < AddrU.img_hi → outside W4 a),
    zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd1) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc zr) (sd_alloc_n d (m32 (d_alloc_n d + 1))) st (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), fr = [] ∧ Permutation (map fst nb ++ inf_blks ist) (inf_blks ist') ∧ srep_inf m' L' HA pv (zr_strm zr) ist' ∧ zi_cursors m' pv (inp + zr_consumed zr) (zlength inb - zr_consumed zr) (outp + zlength (zr_output zr)) (out_cap - zlength (zr_output zr)) ∧ (∃ junk' : list byte, rw_cells psegs m' outp [CB (length (zr_output zr)) (to_bytes (zr_output zr)); CB (Z.to_nat (out_cap - zlength (zr_output zr))) junk']) ∧ -4 <= zr_consumed zr <= zlength inb ∧ zlength (zr_output zr) <= out_cap ∧ (0 ≠ 0 → ZtHrepU.hrep m' HA (is_head ist) hd1) ∧ Forall (λ b : Z, 0 <= b < 256) (zr_output zr)) (MS (mkR ra sp gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (zr_rc zr)) y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) FR' (ret_pc ra) fc' None m4 (seg_rom psegs)).
  Proof.
    intros ans ZAD CARi ZC N4 items ASK AEB regs' m1 nout NO FM W0 MS1 R13 R10 R11 R12 R2 R3 R4 TW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB wp wh zr MSG Q1 Q2 Q3 Q4 FB hd1 IR32 ELp SRL ist' RUN HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB TP FRM SCH AN0 AN1 CFG IDS AL RSP x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER IB MU1 WM1 HPRE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 FRM3 HP3 AEF3 MI3 ST3 ERR3 AUX3 RP3 SPU RP3' ST3' RH TW3 RK G2 G1 EPC regs4 m4 sx cx rx EL2 LN2 WB2 MS4 FM4 vD E10 E2' E1' RK4 NO4 EN4 CR4 sJ IR4 IZ4 HO4 DT4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EY N4' HNO sp0 pdx SRx RL0 Rin Rlo HI HO LS LZ ELt ZEQ SQR EDT BR ESN SQJ EZ Hc Ui WCi RGp NN ERM ZS1 ZO1 GA0 RGT H0T CART EASK ASKt UT WCT RGt wh' hd1' items' SRt RUNt CW CARJ H0J IBJ KP MU4 WM4 AH blkS LBS ES ENS S0 SI S47 INS RS1 RS3 RS4 RS5 OP0 OUI AA W4 MU4' DJ4 OFF4.
      unfold zi_hook_post.
      exists y5, y6, y7, y11, y12, y13, y14, y15, y16, y17, y28, y29, y30, y31, FR', fc', m4, errv.
      exists (@nil (N * (bptr * Z))), (@nil block), (@nil N), LBL.
      split; [reflexivity|]. split; [exact FRM3|]. split; [unfold zr; cbn [zr_rc zret_of_icall]; try unfold Z_MEM_ERROR; lia|].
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
      { (* the stack at the exit: [lo, sp - 320) the hook's, [sp - 320, sp) the entry's through rpres *)
        assert (ST1 : stk psegs m1 lo (bv_unsigned sp)) by (apply U2Kit.stk_wmono with (M := m); [exact ST| lia| exact WM1]).
        assert (ST3h : stk psegs m3 (bv_unsigned sp - 320) (bv_unsigned sp)).
        { destruct ST1 as (_ & _ & STW1). split; [lia|]. split; [lia|]. intros a Ha.
          destruct (STW1 a ltac:(lia)) as (WV1 & bb & MR1).
          assert (CLa : rclient_addr (LB ++ LBL) (bv_unsigned sp - 320) a) by (left; lia).
          (*           speed (     step 3): the stack facts alone (1.9 / 1.9 s with the whole context) *)
          assert (NXa : ~ hook_X a) by (unfold hook_X, PAEF_BLOCK; first [solve [clear - Ha LOSP ATL AL; lia]| lia]).
          destruct (RP3' a ltac:(first [solve [clear - Ha RSP LOSP ATL AL; lia]| lia]) CLa NXa) as (E3 & W3).
          split; [exact (W3 WV1)|]. exists bb. unfold mrd in *. rewrite E3. exact MR1. }
        apply U2Kit.stk_wmono with (M := m3); [| lia| exact WM4].
        exact (stk_merge psegs m3 lo (bv_unsigned sp - 320) (bv_unsigned sp) ST3' ST3h ltac:(lia)). }
      split; [unfold RERRNO; eapply rw_cells_transport; [exact ERR3| exact MU4'| exact WM4| apply DJ4; cbn [cells_size csize Nat.add]; lia]|].
      split.
      { eapply rauxv_ok_frame; [exact AUX3| exact MU4'| exact WM4|]. unfold W4, RAUXV_CELL.
        repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil. }
      split.
      { (* every client cell outside the statement's write set: the entry .. the call (      's infl_rpres_R), the hook
           (its rpres, hook_X inside zi2X), the rest of the call (the state block, in the stream's blocks) *)
        pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0.
        destruct SQ0 as (EC0 & _). injection EC0 as _ _ _ _ _ _ _ _ _ _ _ _ EWB0 _ _ _ _ _ _ _ ESB0.
        eapply rpres_trans.
        { eapply ZiInflProofU.infl_rpres_R; try eassumption; try lia; congruence. }
        eapply rpres_trans.
        { eapply rpres_weaken; [exact RP3'| lia| auto| intros a Ha; right; right; right; right; exact Ha]. }
        eapply rpres_of_munch'; [exact MU4'| exact WM4|].
        intros a Ha HC HX. unfold W4. cbn [outside].
        assert (XS : ~ (S <= a < S + 7176)).
        { intros Hx. apply HX. right; left. exists (is_self_blk ist), blkS. split; [unfold inf_blks; left; reflexivity|].
          split; [rewrite <- ESB0; exact LBS| first [solve [clear - Hx ES ENS; lia]| lia]]. }   (*           speed: 2.0 s *)
        repeat split; lia. }
      (* ---- THE P PREDICATE: infl_D_P at J6U's exit state ---- *)
      exact (infl_D_core__s556 ans ZAD CARi ZC N4 items ASK AEB regs' m1 nout NO FM W0 MS1 R13 R10 R11 R12 R2 R3 R4 TW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB wp wh MSG Q1 Q2 Q3 Q4 FB hd1 IR32 ELp SRL RUN HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB TP FRM SCH AN0 AN1 CFG IDS AL RSP x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER IB MU1 WM1 HPRE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 FRM3 HP3 AEF3 MI3 ST3 ERR3 AUX3 RP3 SPU RP3' ST3' TW3 RK G2 G1 EPC regs4 m4 sx cx rx EL2 LN2 WB2 MS4 FM4 E10 E2' E1' RK4 NO4 EN4 CR4 IR4 IZ4 HO4 DT4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EY N4' HNO sp0 pdx SRx RL0 Rin Rlo HI HO LS LZ ELt ZEQ SQR EDT BR ESN SQJ EZ Hc Ui WCi RGp NN ERM ZS1 ZO1 GA0 RGT H0T CART EASK ASKt UT WCT RGt wh' hd1' items' SRt RUNt CW CARJ H0J IBJ KP MU4 WM4 AH blkS LBS ES ENS S0 SI S47 INS RS1 RS3 RS4 RS5 OP0 OUI AA MU4' DJ4 OFF4).
  Qed.

  (**           speed (     step 4): the suffix of infl_D_core from its S388 seam, a Section lemma of its own (own Qed) *)
  Lemma infl_D_core__s388 :
    forall (ans : option (Prog.blk * (Z → Z))),
    forall (ZAD : zalloc_hook_denied),
    forall (CARi : InflateCarDef.CAR ist),
    forall (ZC : InflateInvCall.zcall_ok {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (N4 : zlength inb + 4 < 2 ^ 32),
    forall (items : Z),
    forall (ASK : (HarnessFacts.inflate_p ivar_16 ans ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).2 = Some items),
    forall (AEB : aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true),
    forall (regs' : bvmap 5 word),
    forall (m1 : mem),
    forall (nout : Z),
    forall (NO : 0 <= nout <= out_cap),
    forall (FM : Frame.frame_mod m m1 ((Z_to_bv 64 (bv_unsigned sp - 464), 464) :: (Z_to_bv 64 pv, 112) :: (Z_to_bv 64 outp, nout) :: wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))),
    forall (W0 : W = 0),
    forall (MS1 : ZiInflProofU.OC.msteps psegs (@ZiInflProofU.OP.mkst (ZiInflProofU.OP.mkFP FR fc) (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) (Z_to_bv 64 U_INFLATE) m (seg_rom psegs)) (@ZiInflProofU.OP.mkst (ZiInflProofU.OP.mkFP FR fc) regs' (Z_to_bv 64 (addr! (AddrU.f_updatewindow + 0x6c))) m1 (seg_rom psegs))),
    forall (R13 : getr regs' 13 = Z_to_bv 64 AddrU.f_fa_zalloc_hook),
    forall (R10 : getr regs' 10 = Z_to_bv 64 0),
    forall (R11 : getr regs' 11 = Z_to_bv 64 items),
    forall (R12 : getr regs' 12 = Z_to_bv 64 1),
    forall (R2 : getr regs' 2 = Z_to_bv 64 (bv_unsigned sp - 320)),
    forall (R3 : getr regs' 3 = gp),
    forall (R4 : getr regs' 4 = tp),
    forall (TW : ICall6.TWF (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) regs' {| ip_strm := pv; ip_p := S; ip_w := W |} inp outp sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m1),
    forall (APX : ZiInflProofU.infl_APX sp pv inp outp out_cap inb sT S W),
    forall (URO : ArmStmtP.prelro_cells0 m),
    forall (PVI : pv + ZSTRM_SIZE' <= AddrU.img_lo ∨ AddrU.img_hi <= pv),
    forall (PV0 : 0 < pv),
    forall (PVR : rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE'),
    forall (PVAB : pv + ZSTRM_SIZE' <= ab),
    forall (OPL : 0 < outp ∧ (outp + out_cap <= AddrU.img_lo ∨ AddrU.img_hi <= outp)),
    forall (OUTR : rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap),
    forall (OCAP : 0 <= out_cap < 2 ^ 31),
    forall (INI : inp + zlength inb <= AddrU.img_lo ∨ AddrU.img_hi <= inp - 4),
    forall (INR : rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4)),
    forall (ODJ : ∀ a : Z, outp <= a < outp + out_cap → ¬ fp_strm pv a ∧ ¬ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a),
    forall (OAB : outp + out_cap <= ab),
    forall (MR : let rM := (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush).1.2 in ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM))) ∧ 0 <= zs_total_in (zr_strm rM) < 2 ^ 64 ∧ 0 <= zs_total_out (zr_strm rM) < 2 ^ 64 ∧ 0 <= zs_adler (zr_strm rM) < 2 ^ 64 ∧ - 2 ^ 31 <= zs_data_type (zr_strm rM) < 2 ^ 31 ∧ Forall (λ b : Z, 0 <= b < 256) (zr_output rM)),
    forall (wh wp : iw),
    forall (hd1 : GzHeader.gz_header),
    forall (IR32 : 0 <= items < 2 ^ 32),
    forall (ELp : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, wp)),
    forall (SRL : InflateHmBridge.srel wh wp),
    forall (RUN : InflateHead.inflate_hm ivar_16 (hooksD req_fa G0) ist {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush hd {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |} = Prog.MRet (iset_mode (InflateHmBridge.lv_pre wh).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR, hd1, ZiInflHmWU.hk_after req_fa items 1 {| zg_tick := d_alloc_n d; zg_sched32 := d_sched32 d; zg_cfg := d_cfg d; zg_log := [] |})),
    forall (HP : RHEAP st (LB ++ LBL) m),
    forall (LBR : lbl_rel (d_blocks d) LBL),
    forall (AEF : aef_cells psegs PAEF_BLOCK PAEF_EXT m d),
    forall (ERR : rw_cells psegs m RERRNO [C4 errv]),
    forall (AUX : rauxv_ok m ab),
    forall (MI : mem_inv psegs m),
    forall (ST : stk psegs m lo (bv_unsigned sp)),
    forall (ATL : ATOP <= lo),
    forall (LOSP : lo + 16384 <= bv_unsigned sp),
    forall (SPAB : bv_unsigned sp <= ab),
    forall (AB : ab <= 2 ^ 47),
    forall (TP : tp = Z_to_bv 64 RATP),
    forall (RAE : bv_unsigned ra mod 2 = 0),
    forall (FRM : frm0 fc),
    forall (SCH : 0 <= d_sched32 d < 2 ^ 32),
    forall (AN0 : 0 <= d_alloc_n d),
    forall (AN1 : d_alloc_n d + ZI2_TICKS < 2 ^ 31),
    forall (CFG : Forall (λ b : Z, 0 <= b < 256) (d_cfg d)),
    forall (IDS : ids_ok (d_blocks d) (d_alloc_n d)),
    forall (AL : 140735332483072 <= ATOP),
    forall (RSP : 0 <= bv_unsigned sp < 2 ^ 64),
    forall (x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    forall (ER : regs' = mkR x1 (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp x5 x6 x7 x8 x9 x10 (Z_to_bv 64 items) (Z_to_bv 64 1) (Z_to_bv 64 AddrU.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31),
    forall (IB : 0 <= items <= 2 ^ 23),
    forall (MU1 : munch ([(bv_unsigned sp - 464, bv_unsigned sp); (pv, pv + 112); (outp, outp + nout); (S, S + 7176)] ++ (if W =? 0 then [] else [(W, W + arr_len (is_window sT))])) m m1),
    forall (WM1 : wmono psegs m m1),
    forall (HPRE : hook_preR d st (LB ++ LBL) m1 errv (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) tp fc lo ab),
    forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
    forall (FR' : bvmap 5 word),
    forall (fc' : bv 32),
    forall (m3 : mem),
    forall (FRM3 : frm0 fc'),
    forall (HP3 : RHEAP st (LB ++ LBL) m3),
    forall (AEF3 : aef_cells psegs PAEF_BLOCK PAEF_EXT m3 (dd_tick d)),
    forall (MI3 : mem_inv psegs m3),
    forall (ST3 : stk psegs m3 lo (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)))),
    forall (ERR3 : rw_cells psegs m3 RERRNO [C4 errv]),
    forall (AUX3 : rauxv_ok m3 ab),
    forall (RP3 : rpres (LB ++ LBL) (bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320))) hook_X m1 m3),
    forall (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320),
    forall (RP3' : rpres (LB ++ LBL) (bv_unsigned sp - 320) hook_X m1 m3),
    forall (ST3' : stk psegs m3 lo (bv_unsigned sp - 320)),
    let RH : bvmap 5 word := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6' in
    forall (TW3 : ICall6.TWF wR0 regs' {| ip_strm := pv; ip_p := S; ip_w := W |} inp outp sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m3),
    forall (RK : rkeep regs' RH FL_KEEP),
    forall (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)),
    forall (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)),
    forall (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB),
    forall (regs4 : bvmap 5 word),
    forall (m4 : mem),
    forall (sx : inflate_state),
    forall (cx : icall),
    forall (rx : iregs),
    forall (EL2 : InflateArms.inf_loop ivar_16 flush (InflateInvApi.W1M sT (icall_of_zcall {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})) = (InflateArms.SLeave, {| w_s := sx; w_c := cx; w_r := rx |})),
    forall (LN2 : HarnessFacts.leave_need flush (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx = true),
    forall (WB2 : is_window_blk sx = None),
    forall (MS4 : CatSim.msteps Segs6u.s6u_segs (@PropExec.mkst (PropExec.mkFP FR' fc') RH (Z_to_bv 64 FL_A_ZB) m3 (PropExec.seg_rom Segs6u.s6u_segs)) (@PropExec.mkst (PropExec.mkFP FR' fc') regs4 (Z_to_bv 64 (bv_unsigned ra)) m4 (PropExec.seg_rom Segs6u.s6u_segs))),
    forall (FM4 : Frame.frame_mod m3 m4 (wz (iblocks {| ip_strm := pv; ip_p := S; ip_w := W |} (2 ^ is_wbits sT)))),
    let vD : InflCtx6.icv := ICallN6.cvD wR0 {| ip_strm := pv; ip_p := S; ip_w := W |} {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} flush (bv_unsigned sp) inp outp AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook in
    forall (E10 : PropExec.getr regs4 10 = Z_to_bv 64 (zr_rc (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR))),
    forall (E2' : PropExec.getr regs4 2 = Z_to_bv 64 (bv_unsigned sp)),
    forall (E1' : PropExec.getr regs4 1 = Z_to_bv 64 (bv_unsigned ra)),
    forall (RK4 : rkeep wR0 regs4 FL_KEEP),
    forall (NO4 : 0 <= ir_put rx <= zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (EN4 : ZIface.zlength (zr_output (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR)) = ir_put rx),
    forall (CR4 : - (4) <= zr_consumed (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR) <= ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |})),
    forall (IR4 : FL_IREP m4 {| ip_strm := pv; ip_p := S; ip_w := W |} (iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM)),
    forall (IZ4 : izs_cells FL_MSGA m4 (ip_strm {| ip_strm := pv; ip_p := S; ip_w := W |}) (inp + zr_consumed (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR)) (ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) - zr_consumed (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR)) (outp + ir_put rx) (zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |} - ir_put rx) (zr_strm (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR)) (ip_p {| ip_strm := pv; ip_p := S; ip_w := W |}) AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook),
    forall (HO4 : holds Segs6u.s6u_segs m4 outp (zr_output (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR))),
    forall (DT4 : MemRel.cell Segs6u.s6u_segs m4 (ip_strm {| ip_strm := pv; ip_p := S; ip_w := W |} + 88) 4 (zs_data_type (zr_strm (zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR)))),
    forall (y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    forall (EY : regs4 = mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31),
    forall (N4' : zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4 < 2 ^ 32),
    forall (HNO : 0 <= out_cap < 2 ^ 32),
    forall (sp0 : Z),
    forall (pdx : list Z),
    forall (SRx : InflateInv.SRNGq sx),
    forall (RL0 : 0 <= ir_left rx),
    forall (Rin : ir_in rx + 4 = ZIface.zlength (zc_input {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) + 4),
    forall (Rlo : ir_left rx <= ir_out rx <= zc_avail_out {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}),
    forall (HI : ir_in rx = InflCtx6.cv_NI vD - 4),
    forall (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32),
    forall (LS : (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 = Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx),
    forall (LZ : zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR),
    forall (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT {| CkZAgree.ZI.zc_input := inb; CkZAgree.ZI.zc_avail_out := out_cap; CkZAgree.ZI.zc_strm := z |}) = (InflateArms.SLeave, {| w_s := sx; w_c := cx; w_r := rx |})),
    forall (ZEQ : InflateIeqApi.zret_dteq (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR).2 (iset_mode (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 MEM, zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR).2),
    forall (SQR : InflateIeq.SEQ (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR).1 (iset_mode (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).1 MEM, zret_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2 Z_MEM_ERROR).1),
    forall (EDT : zs_data_type (zstrm_of_icall (InflateHmBridge.lv_pre {| w_s := sx; w_c := cx; w_r := rx |}).2) = zs_data_type (zstrm_of_icall (InflateHmBridge.lv_pre wp).2)),
    forall (BR : InflateHmBridge.brel (iset_mode (InflateHmBridge.lv_pre wh).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR) (iset_mode (InflateHmBridge.lv_pre wp).1 MEM, zret_of_icall (InflateHmBridge.lv_pre wp).2 Z_MEM_ERROR)),
    forall (ESN : (InflateHmBridge.lv_pre wh).2 = (InflateHmBridge.lv_pre wp).2),
    forall (SQJ : InflateIeq.SEQ (iset_mode (InflateHmBridge.lv_pre wh).1 MEM) (iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM)),
    forall (EZ : zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR),
    zi_hook_post (zi2X ZtHrepU.hfp (bmap (d_blocks d) LBL) HA pv ist outp out_cap 0 hd1) d st LB LBL m ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo ab (zr_rc (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR)) (sd_alloc_n d (m32 (d_alloc_n d + 1))) st (λ (m' : mem) (L' : N → option block) (nb : list (N * (bptr * Z))) (fr : list N), fr = [] ∧ Permutation (map fst nb ++ inf_blks ist) (inf_blks (iset_mode (InflateHmBridge.lv_pre wh).1 MEM)) ∧ srep_inf m' L' HA pv (zr_strm (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR)) (iset_mode (InflateHmBridge.lv_pre wh).1 MEM) ∧ zi_cursors m' pv (inp + zr_consumed (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR)) (zlength inb - zr_consumed (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR)) (outp + zlength (zr_output (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR))) (out_cap - zlength (zr_output (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR))) ∧ (∃ junk' : list byte, rw_cells psegs m' outp [CB (length (zr_output (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR))) (to_bytes (zr_output (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR))); CB (Z.to_nat (out_cap - zlength (zr_output (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR)))) junk']) ∧ -4 <= zr_consumed (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR) <= zlength inb ∧ zlength (zr_output (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR)) <= out_cap ∧ (0 ≠ 0 → ZtHrepU.hrep m' HA (is_head ist) hd1) ∧ Forall (λ b : Z, 0 <= b < 256) (zr_output (zret_of_icall (InflateHmBridge.lv_pre wh).2 Z_MEM_ERROR))) (MS (mkR y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) FR' (Z_to_bv 64 (bv_unsigned ra)) fc' None m4 (seg_rom psegs)).
  Proof.
    intros ans ZAD CARi ZC N4 items ASK AEB regs' m1 nout NO FM W0 MS1 R13 R10 R11 R12 R2 R3 R4 TW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR wh wp hd1 IR32 ELp SRL RUN HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB TP RAE FRM SCH AN0 AN1 CFG IDS AL RSP x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER IB MU1 WM1 HPRE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 FRM3 HP3 AEF3 MI3 ST3 ERR3 AUX3 RP3 SPU RP3' ST3' RH TW3 RK G2 G1 EPC regs4 m4 sx cx rx EL2 LN2 WB2 MS4 FM4 vD E10 E2' E1' RK4 NO4 EN4 CR4 IR4 IZ4 HO4 DT4 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY N4' HNO sp0 pdx SRx RL0 Rin Rlo HI HO LS LZ ELt ZEQ SQR EDT BR ESN SQJ EZ.
      set (ist' := iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM) in *.
      set (zr := zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR) in *.
      set (sJ := iset_mode (Infl6C.sL (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) MEM) in *.
      rewrite <- EZ in E10, EN4, CR4, IZ4, HO4, DT4.
      (* the model result's facts (MR, at the would-be grant: same z_stream and output, leave_same) *)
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
        by (unfold zr; rewrite ESN; apply zret_out_rc).
      cbv zeta in MR. rewrite ERM, ZS1, ZO1 in MR.
      destruct MR as (MSG & Q1 & Q2 & Q3 & Q4 & FB).
      (* J6U's exit state: the carrier (car_inflate on the twin's own denied run), the head, the blocks *)
      pose proof SAt as (_ & GA0 & _ & _ & _ & RGT & _).
      assert (H0T : is_head sT = 0).
      { unfold ZRepU.gzh_addr in GA0. destruct (is_head sT =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| lia]. }
      pose proof (ZiInflCarU.CAR_SEQ ist sT CARi SQ RGT) as CART.
      destruct (InflateIeq16.SEQ_INFL16 ans ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _ & _).
      assert (ASKt : snd (HarnessFacts.inflate_p ivar_16 ans sT (mkZCall inb out_cap z) flush) = Some items)
        by (rewrite EASK; exact ASK).
      pose proof (proj1 (InflateCarrier.CAR_UIc sT) CART) as (UT & WCT & _ & _).
      pose proof (InflateHmBridge.rg_exit ivar_16 flush sT (mkZCall inb out_cap z) UT ZC N4' WCT) as RGt.
      destruct (ZiInflHmWU.hm_ask_den req_fa G0 ivar_16 sT (mkZCall inb out_cap z) flush hd
                  (mkG (d_alloc_n d) (d_sched32 d) (d_cfg d) []) ans items RGt ASKt AEB)
        as (wh' & wp' & hd1' & items' & _ & _ & ELt' & SRt & RUNt).
      rewrite ELt in ELt'. injection ELt' as Ewp. subst wp'.
      pose proof (InflateCarInflate.car_inflate ivar_16 (hooksD req_fa G0) sT (mkZCall inb out_cap z) flush hd _ _ _ eq_refl
                    ZC N4' RUNt CART) as CW.
      cbn [fst] in CW.
      assert (CARJ : InflateCarDef.CAR sJ).
      { unfold sJ. rewrite <- LS.
        destruct SRt as [-> | (l & -> & _ & _)]; [exact CW|].
        rewrite InflateHmBridge.lv_pre_len in CW. cbn [fst] in CW. rewrite InflateCarInflate.mode_length in CW.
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
      (* ---- the exit registers: ra, sp, a0 = rc, the callee-saved of the entry ---- *)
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
      clear RAE.   (*           speed: spent (a mod fact) *)
      (* ---- J6U's writes after the hook: the state block only ---- *)
      destruct (U2Kit.munch_of_frame_mod _ _ _ FM4) as [MU4 WM4].
      pose proof (@ATOP_hi rc) as AH.
      pose proof SAt as (_ & _ & _ & _ & _ & _ & BLK & _ & _ & IV).
      destruct BLK as ((blkS & LBS & ES & ENS) & _). pose proof (bmap_In _ _ _ _ LBS) as INS.
      destruct IV as (_ & (S0 & SI) & S47 & _). unfold IS_SIZE, ISLayout.isl_SIZE, HookU.HOOK_HDR in SI, S47, ES, ENS.
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ blkS HP (in_or_app _ _ _ (or_intror INS)))
        as (RS1 & RS2 & RS3 & RS4 & RS5).
      clear RS2.   (*           speed: the block's alignment (a mod fact), unused *)
      pose proof OPL as (OP0 & OUI). unfold ZSTRM_SIZE' in PVI, PVR, PVAB.
      assert (AA : ATOP <= ab)
        by (destruct AUX as (av & _ & _ & rnd & _ & _ & _ & AA & _); exact AA).
      set (W4 := [(S, S + 7176)]).
      assert (MU4' : munch W4 m3 m4).
      { revert MU4. unfold U2Kit.fm_ivs, FlGen6u.wz, FlGen6u.iblocks, FlGen6u.FL_ISTATE_N.
        cbn [map fst snd FlGen6u.ip_p FlGen6u.ip_w FlGen6u.ip_strm]. rewrite W0. cbn [Z.eqb map fst snd app].
        rewrite !unsigned_lit by lia. intros MU; exact MU. }
      assert (DJ4 : forall A0 n, AddrU.img_lo <= A0 -> A0 + n <= AddrU.img_hi -> 0 <= n -> disjoint_from W4 A0 n).
      { intros A0 n H1 H2 H3. unfold W4. cbn [disjoint_from]. repeat split; lia. }
      assert (OFF4 : forall a, AddrU.img_lo <= a < AddrU.img_hi -> outside W4 a).
      { intros a Ha. unfold W4. cbn [outside]. repeat split; lia. }
      exact (infl_D_core__s497 ans ZAD CARi ZC N4 items ASK AEB regs' m1 nout NO FM W0 MS1 R13 R10 R11 R12 R2 R3 R4 TW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB wp wh MSG Q1 Q2 Q3 Q4 FB hd1 IR32 ELp SRL RUN HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB TP FRM SCH AN0 AN1 CFG IDS AL RSP x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER IB MU1 WM1 HPRE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 FRM3 HP3 AEF3 MI3 ST3 ERR3 AUX3 RP3 SPU RP3' ST3' TW3 RK G2 G1 EPC regs4 m4 sx cx rx EL2 LN2 WB2 MS4 FM4 E10 E2' E1' RK4 NO4 EN4 CR4 IR4 IZ4 HO4 DT4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EY N4' HNO sp0 pdx SRx RL0 Rin Rlo HI HO LS LZ ELt ZEQ SQR EDT BR ESN SQJ EZ Hc Ui WCi RGp NN ERM ZS1 ZO1 GA0 RGT H0T CART EASK ASKt UT WCT RGt wh' hd1' items' SRt RUNt CW CARJ H0J IBJ KP MU4 WM4 AH blkS LBS ES ENS S0 SI S47 INS RS1 RS3 RS4 RS5 OP0 OUI AA MU4' DJ4 OFF4).
  Qed.

    Lemma infl_D_core : forall (ans : option (Prog.blk * (Z -> Z))) (sz : Z),
      zalloc_hook_denied ->
      InflateCarDef.CAR ist -> InflateInvCall.zcall_ok (mkZCall inb out_cap z) -> zlength inb + 4 < 2 ^ 32 ->
      snd (HarnessFacts.inflate_p ivar_16 ans ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflProofU.infl_JW m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
        pv flush inp outp out_cap inb z sT S W sz ->
      ZiInflProofU.infl_APX sp pv inp outp out_cap inb sT S W ->
      ArmStmtP.prelro_cells0 m ->
      (* inflate_stmtU's placement premises *)
      (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> 0 < pv -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab -> 0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap -> 0 <= out_cap < 2^31 ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      (forall a, outp <= a < outp + out_cap -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      outp + out_cap <= ab ->
      (* the model's result facts at the hooks' would-be grant (       's G premise): the denied result carries the same
         z_stream and output (the leave's lv_pre) *)
      (let rM := snd (fst (HarnessFacts.inflate_p ivar_16 (Some (Z.to_N (d_alloc_n d), G0 (d_alloc_n d))) ist
                             (mkZCall inb out_cap z) flush)) in
       ZRepU.zmsgU (zs_msg (zr_strm rM)) = Some (FL_MSGA (zs_msg (zr_strm rM)))
       /\ 0 <= zs_total_in (zr_strm rM) < 2^64 /\ 0 <= zs_total_out (zr_strm rM) < 2^64 /\ 0 <= zs_adler (zr_strm rM) < 2^64
       /\ -2^31 <= zs_data_type (zr_strm rM) < 2^31
       /\ Forall (fun b => 0 <= b < 256) (zr_output rM)) ->
      ZiInflProofU.infl_goal d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd.
    Proof.
      intros ans sz ZAD CARi ZC N4 ASK AEB JW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR.
      destruct (infl_D_model ans sz CARi ZC N4 ASK AEB) as (wh & wp & hd1 & items & Esz & IR32 & ELp & SRL & RUN).
      assert (EIT : sz = items) by (rewrite Esz; unfold mul32; rewrite Z.mul_1_r; apply wrap32_id; exact IR32).
      clear Esz. subst sz.
      pose proof PRE as (HP & LBR & AEF & ERR & AUX & MI & ST & ATL & LOSP & SPAB & AB & SP16 & TP & RAE & FRM
                         & SCH & AN0 & AN1 & CFG & IDS).
      unfold ZI_STACK_U in LOSP. pose proof (@ATOP_lo rc) as AL. try unfold ATOP_MIN in AL.
      pose proof (bv_unsigned_in_range 64 sp) as RSP. change (bv_modulus 64) with (2 ^ 64) in RSP.
      (*           speed (     step 3): no mod fact in the lias' contexts: sp mod 16 is unused (RAE goes after its one
         use, the block's alignment RS2 after its destruct) *)
      clear SP16.
      unfold ZiInflProofU.infl_goal, zliftD. apply implM_getD'. cbv beta.
      rewrite RUN. cbv beta iota. unfold ZiInflHmWU.hk_after. rewrite AEB.
      cbn [zg_log zg_tick zg_sched32 zg_cfg rev app replayD].
      apply implM_prefix'.
      destruct JW as (regs' & m1 & nout & NO & FM & W0 & MS1 & R13 & R10 & R11 & R12 & R2 & R3 & R4 & TW).
      change (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 flush) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3 t4 t5 t6) FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs))
        with (MS wR0 FR (Z_to_bv 64 U_INFLATE) fc None m (seg_rom psegs)).
      eapply (ZiInflWU.infl_W_tohook m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                FR fc pv flush _ regs' m1 MS1 R13).
      intros x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER.
      assert (E11 : x11 = Z_to_bv 64 items) by (rewrite ER in R11; exact R11).
      assert (E12 : x12 = Z_to_bv 64 1) by (rewrite ER in R12; exact R12).
      assert (E2 : x2 = Z_to_bv 64 (bv_unsigned sp - 320)) by (rewrite ER in R2; exact R2).
      assert (E4 : x4 = tp) by (rewrite ER in R4; exact R4).
      assert (E3 : x3 = gp) by (rewrite ER in R3; exact R3).
      subst x11 x12 x2 x4 x3.
      (* the window's size: 2 ^ wbits, wbits 8 .. 23 *)
      assert (IB : 0 <= items <= 2 ^ 23).
      { pose proof TW as TW'. destruct TW' as (spx & sx0 & cx0 & rx0 & pdx & T). cbv zeta in T.
        destruct T as (_ & _ & _ & _ & _ & HX & _ & Esx & W8x & _).
        unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U.InflCtx6.LX in HX. cbn [w_s w_c w_r] in HX.
        destruct HX as (_ & (HwX & _) & _).
        rewrite Esx. split; [apply Z.pow_nonneg; lia| apply Z.pow_le_mono_r; [lia| destruct HwX; lia]]. }
      destruct (ZiInflWU.infl_W_hookpre d st LB LBL HA m ra sp tp fc lo ab pv outp out_cap errv z sT S W PRE SAt m1 nout
                  NO FM PVI PV0 PVR PVAB OPL OUTR OAB) as (MU1 & WM1 & HPRE).
      (* the hook denies: a0 = 0, the client cells kept, the tick *)
      eapply evt_cut.
      { exact (ZAD d st (LB ++ LBL) m1 (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp x5 x6 x7
                 x8 x9 x10 (Z_to_bv 64 AddrU.f_fa_zalloc_hook) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                 x30 x31 FR fc lo ab items 1 errv HPRE ltac:(lia) ltac:(lia) ltac:(unfold HOOK_HDR; lia) AEB). }
      intros ms3 (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & FR' & fc' & m3
                  & E3' & FRM3 & HP3 & AEF3 & MI3 & ST3 & ERR3 & AUX3 & RP3).
      subst ms3.
      assert (SPU : bv_unsigned (Z_to_bv 64 (bv_unsigned sp - 320)) = bv_unsigned sp - 320) by (apply unsigned_lit; lia).
      pose proof RP3 as RP3'. rewrite SPU in RP3'. pose proof ST3 as ST3'. rewrite SPU in ST3'.
      set (RH := mkR (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) (Z_to_bv 64 (bv_unsigned sp - 320)) gp tp t0' t1' t2' x8 x9
                     (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3' t4' t5' t6').
      (* J6U's call state at the hook's return memory *)
      assert (TW3 : ICall6.TWF wR0 regs' (FlGen6u.IP pv S W) inp outp sT (mkZCall inb out_cap z) flush
                      AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items m3).
      { exact (ZiInflWU.infl_W_twf3 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                 s11 t3 t4 t5 t6 fc lo ab pv flush inp outp out_cap errv inb z sT S W PRE SAt regs' items m1 m3
                 TW RP3' ST3' PVI PVR OPL OUTR INI INR). }
      assert (RK : FlGen6u.rkeep regs' RH FlGen6u.FL_KEEP).
      { intros r Hr. rewrite ER. unfold FlGen6u.FL_KEEP in Hr.
        repeat (destruct Hr as [<-|Hr]; [reflexivity|]). destruct Hr. }
      assert (G2 : getr wR0 2 = Z_to_bv 64 (bv_unsigned sp)).
      { change (getr wR0 2) with sp. symmetry. apply Z_to_bv_bv_unsigned. }
      assert (G1 : getr wR0 1 = Z_to_bv 64 (bv_unsigned ra)).
      { change (getr wR0 1) with ra. symmetry. apply Z_to_bv_bv_unsigned. }
      (* J6U's denied run from the hook's return (updatewindow + 0x70) to ra *)
      assert (EPC : ret_pc (Z_to_bv 64 H_updwinU.U_UW_RA_ZA) = Z_to_bv 64 FL_A_ZB)
        by (rewrite ret_pc_even by (unfold H_updwinU.U_UW_RA_ZA; first [reflexivity | lia]); reflexivity).
      rewrite EPC. fold RH.
      destruct (@ICallN6.inflate_fl_denied (OP.mkFP FR' fc') wR0 regs' RH m3 (FlGen6u.IP pv S W) sT (mkZCall inb out_cap z) flush
                  (bv_unsigned sp) (bv_unsigned ra) inp outp AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook items
                  TW3 RK G2 G1 eq_refl eq_refl ltac:(lia) ltac:(lia)) as (regs4 & m4 & sx & cx & rx & DEN).
      cbv zeta in DEN.
      destruct DEN as (EL2 & LN2 & WB2 & MS4 & FM4 & E10 & E2' & E1' & RK4 & NO4 & EN4 & CR4 & IR4 & IZ4 & HO4 & DT4).
      eapply (evt_of_msteps_mkR psegs _ RH FR' _ _ fc' m3 m4 (seg_rom psegs) regs4); [unfold RH; apply rfull_mkR| exact MS4|].
      intros y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY.
      apply implM_ret_then. apply implM_modify_ret'. apply evt_done. cbv beta.
      (* ---- the model: the hooked MEM result against J6U's ---- *)
      assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
      pose proof (InflateInvCall.zcall_NO _ ZC) as HNO. cbn [zc_avail_out] in HNO.
      (* J6U's leave is the twin's plain leave; its regs' ranges come from TWF's RINV *)
      pose proof TW3 as TW3'. destruct TW3' as (sp0 & sx0 & cx0 & rx0 & pdx & T). cbv zeta in T.
      destruct T as (_ & _ & EQL & _ & _ & _ & _ & _ & _ & SRx & RIv & _).
      rewrite EL2 in EQL. injection EQL as Ex Ec Er. subst sx0 cx0 rx0.
      unfold InflateInv.RINV in RIv.
      cbn [InflCallC.rpad irset_in irset_next ir_next ir_have ir_put ir_left ir_hold ir_bits ir_in ir_out ir_ret] in RIv.
      destruct RIv as (_ & _ & _ & _ & RL0 & _ & Rin & Rlo & _).
      set (vD := ICallN6.cvD wR0 (FlGen6u.IP pv S W) (mkZCall inb out_cap z) flush (bv_unsigned sp) inp outp
                   AddrU.f_fa_zalloc_hook AddrU.f_fa_zfree_hook) in *.
      assert (HI : ir_in rx = InflCtx6.cv_NI vD - 4).
      { unfold vD, ICallN6.cvD, ICall6.cvW. cbn [InflCtx6.cv_NI zc_input zc_avail_out]. cbn [zc_input zc_avail_out] in Rin. lia. }
      assert (HO : 0 <= ir_out rx - ir_left rx < 2 ^ 32).
      { cbn [zc_avail_out] in Rlo. lia. }
      destruct (lv_pre_leave vD sx cx rx HI HO) as (LS & LZ).
      assert (ELt : InflateArms.inf_loop ivar_16 flush (InflateHmBridge.went sT (mkZCall inb out_cap z))
                    = (InflateArms.SLeave, mkW sx cx rx)) by (rewrite InflateHmBridge.went_W1M; exact EL2).
      destruct (InflateIeq16D.SEQ_INFL16D ist sT (mkZCall inb out_cap z) flush wp (mkW sx cx rx) CARi ZC N4' SQ ELp ELt)
        as ((ZEQ & SQR) & EDT).
      (* the hooked leave against the plain one: equal up to a dead length *)
      assert (BR : InflateHmBridge.brel
                     (iset_mode (fst (InflateHmBridge.lv_pre wh)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR)
                     (iset_mode (fst (InflateHmBridge.lv_pre wp)) MEM, zret_of_icall (snd (InflateHmBridge.lv_pre wp)) Z_MEM_ERROR)).
      { destruct SRL as [-> | (l & -> & _ & Ll)]; [apply InflateHmBridge.brel_refl|].
        rewrite InflateHmBridge.lv_pre_len. cbn [fst snd]. rewrite InflateCarInflate.mode_length.
        apply InflateHmBridge.brel_len. right. split; [apply live_length_mem0| exact Ll]. }
      assert (ESN : snd (InflateHmBridge.lv_pre wh) = snd (InflateHmBridge.lv_pre wp)).
      { destruct SRL as [-> | (l & -> & _ & _)]; [reflexivity|]. rewrite InflateHmBridge.lv_pre_len. reflexivity. }
      pose proof (ZiInflHmU.brel_SEQ _ _ _ BR (fun X => ltac:(discriminate X)) SQR) as SQJ.   (* F1: MEM is no NAME / COMMENT *) cbn [fst] in SQJ. rewrite LS in SQJ.
      assert (EZ : zret_of_icall (snd (InflateHmBridge.lv_pre wh)) Z_MEM_ERROR
                   = zret_of_icall (Infl6C.cL vD (Infl6B.sR sx rx) (Infl6B.cR cx rx) rx) Z_MEM_ERROR).
      { rewrite ESN, <- LZ. symmetry. exact (ZiInflHmU.zret_eq _ _ ZEQ EDT). }
      exact (infl_D_core__s388 ans ZAD CARi ZC N4 items ASK AEB regs' m1 nout NO FM W0 MS1 R13 R10 R11 R12 R2 R3 R4 TW APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR ODJ OAB MR wh wp hd1 IR32 ELp SRL RUN HP LBR AEF ERR AUX MI ST ATL LOSP SPAB AB TP RAE FRM SCH AN0 AN1 CFG IDS AL RSP x1 x5 x6 x7 x8 x9 x10 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 ER IB MU1 WM1 HPRE t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' FR' fc' m3 FRM3 HP3 AEF3 MI3 ST3 ERR3 AUX3 RP3 SPU RP3' ST3' TW3 RK G2 G1 EPC regs4 m4 sx cx rx EL2 LN2 WB2 MS4 FM4 E10 E2' E1' RK4 NO4 EN4 CR4 IR4 IZ4 HO4 DT4 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 EY N4' HNO sp0 pdx SRx RL0 Rin Rlo HI HO LS LZ ELt ZEQ SQR EDT BR ESN SQJ EZ).
    Qed.
  End Case.

  (** THE D CASE at hp = 0: inflate_stmtU's premises (hp := 0; the output's apartness without the header record and
      the hooks' cells, which the case does not read), and the named rest *)
  Lemma infl_D_hp0 :
    forall (d : DS) (st : PState) (LB LBL : list block) (HA : Z -> option Z) (m : mem)
           (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (FR : bvmap 5 word) (fc : bv 32) (lo ab pv flush inp outp out_cap : Z) (errv : word)
           (inb : list Z) (z : zstrm) (ist : inflate_state) (hd : GzHeader.gz_header) (junk : list byte) (sz : Z),
      (* J6U's model statements, as ICall6 takes them (askwb for the run to the zalloc call), and the hook's denial *)
      InflA_LenF.ffok_stmt -> InflA_LenF.fastok_stmt -> InflA_Cl3.InflA_Codelens7.cl_pinv_stmt ->
      InflA_Cl3.InflA_Codelens10.cb_c_stmt -> InflA_ClS.InflA_LenlensS.ll1_stepc_stmt ->
      InflA_ClS.InflA_LenlensS.ll2c_stmt -> InflInvC.dispatch_okc_stmt -> InflCallC.entryc_stmt -> InflCallC.padc_stmt ->
      InflCallC.rcc_stmt -> InflCallC.postc_stmt -> InflWb0.askwb_stmt ->
      HookRawU.zalloc_hook_denied ->
      (* inflate_stmtU's premises at hp = 0 *)
      zi_hook_pre d st LB LBL m errv ra sp tp fc lo ab ->
      ZiRepU.srep_inf m (bmap (d_blocks d) LBL) HA pv z ist -> head_at HA ist 0 ->
      InflateCarDef.CAR ist -> ArmStmtP.prelro_cells0 m ->
      0 < pv -> (pv + ZSTRM_SIZE' <= AddrU.img_lo \/ AddrU.img_hi <= pv) -> rclient_range LB (bv_unsigned sp) pv ZSTRM_SIZE' ->
      pv + ZSTRM_SIZE' <= ab ->
      zi_cursors m pv inp (zlength inb) outp out_cap ->
      bytes_at psegs m inp (to_bytes inb) -> Forall (fun b => 0 <= b < 256) inb -> zlength inb + 4 < 2^31 ->
      bytes_at psegs m (inp - 4) (to_bytes [0; 0; 0; 0]) ->
      (inp + zlength inb <= AddrU.img_lo \/ AddrU.img_hi <= inp - 4) ->
      rclient_range LB (bv_unsigned sp) (inp - 4) (zlength inb + 4) ->
      inp + zlength inb <= ab ->   (* INFL_IN_AB *)
      (forall a, inp - 4 <= a < inp + zlength inb -> ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a) ->
      rw_cells psegs m outp [CB (Z.to_nat out_cap) junk] -> 0 <= out_cap < 2^31 ->
      0 < outp /\ (outp + out_cap <= AddrU.img_lo \/ AddrU.img_hi <= outp) ->
      rclient_range (LB ++ LBL) (bv_unsigned sp) outp out_cap ->
      outp + out_cap <= ab ->
      Z_NO_FLUSH <= flush <= Z_TREES ->
      (forall a, outp <= a < outp + out_cap ->
         ~ fp_strm pv a /\ ~ fp_blks (bmap (d_blocks d) LBL) (inf_blks ist) a /\ ~ (inp - 4 <= a < inp + zlength inb)) ->
      (out_cap = 0 -> ~ (pv < outp < pv + ZSTRM_SIZE') /\ ~ (inp - 4 < outp < inp + zlength inb)
         /\ ~ (exists b blk, In b (inf_blks ist) /\ bmap (d_blocks d) LBL b = Some blk
                             /\ blk_addr blk < outp < blk_addr blk + blk_size blk)) ->
      (* named: LXS4 of ist off SYNC (ztinv r5); the case: the call asks, the schedule denies *)
      is_mode ist = SYNC \/ LXS4 ist ->
      snd (HarnessFacts.inflate_p ivar_16 None ist (mkZCall inb out_cap z) flush) = Some sz ->
      aef_bit (d_sched32 d) (sched_ext (d_cfg d)) (d_alloc_n d) = true ->
      ZiInflProofU.infl_goal d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
        t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap inb z ist hd.
  Proof.
    intros d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc
           lo ab pv flush inp outp out_cap errv inb z ist hd junk sz
           FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC ASKWB ZAD
           PRE SR HAT CARi URO PV0 PVI PVR PVAB CUR INB INBB N4 PAD INI INR IAB INDJ OUT OCAP OPL OUTR OAB FLR ODJ E0
           LXi ASKi AEB.
    (* fit 7: the input ends below ab <= 2^47 *)
    assert (BI : inp + zlength inb < 2^63).
    { pose proof PRE as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & AB & _). lia. }
    (* the twin and its witnesses *)
    unfold ZiRepU.srep_inf, srep_inf_hz in SR. destruct SR as (sT & (SQ & RQ) & X).
    unfold srep_inf_x_hz in X. destruct X as (S & W & h & SAt).
    (* the head: the twin's is ist's (SEQ), so head_at at 0 makes the witness 0 *)
    pose proof SQ as SQ0. unfold InflateIeq.SEQ, InflateIeq.SEQX, InflateIeq.icoreq in SQ0. destruct SQ0 as (EC0 & _).
    injection EC0 as _ _ _ _ _ _ _ EHD _ _ _ _ _ _ _ _ _ _ _ _ _.
    assert (Eh : h = 0).
    { pose proof SAt as (_ & GA & _). unfold ZRepU.gzh_addr in GA. unfold head_at in HAT. rewrite EHD in GA.
      revert GA HAT. destruct (is_head ist =? 0); intros GA HAT; [exact GA|].
      destruct GA as (_ & GA1 & GA2). rewrite HAT in GA1. injection GA1 as E1. lia. }
    subst h.
    (* the msg cell in J6U's form (FP1) *)
    pose proof SAt as (ZS & _).
    pose proof ZS as (_ & _ & _ & _ & _ & _ & _ & _ & Z9 & _).
    destruct Z9 as (ma & ZM & MC).
    pose proof (ZiInflMsgU.zmsgU_msg6 (zs_msg z) ltac:(rewrite ZM; discriminate)) as ZM6.
    rewrite ZM in ZM6. injection ZM6 as Ema.
    assert (MSGC : rw_cells psegs m (pv + AddrU.o_z_stream__msg) [C8 (Z_to_bv 64 (FL_MSGA (zs_msg z)))]).
    { unfold FL_MSGA. rewrite <- Ema. exact MC. }
    (* the call's ranges; the twin asks the same (SEQ_INFL16) *)
    assert (ZC : InflateInvCall.zcall_ok (mkZCall inb out_cap z)).
    { destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZR1 & ZR2 & ZR3 & ZR4).
      unfold InflateInvCall.zcall_ok. cbn [zc_input zc_avail_out zc_strm]. unfold ZIface.zlength, Prelim.zlength in *.
      repeat split; try exact INBB; lia. }
    assert (N4' : zlength (zc_input (mkZCall inb out_cap z)) + 4 < 2 ^ 32) by (cbn [zc_input]; lia).
    assert (N4G : zlength inb + 4 < 2 ^ 32) by lia.
    destruct (InflateIeq16.SEQ_INFL16 None ist sT (mkZCall inb out_cap z) flush CARi ZC N4' SQ) as (EASK & _).
    assert (HASK : snd (HarnessFacts.inflate_p ivar_16 None sT (mkZCall inb out_cap z) flush) = Some sz)
      by (rewrite EASK; exact ASKi).
    (* J6U's run of the twin to the zalloc call, and the apartness (L1) *)
    destruct (ZiInflProofU.infl_L1 d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                s11 t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist sT S W junk PRE SQ SAt CUR OUT
                FFOKc FASTOKc CLPINVc CBC LL1C LL2C DISPATCH ENTRYC PADC RCC POSTC
                CARi URO PV0 PVI PVR PVAB INB INBB N4 PAD INI INR INDJ OCAP OPL OUTR FLR ODJ OAB LXi MSGC E0 BI)
      as (_ & LW & APX).
    (* the model result's facts at the hooks' would-be grant (infl_result_ok): the denied result has the same z_stream *)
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
        - exact (ZiInflRU.zmsgU_lit _ LM). }
      split; [exact Q1|]. split; [exact Q2|]. split; [exact Q3|]. split; [exact Q4 | exact FB]. }
    exact (infl_D_core d st LB LBL HA m ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 FR fc lo ab pv flush inp outp out_cap errv inb z ist hd sT S W junk PRE SQ RQ SAt OUT
             None sz ZAD CARi ZC N4G ASKi AEB (LW ASKWB None sz HASK) APX URO PVI PV0 PVR PVAB OPL OUTR OCAP INI INR
             (fun a Ha => conj (proj1 (ODJ a Ha)) (proj1 (proj2 (ODJ a Ha)))) OAB MR).
  Qed.
End ZiInflD.
