(*                       r2 PLAIN ARM 8, STAGE E, THE EXTRA FIELD,                 11-15 text                        (      ;
   w2 plain source) to the r2 frame and the FREE librep (R7). From target_run+0x3684 (the extra flag was set) to the arm's
   post: s11 := s10 ; s10 := s3 ; dsl_take(V, 256, sp + 1168) (A8M_xn.dh_x0; the generic site take_siteG_r2 run at
   R := A8P_pin.rpinE librep LA0 b pre, laws rpinE_frame / rpinE_vm); the INLINED dsl_dup: its cap tests (dh_x1), the
   heap's call (site zinl_mallocO_r2 at tramp_alloc_raw_malloc), memset and the link (dh_x2), the grant's packaging (the
   generic site zinl_grantO_r2 at R := LibRepPin_r2.librepPin librep LA0 b, laws pin_frame / pin_arena, then
   A8P_site.zinl_pin_closeO), memcpy of the slice (D17b/DP/F_memcpy.memcpy_spec) unless it is empty; the pointer and the
   length into the struct (dh_x3); the join (dh_xj: a0 := nbits, s6 := cfg, s5 := 1, s3 := s10, s10 := s11); then the name
   stage (A8S_n.dhdr_name). The model text is [a8_xMO] (11-15 l.66, word for word).
   r2 registers at +0x3684: s0 = the struct's block, s1 = the struct, s3 = 8, s4 = the stream, s5 = 1, s6 = cfg,
   s7 = &V.h[16], s8 = rewound, s9 = basis, s10 = cfg_len; inside the stage s2 = len, s3 = the slice, s5 = len + 16,
   s6 = the buffer, s10 = 8, s11 = cfg_len (11-15: s1 = len, s2 = slice, s3 = len + 16, s6 = the buffer, s10 = 8).
   Local copies (   ): a8_xMO, keepb_storeO, zinl_keep_payO (11-15 l.66-144); zinl_refusedO (11-15 P_zinlO.v l.157, model only).
   SECTION HYPOTHESES: those of A8S_n.dhdr_name (LR_FRAME, LR_VM, acct_post_generic_r2, dsethdr_siteO_r2, note_siteG_r2, TW,
   cstr_siteG_r2); take_siteG_r2 : forall R, take_siteG_r2_stmt R hp (11-15 A_takeGO.take_siteG); zinl_mallocO_r2 and
   MALLOC : rmalloc_stmt (11-15 P_zinlO.zinl_mallocO with MALLOC); zinl_grantO_r2 : forall R, zinl_grantO_r2_stmt R hp
   (11-15 P_zinlO.zinl_grantO). *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun DslLemmas.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2 GzHeader Api14.
Import -(notations) ZIface DeflateState InflateState DeflateApi2 GzHeader.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem MonadX.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface Malloc_ifaceP ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP F_memcpy.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP.Sp Require Import PSpMD.   (* implM_getD; shared, image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO PA_mut PA_zsite P_take P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 note_siteG_r2 LibRepPin_r2 LibRepDef_r2 HdNew_r2
     dsethdr_siteO_r2 dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 cstr_siteG_r2 take_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_head A8M_rd A8M_mem A8M_xn A8_model A8_defs A8S_x A8P_pin A8P_site A8S_t A8S_c A8S_n.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation ZMD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslMonad.MD PState bptr zt zobj).

(** the model from the extra field on, the flag having said yes (a8_eMO's "true" side, word for word) *)
Definition a8_xMO (slot : N) (hn : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rewound : Z)
    (text : bool) (time : Z) (os xf : N) (hcrc : bool) : ZMD Z :=
  ex <- (lit <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take Lz 256 ;; DslPrimD.dsl_dup raw_malloc Lz lit 0) ;;
  a8_nMO slot hn ds1 z1 hn1 rewound text time os xf hcrc ex.

Section Pure.
  Context {rc : runConstT}.
  (** THE REFUSAL of an inlined dsl_zalloc: the live cap is exceeded; the model returns false at the same state (11-15 P_zinlO.v l.157) *)
  Lemma zinl_refusedO :
    forall (d : DS) (st : PState) (n : Z) (Q : bool * DS -> PState -> machine_state -> Prop) (ms : machine_state),
      0 <= n <= 65536 -> 0 <= d_live d -> 4194304 < d_live d + (16 + n) ->
      evt psegs (Q (false, d) st) ms ->
      implM psegs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc DslZlib.Lz (Z.to_N n) d) st Q ms.
  Proof.
    intros d st n Q ms NR LV0 BIG K.
    unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc.
    change (DSL_BUF_MAX DslZlib.Lz) with 65536%N. change (DSL_LIVE_MAX DslZlib.Lz) with 4194304%N.
    change (DSL_ARENA_HDR DslZlib.Lz) with 16%N.
    apply implM_getD. cbv beta zeta.
    destruct (N.ltb_spec 65536 (Z.to_N n)) as [NBIG|NOK].
    { exfalso. apply N2Z.inj_lt in NBIG. rewrite Z2N.id in NBIG by lia. cbn in NBIG. lia. }
    destruct (N.ltb_spec 4194304 (Z.to_N (d_live d) + (16 + Z.to_N n))) as [LBIG|LOK].
    - apply implMD_ret. exact K.
    - exfalso. apply N2Z.inj_le in LOK. rewrite N2Z.inj_add, N2Z.inj_add, !Z2N.id in LOK by lia. cbn in LOK. lia.
  Qed.

  (** a store into the payload of one block of [pre] keeps every cell inside the OTHER blocks of [pre] (11-15 l.116) *)
  Lemma keepb_storeO : forall st (LB pre LA0 LBL : list block) (m m' : mem) (wb : block) l h,
    RHEAP st (LB ++ (pre ++ LA0) ++ LBL) m -> In wb pre -> blk_addr wb <= l -> h <= blk_addr wb + blk_size wb ->
    munch [(l, h)] m m' -> wmono psegs m m' ->
    forall b A0 cs, In b pre -> b <> wb -> rw_cells psegs m A0 cs -> blk_addr b <= A0 ->
      A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m' A0 cs.
  Proof.
    intros st LB pre LA0 LBL m m' wb l h HP Hwb L1 L2 MU WM b A0 cs Hb NE RC H1 H2.
    eapply rw_cells_transport; [exact RC| exact MU| exact WM|].
    pose proof (heap_apartO st _ m b wb HP (in_pre_heapO LB pre LA0 LBL b Hb) (in_pre_heapO LB pre LA0 LBL wb Hwb) NE) as D.
    cbn [disjoint_from fst snd]. split; [| exact I]. lia.
  Qed.
End Pure.

Section Arm8E.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis acct_post_generic_r2 : acct_post_generic_r2_stmt librep hp.
  Hypothesis dsethdr_siteO_r2 : dsethdr_siteO_r2_stmt librep hp.
  Hypothesis note_siteG_r2 : note_siteG_r2_stmt.
  Hypothesis TW : towrite_stmt.
  Hypothesis cstr_siteG_r2 : forall R, cstr_siteG_r2_stmt R hp.
  Hypothesis take_siteG_r2 : forall R, take_siteG_r2_stmt R hp.
  Hypothesis zinl_mallocO_r2 : zinl_mallocO_r2_stmt.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis zinl_grantO_r2 : forall R, zinl_grantO_r2_stmt R hp.
  #[local] Abbreviation A8K := (a8K librep hp).
  #[local] Abbreviation A8K_STORE := (a8K_storeO librep hp LR_FRAME).
  #[local] Abbreviation A8K_NEXT := (a8K_next librep hp).
  #[local] Abbreviation NAME := (dhdr_name librep hp LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2).

  (** the inlined grant keeps the bytes of the input buffer (the copy's source) (11-15 l.129) *)
  Lemma zinl_keep_payO : forall F (d : DS) st st' c LA0 bD pre LBL (m m' : mem) errv' n p A,
    pactx_ok F -> RHEAP st (ac_lb F ++ (pre ++ LA0) ++ LBL) m ->
    zinl_grantP (librepPin librep LA0 bD) hp F d st c (pre ++ LA0) LBL m (ac_sp F) n st' m' errv' p A ->
    forall A0 bs, bytes_at psegs m A0 bs -> blk_addr (ac_buf F) <= A0 ->
      A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> bytes_at psegs m' A0 bs.
  Proof using Type.
    intros F d st st' c LA0 bD pre LBL m m' errv' n p A AOK HP GP A0 bs BA H1 H2.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). unfold P_TR_FRAME, ARM_STACK_P in *.
    destruct GP as (ZC & _).
    destruct ZC as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & RP').
    assert (INL : In (ac_buf F) (ac_lb F ++ (pre ++ LA0) ++ LBL)) by (apply in_or_app; left; exact INB).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INL) as (R1 & R2 & R3 & R4 & R5).
    pose proof ATOP_lo as AL.
    eapply rpres_bytes_at; [exact RP'| exact BA| |].
    - right. right. exists (ac_buf F). split; [exact INL| split; [exact H1| exact H2]].
    - intros a Ha Xa. unfold vwin_al, P_V_OFF in Xa. lia.
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the join (11-15 l.150)                                          *)
  (* ------------------------------------------------------------------- *)
  (** +0x3718: a0 := the reservoir's count ; s6 := cfg (from the band) ; s5 := 1 ; s3 := s10 ; s10 := s11 ; the name stage *)
  Lemma dhdr_xjoin : forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (ex : option (list Z))
      (hb eb : block) (pe : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    2 <= mv_nbits cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO ex) (if hcrc then 1 else 0) pe 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre ex eb pe -> (ex <> None -> eb <> hb) -> frm0 fc ->
    implM psegs (a8_nMO slot hn ds1 z1 hn1 rw text time os xf hcrc ex dC) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) (Z_to_bv 64 (blk_addr hb + 16)) x10 x11 x12 x13 x14 x15 x16 x17 x18 x19
               (Z_to_bv 64 pv) x21 x22 (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_XJ) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2.
    intros F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex hb eb pe FR fc
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x22 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K NB2 STR TR OSR XFR HBE DE FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    destruct BAND as (af & rp & PC).
    apply implM_prefix'.
    eapply (dh_xj _ (ac_sp F) af rp (ac_k F) cC mC FR fc); [lia| lia| exact V| exact (flag_okO hp _ _ dC cC REL WF)| exact PC|].
    rewrite PKC.
    apply evt_done.
    eapply (NAME F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc ex hb eb pe FR fc);
      [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K | exact NB2 | exact STR | exact TR | exact OSR | exact XFR
      | exact HBE | exact DE | exact FRM ].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the two stores (11-15 l.193)                                    *)
  (* ------------------------------------------------------------------- *)
  (** +0x3710: s6 = the buffer [q], s2 = its length: sd s6,40(s0) ; sw s2,48(s0) ; the join *)
  Lemma dhdr_xstore : forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool) (L : list Z)
      (hb eb : block) (q : Z) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    2 <= mv_nbits cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N ->
    hbufO mC pre (Some L) eb q -> eb <> hb -> frm0 fc ->
    implM psegs (a8_nMO slot hn ds1 z1 hn1 rw text time os xf hcrc (Some L) dC) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) (Z_to_bv 64 (blk_addr hb + 16)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 (zlength L)) x19 (Z_to_bv 64 pv) x21 (Z_to_bv 64 q) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 8) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_XST) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2.
    intros F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc L hb eb q FR fc
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x19 x21 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K NB2 STR TR OSR XFR HBE EBH FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA.
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC hb HP INhb) as (RH1 & RH3 & RH4 & RH5).
    pose proof STR as (S1 & S2 & S3 & S4).
    assert (PC : d_pc dC <= d_fe dC) by (pose proof (vw_cur _ WF) as X; lia).
    apply implM_prefix'.
    eapply (dh_x3 _ (ac_sp F) (blk_addr hb) q (zlength L) 0 0 0 0 cC mC FR fc);
      [ lia | lia | exact RH1 | clear - RH4 HBS CE ALO AL; lia | exact MEMI | exact V | exact S2 |].
    intros m3 V3 MID3 MU3 WM3 MI3.
    apply evt_done.
    assert (K3 : A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st m3 cC).
    { eapply (A8K_STORE F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC dC st mC m3 cC cC [(blk_addr hb + 40, blk_addr hb + 52)]);
        first [ exact AOK | exact K | exact MU3 | exact WM3 | exact MI3 | exact V3 | exact REL | exact WF | exact DI
              | exact (mf_refl 0 dC ltac:(lia) PC) | exact (dkeep_refl dC) | reflexivity
              | (unfold wsA; constructor; [right; exists hb; cbn [fst snd]; split; [exact INhb| lia]| constructor]) ]. }
    assert (STR3 : a8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) (xlenO (Some L)) (if hcrc then 1 else 0) q 0 0).
    { split; [eapply rw_cells_transport; [exact S1| exact MU3| exact WM3| cbn; lia]|].
      split; [exact MID3|].
      split; [eapply rw_cells_transport; [exact S3| exact MU3| exact WM3| cbn; lia]|].
      eapply rw_cells_transport; [exact S4| exact MU3| exact WM3| cbn; lia]. }
    assert (HBE3 : hbufO m3 pre (Some L) eb q)
      by (eapply (hbufO_storeO st (ac_lb F) pre LA0 LBL mC m3 (Some L) eb q hb); [exact HP| exact INhb| intros _; exact EBH| | | exact MU3| exact WM3| exact HBE]; lia).
    eapply (dhdr_xjoin F d dC m m3 st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc (Some L) hb eb q FR fc);
      [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact NB2 | exact STR3 | exact TR | exact OSR | exact XFR
      | exact HBE3 | intros _; exact EBH | exact FRM ].
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the extra field (11-15 l.254)                                   *)
  (* ------------------------------------------------------------------- *)
  (** +0x3684: s11 := s10 ; s10 := s3 ; dsl_take(V, 256, sp + 1168) ; the inlined dup ; memcpy ; the stores ; the join *)
  Lemma dhdr_extra : forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (text : bool) (time : Z) (os xf : N) (hcrc : bool)
      (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    2 <= mv_nbits cC ->
    a8_struct mC (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0 ->
    0 <= time < 2^32 -> (os < 256)%N -> (xf < 256)%N -> frm0 fc ->
    (* the model text [a8_xMO] spelt out, as stage F's goal has it (     speed: no delta at the call) *)
    implM psegs ((ex <- (lit <- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take Lz 256 ;; DslPrimD.dsl_dup raw_malloc Lz lit 0) ;;
                  a8_nMO slot hn ds1 z1 hn1 rw text time os xf hcrc ex) dC) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) (Z_to_bv 64 (blk_addr hb + 16)) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_XTR) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2 take_siteG_r2
              zinl_mallocO_r2 MALLOC zinl_grantO_r2.
    intros F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc hb FR fc
           y1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K NB2 STR TR OSR XFR FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA.
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC hb HP INhb) as (RH1 & RH3 & RH4 & RH5).
    destruct BD as ((scr & B0) & (h0 & B1) & B2 & (h2 & B3) & (loc & B4)).
    (* the out word of the take: the first 8 of the arm's 56 local bytes *)
    pose proof (rw_cells_split_CB psegs mC (ac_sp F + 1168) [] 56 loc [] [8; 48]%nat B4 ltac:(reflexivity)) as SS. cbn [mk_CB_cells app] in SS.
    lazymatch type of SS with rw_cells _ _ _ (CB 8 ?a :: CB 48 ?b :: _) => set (lc0 := a) in SS; set (lc1 := b) in SS end.
    pose proof (rw_cells_cb_words mC (ac_sp F + 1168) [] 1 lc0 [CB 48 lc1] SS) as SS1. cbn [zcells zjunks app map firstn skipn] in SS1. clear SS.
    pose proof (proj1 (rw_cells_app psegs mC (ac_sp F + 1168) [_] [CB 48 lc1]) SS1) as [LC0 LC1].
    cbn [cells_size csize Nat.add] in LC1. change (Z.of_nat 8) with 8 in LC1. clear SS1.
    (* ==== the model: the extra field's buffer, then the rest ==== *)
    apply implMD_bind_cps.
    (* ==== +0x3684: s11 := s10 ; s10 := s3 ; dsl_take(V, 256, sp + 1168), the generic site at the pinned relation ==== *)
    apply implM_prefix'. eapply (dh_x0 _ (ac_sp F) mC FR fc). apply evt_done.
    eapply implMD_bind.
    { eapply (take_siteG_r2 (rpinE librep LA0 bD pre) (rpinE_frame librep LR_FRAME LA0 bD pre) (rpinE_vm librep LA0 bD pre)
                F (ac_sp F) (ac_sp F + 1168) 256%N dC st mC cC [] _ FR fc);
        [ exact AOK | exact MC | exact DI | apply rw_cells_nil17; lia | cbn; lia | clear - A16; Z.div_mod_to_equations; lia
        | unfold P_TAKE_STACK; lia | cbn; lia | exact LC0
        | split; [clear - A16; Z.div_mod_to_equations; lia| right; right; right; unfold P_LOCALS_OFF, P_SAVES_OFF; lia] ]. }
    intros lit dT stX msT PO. cbv beta.
    destruct PO as (w1 & w11 & w12 & w13 & w14 & mT & pa & -> & EST & MCT & DKT & MFT & DIT & LNT & FBT & OCT & SLICE & _ & MUT & WMT & PRT).
    subst stX.
    rewrite (ret_pc_even P8_RET_TK) by (unfold P8_RET_TK; cbn; lia).
    unfold wz in *.
    remember (zlength lit) as len eqn:ELEN.
    assert (ELN : len = Z.of_nat (length lit)) by (rewrite ELEN; zl8g; reflexivity).
    assert (LENR : 0 <= len <= 256) by (change (Z.of_N 256) with 256 in LNT; clear - LNT ELN; lia).
    set (cT := take_vmc cC (to_bytes (d_prog dC)) (Z.of_N 256)) in *.
    pose proof DKT as (K_pg & K_cf & K_fe & K_h & K_t & K_ar & K_bl & K_sc & K_an & K_ob & K_ow & K_dg & K_ts).
    (* ---- the bundle after the take ---- *)
    assert (KEEPT : forall b A0 cs, In b pre -> rw_cells psegs mC A0 cs -> blk_addr b <= A0 ->
                      A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs mT A0 cs).
    { intros b A0 cs Hb RC H1 H2. destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC b HP Hb) as (Q1 & Q3 & Q4 & Q5).
      eapply rw_cells_transport; [exact RC| exact MUT| exact WMT|].
      unfold takeW_G, P_V_OFF. cbn [disjoint_from fst snd]. split; [left; lia|]. split; [left; lia|]. split; [left; lia| exact I]. }
    assert (TRT : forall A0 cs, rw_cells psegs mC A0 cs -> ac_sp F <= A0 -> A0 + Z.of_nat (cells_size cs) <= ac_sp F + 520 ->
                    rw_cells psegs mT A0 cs).
    { intros A0 cs RC H1 H2. eapply rw_cells_transport; [exact RC| exact MUT| exact WMT|].
      unfold takeW_G, P_V_OFF. cbn [disjoint_from fst snd]. split; [left; lia|]. split; [left; lia|]. split; [right; lia| exact I]. }
    assert (LC1T : rw_cells psegs mT (ac_sp F + 1168 + 8) [CB 48 lc1]).
    { eapply rw_cells_transport; [exact LC1| exact MUT| exact WMT|].
      unfold takeW_G, P_V_OFF. cbn [disjoint_from fst snd cells_size csize Nat.add]. split; [right; lia|]. split; [right; lia|]. split; [right; lia| exact I]. }
    assert (BDT : a8_bands F mT hnv).
    { split; [exists scr; apply (TRT _ _ B0); [lia| cbn [cells_size csize Nat.add]; lia]|].
      split; [exists h0; apply (TRT _ _ B1); [lia| cbn [cells_size csize Nat.add]; lia]|].
      split; [apply (TRT _ _ B2); [lia| cbn [cells_size csize Nat.add]; lia]|].
      split; [exists h2; apply (TRT _ _ B3); [lia| cbn [cells_size csize Nat.add]; lia]|].
      eapply rw_bandO; [eapply rw_catO; [exact OCT| exact LC1T| cbn [cells_size csize Nat.add]; lia]| reflexivity]. }
    assert (PRAT : presP F (winArmP F) mC mT).
    { eapply presP_weakenO; [| exact PRT]. intros a [Xa|Xa]; [exact (winVP_armO F a Xa)|].
      unfold winArmP, P_BAND_OFF, P_HN_OFF, P_PRIME_OFF, P_S_OFF, P_SAVES_OFF. lia. }
    assert (KT : A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dT st mT cT)
      by exact (A8K_NEXT F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre pre dC dT st st mC mT cC cT
                  K MCT DIT MFT K_h eq_refl (fun b H => H) BDT PRAT).
    assert (STRT : a8_struct mT (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0)
      by exact (a8_struct_keepO mC mT hb _ _ _ _ _ _ _ _ _ HBS STR (fun A0 cs => KEEPT hb A0 cs INhb)).
    assert (NBT : 2 <= mv_nbits cT) by exact NB2.
    pose proof MCT as (LAT & LBLT & errvT & VT & RELT & WFT & BANDT & CHT & SCRT & HPT & LRT & AEFT & SOT & PAYT & CFGT & IB1T & IB2T & IB3T & ERRT & UPT & URT & MEMIT & STT & AUXT).
    pose proof LRT as [ELAT [L4T LPT]]. subst LAT.
    pose proof (u8_pre_ofA hp F dT st mT cT (pre ++ LA0) LBLT AOK VT RELT WFT CHT HPT IB1T IB2T IB3T) as (WFCT & _ & _ & _).
    assert (ELV : mv_live cT = d_live dT).
    { pose proof RELT as RR. unfold vm_rel in RR. do 25 (destruct RR as [_ RR]). exact (proj1 RR). }
    pose proof (vw_live _ WFT) as RLV.
    assert (PCT : d_pc dT <= d_fe dT) by (pose proof (vw_cur _ WFT) as X; lia).
    (* ==== the model's dup: its guards are false (len <= 256), then dsl_zalloc len ==== *)
    unfold DslPrimD.dsl_dup. cbv beta zeta.
    lazymatch goal with |- implM _ ((if ?g then _ else _) _) _ _ _ => replace g with false end.
    2:{ symmetry. change (DslState.DSL_BUF_MAX DslZlib.Lz) with 65536%N. rewrite lengthN_length.
        apply orb_false_iff; split; [apply orb_false_iff; split|]; apply N.ltb_ge; clear - LENR ELN; lia. }
    cbv iota.
    replace (lengthN lit + 0)%N with (Z.to_N len).
    2:{ rewrite lengthN_length. clear - ELN. lia. }
    assert (EL : map byte_of lit ++ repeatN 0 0 = lit) by (rewrite (DslPrimD.map_byte_of_id lit FBT); apply app_nil_r).
    rewrite EL.
    apply implMD_bind_cps.
    (* ==== +0x369c: the cap tests of the inlined dup ==== *)
    apply implM_prefix'.
    eapply (dh_x1 _ (ac_sp F) pa len cT mT FR fc); [lia| lia| exact LENR| exact VT| exact WFCT| rewrite ELV; lia| exact OCT| |].
    - (* ===== the live cap refuses: no extra field ; the join ===== *)
      intros y10 y11 BIG. apply evt_done.
      eapply (zinl_refusedO dT st len); [lia| lia| rewrite <- ELV; exact BIG|].
      apply evt_done. cbv beta. cbn [fst snd]. cbv beta iota.
      apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd].
      eapply (dhdr_xjoin F d dT m mT st cT LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact KT | exact NBT | exact STRT | exact TR | exact OSR | exact XFR
        | exact eq_refl | intros X; exfalso; apply X; reflexivity | exact FRM ].
    - (* ===== the cap passes: the heap's call, memset and the link, the grant's packaging ===== *)
      intros y11 OKL. apply evt_done.
      assert (OKD : d_live dT + (16 + len) <= 4194304) by (rewrite <- ELV; exact OKL).
      replace (Z_to_bv 64 (len + 16)) with (Z_to_bv 64 (16 + len)) by (f_equal; lia).
      eapply P_vnote.implM_post_evt_sp.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) len dT st (ac_lb F ++ (pre ++ LA0) ++ LBLT) mT FR fc errvT);
          [ exact HPT | exact AUXT | lia | exact AB47 | exact STT | exact CE | unfold ZINL_STACK_P, RMALLOC_STACK; lia | exact ERRT | exact MEMIT
          | lia | lia | exact OKD ]. }
      cbv beta. intros [ok dz] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A2 & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      rewrite (ret_pc_even P8_RET_XM) by (unfold P8_RET_XM; cbn; lia).
      unfold wz in *.
      assert (V2 : VAT psegs m2 (ac_sp F + 520) cT).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact VT| left; unfold P_V_OFF; lia]. }
      replace (Z_to_bv 64 (16 + len)) with (Z_to_bv 64 (len + 16)) by (f_equal; lia).
      (* what both ways of the copy share: the packaged grant *)
      assert (GRANT : forall m3, VAT psegs m3 (ac_sp F + 520) (zgrow_c cT A2 (16 + len)) ->
                        rw_cells psegs m3 A2 [C8 (Z_to_bv 64 (mv_arena cT)); C8 (Z_to_bv 64 (16 + len))] ->
                        rw_cells psegs m3 (A2 + 16) [CB (Z.to_nat len) (repeat (Z_to_bv 8 0) (Z.to_nat len))] ->
                        munch [(A2, A2 + (16 + len)); (ac_sp F + 520 + 176, ac_sp F + 520 + 192)] m2 m3 -> wmono psegs m2 m3 ->
                        mem_inv psegs m3 ->
                        A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb ((p, A2, 16 + len) :: pre) (zgrant dT p (16 + len)) st3 m3
                            (zgrow_c cT A2 (16 + len))
                        /\ a8_struct m3 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0
                        /\ ~ In (p, A2, 16 + len) pre
                        /\ (forall A0 bs, bytes_at psegs mT A0 bs -> blk_addr (ac_buf F) <= A0 ->
                              A0 + Z.of_nat (length bs) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> bytes_at psegs m3 A0 bs)).
      { intros m3 V3 BH BP MU23 WM23 MI3.
        assert (BLK3 : rw_cells psegs m3 A2 [C8 (wz (mv_arena cT)); C8 (wz (16 + len)); CB (Z.to_nat len) (repeat (Z_to_bv 8 0) (Z.to_nat len))])
          by exact (rw_catO m3 A2 (A2 + 16) _ _ BH BP ltac:(cbn [cells_size csize Nat.add]; lia)).
        assert (GP : zinl_grantP (librepPin librep LA0 bD) hp F dT st cT (pre ++ LA0) LBLT mT (ac_sp F) len st3 m3 errv2 p A2).
        { eapply (zinl_grantO_r2 (librepPin librep LA0 bD) (pin_frame librep LA0 bD LR_FRAME) (pin_arena librep LA0 bD)
                    F dT st st3 mT m2 m3 cT (pre ++ LA0) LBLT errvT errv2 (ac_sp F) len p A2);
            first [ exact AOK | exact VT | exact RELT | exact WFT | exact CHT | exact SCRT | exact HPT | exact LPT | exact AEFT | exact SOT
                  | exact PAYT | exact CFGT | exact IB1T | exact IB2T | exact IB3T | exact ERRT | exact UPT | exact URT | exact MEMIT | exact AUXT
                  | exact STT | exact A16 | exact MALP | exact MU23 | exact WM23 | exact MI3 | exact BLK3 | exact V3 | exact OKD | idtac ].
          all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia). }
        destruct (zinl_pin_closeO librep hp F dT st st3 cT LA0 bD pre LBLT mT m3 errv2 len p A2 AOK BANDT HPT L4T IB1T IB2T IB3T GP)
          as (MC3 & NIN & TRC & PR3 & KEEPB & BR' & QC3).
        destruct (zgrant_fields dT p (16 + len)) as (_ & G_h & _).
        split.
        { exact (A8K_NEXT F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre ((p, A2, 16 + len) :: pre) dT (zgrant dT p (16 + len)) st st3 mT m3 cT
                   (zgrow_c cT A2 (16 + len)) KT MC3 (zgrant_dinv dT p (16 + len) DIT ltac:(lia) OKD) (zgrant_mf dT p (16 + len) PCT)
                   G_h eq_refl (fun b H => or_intror H) (a8_bands_siteO F mT m3 hnv AOK BDT TRC PR3)
                   (presP_weakenO F (winVP F) (winArmP F) mT m3 (winVP_armO F) PR3)). }
        split; [exact (a8_struct_keepO mT m3 hb _ _ _ _ _ _ _ _ _ HBS STRT (fun A0 cs => KEEPB hb A0 cs INhb))|].
        split; [exact NIN|].
        exact (zinl_keep_payO F dT st st3 cT LA0 bD pre LBLT mT m3 errv2 len p A2 AOK HPT GP). }
      eapply (dh_x2 _ (ac_sp F) pa len A2 cT junk m2 FR fc);
        [ lia | lia | clear - BA1 BA4 AH LENR; lia | exact LENR | exact V2 | exact WFCT | exact MI2
        | intros _; split; [exact BLK2| clear - BA4 CE ALO AL; lia] | intros X; exfalso; clear - X BA1; lia | |].
      + (* ---- the slice is empty: the two stores at once ---- *)
        intros m3 y5 y6 y7 y10 z11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 _ L0 V3 BH BP MU23 WM23 MI3.
        destruct (GRANT m3 V3 BH BP MU23 WM23 MI3) as (K3 & STR3 & NIN & _).
        assert (LNIL : lit = []).
        { destruct lit as [|x l']; [reflexivity|]. exfalso. rewrite L0 in ELN. cbn [length] in ELN. lia. }
        assert (NHB : (p, A2, 16 + len) <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        assert (HBX : hbufO m3 ((p, A2, 16 + len) :: pre) (Some lit) (p, A2, 16 + len) (A2 + 16)).
        { unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
          rewrite LNIL. cbn [length map]. rewrite L0 in BP. cbn [Z.to_nat repeat] in BP.
          split; [cbn [blk_size snd]; lia|]. split; [exact BP|]. split; [constructor| lia]. }
        apply evt_done. cbv beta. cbn [fst snd]. cbv beta iota.
        apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd].
        replace (Z_to_bv 64 len) with (Z_to_bv 64 (zlength lit)) by (rewrite ELEN; reflexivity).
        eapply (dhdr_xstore F d (zgrant dT p (16 + len)) m m3 st3 (zgrow_c cT A2 (16 + len)) LA0 bD ((p, A2, 16 + len) :: pre) slot hn hnv ds1 z1 hn1 rw pv
                  text time os xf hcrc lit hb (p, A2, 16 + len) (A2 + 16) FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact NBT | exact STR3 | exact TR | exact OSR | exact XFR
          | exact HBX | exact NHB | exact FRM ].
      + (* ---- the slice is not empty: memcpy(the buffer, the slice, len), then the two stores ---- *)
        intros m3 y5 y6 y7 y13 y14 y15 y16 y17 y28 y29 y30 y31 _ LN0 V3 BH BP MU23 WM23 MI3.
        destruct (GRANT m3 V3 BH BP MU23 WM23 MI3) as (K3 & STR3 & NIN & KPAY).
        assert (NHB : (p, A2, 16 + len) <> hb) by (intros E; apply NIN; rewrite E; exact INhb).
        pose proof K3 as (MC3 & DI3 & _).
        pose proof MC3 as (LA3 & LBL3 & errv3 & V3p & REL3 & WF3 & BAND3 & CH3 & SCR3 & HP3 & LR3 & AEF3 & SO3 & PAY3 & CFG3 & IB13 & IB23 & IB33 & ERR3 & UP3 & UR3 & MEMI3 & ST3 & AUX3).
        pose proof LR3 as [ELA3 LRX3]. subst LA3.
        assert (LPOS : 0 < len) by (clear - LN0 LENR; lia).
        destruct (SLICE LPOS) as (P1 & P2 & P3).
        assert (LL : length (to_bytes lit) = Z.to_nat len) by (rewrite to_bytes_length; clear - ELN; lia).
        assert (PAB : blk_addr (ac_buf F) <= pa /\ pa + len <= blk_addr (ac_buf F) + blk_size (ac_buf F)).
        { pose proof IB2 as IB2z. pose proof IB3 as IB3z. pose proof P2 as P2z. zl8h IB2z. zl8h IB3z. zl8h P2z.
          clear - IB1 IB2z IB3z P1 P2z. lia. }
        assert (P3' : bytes_at psegs m3 pa (to_bytes lit)).
        { apply (KPAY _ _ P3); [exact (proj1 PAB)| rewrite LL; clear - PAB LENR; lia]. }
        assert (DJB : blk_addr (p, A2, 16 + len) + blk_size (p, A2, 16 + len) <= blk_addr (ac_buf F) \/ blk_addr (ac_buf F) + blk_size (ac_buf F) <= blk_addr (p, A2, 16 + len)).
        { eapply (pre_apart_allO st3 (ac_lb F) ((p, A2, 16 + len) :: pre) LA0 LBL3 m3 (p, A2, 16 + len) (ac_buf F)); [exact HP3| left; reflexivity| apply in_or_app; left; exact INB]. }
        cbn [blk_addr blk_size fst snd] in DJB.
        assert (BUFR : 0 < blk_addr (ac_buf F) /\ blk_addr (ac_buf F) + blk_size (ac_buf F) <= ATOP).
        { pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & _ & _ & R4 & _).
          split; [exact R1| exact R4]. }
        assert (PAR : 0 <= pa < 2^64) by (clear - PAB BUFR AH LENR; lia).
        assert (A2R : 0 <= A2 + 16 < 2^64) by (clear - BA1 BA4 AH LENR; lia).
        eapply evt_cut.
        { eapply (F_memcpy.memcpy_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
                    FR fc m3 (to_bytes lit) (repeat (Z_to_bv 8 0) (Z.to_nat len)));
            rewrite ?(unsigned_lit pa) by exact PAR; rewrite ?(unsigned_lit (A2 + 16)) by exact A2R;
            rewrite ?(unsigned_lit len) by (clear - LENR; lia);
            [ exact P3' | exact LL | exact BP | clear - DJB PAB LENR; lia | exact MI3 ]. }
        intros ms4 PO4.
        destruct PO4 as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m4 & -> & MU4 & WM4 & MI4 & DST4 & _).
        rewrite (unsigned_lit (A2 + 16)) in MU4, DST4 by exact A2R. rewrite (unsigned_lit len) in MU4, DST4 by (clear - LENR; lia).
        rewrite (ret_pc_even P8_XST) by (unfold P8_XST; cbn; lia).
        assert (PC3 : d_pc (zgrant dT p (16 + len)) <= d_fe (zgrant dT p (16 + len))) by (pose proof (vw_cur _ WF3) as X; lia).
        assert (V4 : VAT psegs m4 (ac_sp F + P_V_OFF) (zgrow_c cT A2 (16 + len))).
        { unfold VAT in V3p |- *. eapply rw_cells_transport; [exact V3p| exact MU4| exact WM4|].
          rewrite VmCells.vcells_size. unfold VSIZE, P_V_OFF. cbn [disjoint_from fst snd]. split; [right; clear - BA4 CE ALO AL; lia| exact I]. }
        assert (K4 : A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb ((p, A2, 16 + len) :: pre) (zgrant dT p (16 + len)) st3 m4 (zgrow_c cT A2 (16 + len))).
        { eapply (A8K_STORE F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb ((p, A2, 16 + len) :: pre) (zgrant dT p (16 + len)) (zgrant dT p (16 + len)) st3 m3 m4
                    (zgrow_c cT A2 (16 + len)) (zgrow_c cT A2 (16 + len)) [(A2 + 16, A2 + 16 + len)]);
            first [ exact AOK | exact K3 | exact MU4 | exact WM4 | exact MI4 | exact V4 | exact REL3 | exact WF3 | exact DI3
                  | exact (mf_refl 0 _ ltac:(lia) PC3) | exact (dkeep_refl _) | reflexivity
                  | (unfold wsA; constructor; [right; exists (p, A2, 16 + len); cbn [fst snd blk_addr blk_size]; split; [left; reflexivity| lia]| constructor]) ]. }
        assert (KS : forall b A0 cs, In b ((p, A2, 16 + len) :: pre) -> b <> (p, A2, 16 + len) -> rw_cells psegs m3 A0 cs -> blk_addr b <= A0 ->
                       A0 + Z.of_nat (cells_size cs) <= blk_addr b + blk_size b -> rw_cells psegs m4 A0 cs).
        { eapply (keepb_storeO st3 (ac_lb F) ((p, A2, 16 + len) :: pre) LA0 LBL3 m3 m4 (p, A2, 16 + len) (A2 + 16) (A2 + 16 + len) HP3 ltac:(left; reflexivity));
            [cbn [blk_addr fst snd]; lia| cbn [blk_addr blk_size fst snd]; lia| exact MU4| exact WM4]. }
        assert (STR4 : a8_struct m4 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0)
          by exact (a8_struct_keepO m3 m4 hb _ _ _ _ _ _ _ _ _ HBS STR3 (fun A0 cs => KS hb A0 cs (or_intror INhb) (fun E => NHB (eq_sym E)))).
        assert (HBX : hbufO m4 ((p, A2, 16 + len) :: pre) (Some lit) (p, A2, 16 + len) (A2 + 16)).
        { unfold hbufO. split; [left; reflexivity|]. split; [reflexivity|].
          split; [cbn [blk_size snd]; clear - ELN; lia|].
          split. { replace (length lit) with (Z.to_nat len) by (clear - ELN; lia). exact DST4. }
          split; [exact FBT|]. clear - ELN LENR. lia. }
        apply evt_done. cbv beta. cbn [fst snd]. cbv beta iota.
        apply implMD_ret. apply evt_done. cbv beta. cbn [fst snd].
        replace (Z_to_bv 64 len) with (Z_to_bv 64 (zlength lit)) by (rewrite ELEN; reflexivity).
        eapply (dhdr_xstore F d (zgrant dT p (16 + len)) m m4 st3 (zgrow_c cT A2 (16 + len)) LA0 bD ((p, A2, 16 + len) :: pre) slot hn hnv ds1 z1 hn1 rw pv
                  text time os xf hcrc lit hb (p, A2, 16 + len) (A2 + 16) FR fc);
          [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K4 | exact NBT | exact STR4 | exact TR | exact OSR | exact XFR
          | exact HBX | exact NHB | exact FRM ].
  Qed.
End Arm8E.
