(*                       r2 PLAIN ARM 8, STAGE F, THE STRUCT's GRANT AND THE FIVE READERS,                 11-15 text
   D17b/DP/Sp/P_dhdrO_f.v (      ; w2 plain source) to the r2 frame and the FREE librep (R7). From target_run+0x3278 (the
   inlined dsl_zalloc(80) of the gz_header struct) to the arm's post:
     the grant: the live-cap test (A8M_head.dh_s3), the heap's call (site zinl_mallocO_r2 at tramp_alloc_raw_malloc),
       memset and the link (dh_s4), the packaging (the generic site zinl_grantO_r2 at R := LibRepPin_r2.librepPin, then
       A8P_site.zinl_pin_closeO); from here on the relation is PINNED (A8P_pin.minvp_open); the cap's refusal is the arm's
       exit with DSL_SKIP (A8S_x.dhdr_exit);
     the five readers (A8M_rd.dh_s5: text flag, time, os, xflags, hcrc and extra flags) against the model's six steps
       ([dh_simO]); then the extra field (A8S_e.dhdr_extra) or the name (A8S_n.dhdr_name).
   The model texts are A8_model.a8_bodyMO and a8_fieldsMO. THE READERS NEED V's BIT RESERVOIR EMPTY ([d_nbits dM = 0],
   a premise of the stage, A8_defs.dhdr_body_stmt).
   [dhdr_body_proof] : A8_defs.dhdr_body_stmt librep hp, the statement stage R (A8S_r.dhdr_ways) takes.
   Local copies (   ): u32DO, dsl_u32_runO (r2 Tr2/Pf/P_A00_proof l.98-109: the pointwise 32-bit read, no funext);
   rdok, u8_stepO, flag_step0O, flag_stepNO, dh_simO (11-15 l.70-178, over any hp).
   SECTION HYPOTHESES: those of A8S_e.dhdr_extra (LR_FRAME, LR_VM, acct_post_generic_r2, dsethdr_siteO_r2, note_siteG_r2,
   TW, cstr_siteG_r2, take_siteG_r2, zinl_mallocO_r2, MALLOC, zinl_grantO_r2; 11-15 l.186-200: the six representation
   laws, TW, ZD2, HDNEW, MALLOC). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Pf Require Import F_printf_iface.   (* towrite_stmt *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ArmD Require Import A26D.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import P_u16_u64 P_aflag PA_model PA_lib PA_fr_lib PA_minv PA_hnO PA_mut PA_zsite P_take P_infO_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require P_vnote.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts ByteFacts VmRep ArmSpec DslMonad DslPrimD DslRunD DslZlibD LibInvD.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsD ZArmsGen SpinePure ArmKitP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sites Require Import acct_tailK_r2 acct_post_r2 note_siteG_r2 LibRepPin_r2 LibRepDef_r2 HdNew_r2
     dsethdr_siteO_r2 dsl_zalloc_spec_r2 zinl_mallocO_r2 zinl_grantO_r2 cstr_siteG_r2 take_siteG_r2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf.A8 Require Import A8M_head A8M_rd A8M_mem A8M_xn A8_model A8_defs A8S_x A8P_pin A8P_site A8S_t A8S_c A8S_n A8S_e.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the model's 32-bit read, pointwise (r2 Tr2/Pf/P_A00_proof l.98-109, word for word) *)
(* ===================================================================== *)
Definition u32DO (d : DS) : Z * DS :=
  let '(a, d1) := A26D.u16D d in let '(b, d2) := A26D.u16D d1 in (a + 65536 * b, d2).

Lemma dsl_u32_runO : forall (d : DS) (st : PState),
  (DslPrimD.dsl_u32 : MD PState bptr DslZlib.zt DslZlib.zobj Z) d st = mret (u32DO d) st.
Proof.
  intros. unfold DslPrimD.dsl_u32, u32DO. unfold bindD, retD, mbind. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d) as [a d1]. cbn [fst snd]. rewrite A26D.dsl_u16_run. unfold mret.
  cbn [ITree.ebind ITree.bind fst snd].
  destruct (A26D.u16D d1) as [b d2]. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the readers' model steps against V's record (11-15 l.70-178, over any hp) *)
(* ===================================================================== *)
Section Readers.
  Context {rc : runConstT}.
  Variable hp : option DslZlib.zobj -> Z -> Prop.

  Definition rdok (d0 d : DS) : Prop := vm_wf d /\ dkeep d0 d /\ dinv d /\ mf 0 d0 d.

  Lemma u8_stepO : forall (F : actxP) (d0 d : DS) (c : vmc) (p b n : Z),
    vm_rel hp (ac_pay F) (ac_cfg F) d (set_bits (set_pc c p) b n) -> rdok d0 d ->
    fst (A26D.u8D d) = fst (obyte (mv_frame_end c) (to_bytes (d_prog d0)) p)
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (snd (A26D.u8D d))
         (set_bits (set_pc c (snd (obyte (mv_frame_end c) (to_bytes (d_prog d0)) p))) b n)
    /\ rdok d0 (snd (A26D.u8D d)).
  Proof.
    intros F d0 d c p b n REL (WF & DK & DI & MF).
    pose proof (PA_model.u8_sim hp (ac_pay F) (ac_cfg F) d _ REL WF) as (A1 & R1 & W1 & K1).
    assert (EP : d_prog d = d_prog d0) by (destruct DK as (X & _); exact X). rewrite EP in A1.
    assert (FORM : forall P, u8_val (set_bits (set_pc c p) b n) P = fst (obyte (mv_frame_end c) P p)
                           /\ set_pc (set_bits (set_pc c p) b n) (u8_pc (set_bits (set_pc c p) b n))
                              = set_bits (set_pc c (snd (obyte (mv_frame_end c) P p))) b n).
    { intros P. destruct c. unfold u8_val, u8_pc, obyte, set_bits, set_pc. cbn.
      match goal with |- context [if ?t then _ else _] => destruct t end; split; reflexivity. }
    destruct (FORM (to_bytes (d_prog d0))) as [FV FC].
    assert (PC : d_pc d <= d_fe d) by (pose proof (vw_cur _ WF) as X; lia).
    split; [rewrite A1; exact FV|]. split; [rewrite <- FC; exact R1|].
    split; [exact W1|]. split; [exact (dkeep_trans _ _ _ DK K1)|].
    split; [exact (prstep_dinv _ _ (PA_model.u8D_prstep d) PC DI)|].
    exact (mf_trans 0 0 _ _ _ MF (prstep_mf _ _ (PA_model.u8D_prstep d) PC) ltac:(lia) ltac:(lia)).
  Qed.

  Lemma flag_step0O : forall (F : actxP) (d : DS) (c : vmc), vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> dinv d -> mv_nbits c = 0 ->
    Z.b2z (fst (PA_model.flagD d)) = Z.land (fst (obyte (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))) 1
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (snd (PA_model.flagD d))
         (set_bits (set_pc c (snd (obyte (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))))
                   (Z.shiftr (fst (obyte (mv_frame_end c) (to_bytes (d_prog d)) (mv_pc c))) 1) 7)
    /\ rdok d (snd (PA_model.flagD d)).
  Proof.
    intros F d c REL WF DI NB.
    pose proof (PA_model.flag_sim hp (ac_pay F) (ac_cfg F) d c REL WF) as (FV & FREL & FWF & FKEEP).
    unfold flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc in FV, FREL. rewrite NB in FV, FREL.
    change (0 =? 0) with true in FV, FREL. cbv iota in FV, FREL.
    assert (PC : d_pc d <= d_fe d) by (pose proof (vw_cur _ WF) as X; lia).
    split; [exact FV|]. split; [exact FREL|].
    split; [exact FWF|]. split; [exact FKEEP|]. split; [exact (PA_model.flagD_dinv d DI)| exact (PA_model.flagD_mf d PC)].
  Qed.

  Lemma flag_stepNO : forall (F : actxP) (d0 d : DS) (c : vmc) (p b n : Z), n <> 0 ->
    vm_rel hp (ac_pay F) (ac_cfg F) d (set_bits (set_pc c p) b n) -> rdok d0 d ->
    Z.b2z (fst (PA_model.flagD d)) = Z.land b 1
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (snd (PA_model.flagD d)) (set_bits (set_pc c p) (Z.shiftr b 1) (n + -1))
    /\ rdok d0 (snd (PA_model.flagD d)).
  Proof.
    intros F d0 d c p b n NZ REL (WF & DK & DI & MF).
    assert (NZ' : mv_nbits (set_bits (set_pc c p) b n) <> 0) by exact NZ.
    destruct (flag_stepO hp F d _ REL WF DI NZ') as (FV & FREL & FWF & FKEEP & FDI & FMF & _ & _).
    assert (E : set_bits (set_bits (set_pc c p) b n) (Z.shiftr b 1) (n + -1) = set_bits (set_pc c p) (Z.shiftr b 1) (n + -1))
      by (destruct c; reflexivity).
    split; [exact FV|]. split; [rewrite <- E; exact FREL|].
    split; [exact FWF|]. split; [exact (dkeep_trans _ _ _ DK FKEEP)|]. split; [exact FDI|].
    exact (mf_trans 0 0 _ _ _ MF FMF ltac:(lia) ltac:(lia)).
  Qed.

  (** THE SIX STEPS: text flag, time, os, xflags, hcrc flag, extra flag, against dh_s5's record and struct *)
  Lemma dh_simO : forall (F : actxP) (d : DS) (c : vmc), vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d -> dinv d -> mv_nbits c = 0 ->
    let P := to_bytes (d_prog d) in
    let r1 := PA_model.flagD d in let r2 := u32DO (snd r1) in let r3 := A26D.choiceD 256 (snd r2) in
    let r4 := A26D.choiceD 256 (snd r3) in let r5 := PA_model.flagD (snd r4) in let r6 := PA_model.flagD (snd r5) in
    Z.b2z (fst r1) = Z.land (dh_b0 c P) 1
    /\ fst r2 = fst (dh_ob c P 1) + 256 * fst (dh_ob c P 2) + 65536 * (fst (dh_ob c P 3) + 256 * fst (dh_ob c P 4))
    /\ Z.of_N (fst r3) = fst (dh_ob c P 5) /\ Z.of_N (fst r4) = fst (dh_ob c P 6)
    /\ Z.b2z (fst r5) = Z.land (Z.shiftr (dh_b0 c P) 1) 1
    /\ Z.b2z (fst r6) = dh_fe c P
    /\ vm_rel hp (ac_pay F) (ac_cfg F) (snd r6) (dh_vmc c P) /\ rdok d (snd r6).
  Proof.
    intros F d c REL WF DI NB. cbv zeta.
    assert (PCFE : mv_pc c <= mv_frame_end c).
    { pose proof REL as (_ & _ & E3 & _ & E5 & _). rewrite E3, E5. pose proof (vw_cur _ WF) as X. lia. }
    set (P := to_bytes (d_prog d)). set (fe := mv_frame_end c).
    pose proof (obn_bounds fe P (mv_pc c) 5 PCFE) as [B5 _]. pose proof (obn_bounds fe P (mv_pc c) 6 PCFE) as [B6 _].
    destruct (flag_step0O F d c REL WF DI NB) as (V1 & R1 & OK1). fold P fe in V1, R1.
    set (d1 := snd (PA_model.flagD d)) in *.
    (* the u32: four bytes *)
    unfold u32DO, A26D.u16D.
    destruct (u8_stepO F d d1 c _ _ _ R1 OK1) as (A1 & R2 & OK2). fold P fe in A1, R2.
    destruct (A26D.u8D d1) as [a1 e1] eqn:E1. cbn [fst snd] in A1, R2, OK2. cbv beta iota.
    destruct (u8_stepO F d e1 c _ _ _ R2 OK2) as (A2 & R3 & OK3). fold P fe in A2, R3.
    destruct (A26D.u8D e1) as [a2 e2] eqn:E2. cbn [fst snd] in A2, R3, OK3. cbv beta iota.
    destruct (u8_stepO F d e2 c _ _ _ R3 OK3) as (A3 & R4 & OK4). fold P fe in A3, R4.
    destruct (A26D.u8D e2) as [a3 e3] eqn:E3. cbn [fst snd] in A3, R4, OK4. cbv beta iota.
    destruct (u8_stepO F d e3 c _ _ _ R4 OK4) as (A4 & R5 & OK5). fold P fe in A4, R5.
    destruct (A26D.u8D e3) as [a4 e4] eqn:E4. cbn [fst snd] in A4, R5, OK5. cbv beta iota. cbn [fst snd].
    (* the two choices: one byte each *)
    unfold A26D.choiceD.
    destruct (u8_stepO F d e4 c _ _ _ R5 OK5) as (A5 & R6 & OK6). fold P fe in A5, R6.
    destruct (A26D.u8D e4) as [a5 e5] eqn:E5. cbn [fst snd] in A5, R6, OK6. cbv beta iota. cbn [fst snd].
    destruct (u8_stepO F d e5 c _ _ _ R6 OK6) as (A6 & R7 & OK7). fold P fe in A6, R7.
    destruct (A26D.u8D e5) as [a6 e6] eqn:E6. cbn [fst snd] in A6, R7, OK7. cbv beta iota. cbn [fst snd].
    change (256 =? 0)%N with false. cbv iota.
    (* the two flags out of the reservoir *)
    destruct (flag_stepNO F d e6 c _ _ 7 ltac:(lia) R7 OK7) as (V5 & R8 & OK8).
    destruct (flag_stepNO F d _ c _ _ (7 + -1) ltac:(lia) R8 OK8) as (V6 & R9 & OK9).
    assert (RA5 : 0 <= a5 < 256) by (rewrite A5; exact B5).
    assert (RA6 : 0 <= a6 < 256) by (rewrite A6; exact B6).
    split; [exact V1|].
    split; [rewrite A1, A2, A3, A4; reflexivity|].
    split; [rewrite N2Z.inj_mod, Z2N.id by lia; rewrite Z.mod_small by (cbn; lia); exact A5|].
    split; [rewrite N2Z.inj_mod, Z2N.id by lia; rewrite Z.mod_small by (cbn; lia); exact A6|].
    split; [exact V5|].
    split; [rewrite Z.shiftr_shiftr in V6 by lia; exact V6|].
    split; [rewrite !Z.shiftr_shiftr in R9 by lia; exact R9| exact OK9].
  Qed.
End Readers.

Section Arm8F.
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
  #[local] Abbreviation NAME := (dhdr_name librep hp LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2).
  #[local] Abbreviation EXTRA := (dhdr_extra librep hp LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2
                                    take_siteG_r2 zinl_mallocO_r2 MALLOC zinl_grantO_r2).

  (* ------------------------------------------------------------------- *)
  (** *** the five readers (11-15 l.216)                                  *)
  (* ------------------------------------------------------------------- *)
  (** +0x32d4: a2 = 0 (the reservoir is empty), s0 = the struct's block: the readers, then the extra field or the name *)
  Lemma dhdr_fields : forall (F : actxP) (d dC : DS) (m mC : mem) (st : PState) (cC : vmc)
      (LA0 : list block) (bD : DS) (pre : list block)
      (slot : N) (hn hnv : Z) (ds1 : deflate_state) (z1 : zstrm) (hn1 rw pv : Z)
      (hb : block) (FR : bvmap 5 word) (fc : bv 32)
      (y1 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31 : word),
    pactx_ok F -> arm_room d -> d_n_ok d < d_budget d -> d_n_liberr d < d_budget d -> d_n_skip d < d_budget d ->
    A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC st mC cC ->
    mv_nbits cC = 0 ->
    rw_cells psegs mC (blk_addr hb + 16) (hdr8 ZC4 ZC8 ZC4 ZC4 ZC4) -> frm0 fc ->
    implM psegs (a8_fieldsMO slot hn ds1 z1 hn1 rw dC) st
      (fun (r : Z * DS) (st' : PState) (ms' : machine_state) =>
         implM psegs (accountD (Z.of_N 8%N) (fst r) (snd r)) st'
           (arm_postP librep hp F 8%N d m (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)) ms')
      (MS (mkR y1 (Z_to_bv 64 (ac_sp F)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP) x5 x6 x7
               (Z_to_bv 64 (blk_addr hb)) x9 x10 x11 (Z_to_bv 64 0) x13 x14 x15 x16 x17 x18 (Z_to_bv 64 8)
               (Z_to_bv 64 pv) (Z_to_bv 64 1) (Z_to_bv 64 (ac_cfg F)) (Z_to_bv 64 (ac_sp F + P_VH_END)) (Z_to_bv 64 rw)
               (Z_to_bv 64 P_FNV_BASIS) (Z_to_bv 64 (pk_cfg_len (ac_k F))) x27 x28 x29 x30 x31)
          FR (Z_to_bv 64 P8_RD0) fc None mC (seg_rom psegs)).
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2 take_siteG_r2
              zinl_mallocO_r2 MALLOC zinl_grantO_r2.
    intros F d dC m mC st cC LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv hb FR fc
           y1 x5 x6 x7 x9 x10 x11 x13 x14 x15 x16 x17 x18 x27 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK K NB0 HZ FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    pose proof K as (MC & DI & MF & SLT & NTH & PWSL & USED & WBE & RWR & INhb & HBS & BD & PRA).
    pose proof MC as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & [ELA LRX] & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    subst LA.
    destruct (pre_rangeO st (ac_lb F) pre LA0 LBL mC hb HP INhb) as (RH1 & RH3 & RH4 & RH5).
    pose proof (u8_pre_ofA hp F dC st mC cC (pre ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & PRE & PPOS & PTOP).
    pose proof REL as (F1 & F2 & F3 & F4 & F5 & Frest).
    assert (PCFE : mv_pc cC <= mv_frame_end cC) by (rewrite F3, F5; pose proof (vw_cur _ WF) as X; lia).
    assert (PLO : mv_prog cC + mv_prog_len cC <= ac_sp F).
    { rewrite F1, F2. pose proof PTOP as PT. zl8h PT. zl8g. clear - PT CE ALO. lia. }
    assert (PSEP : blk_addr hb + 96 <= mv_prog cC \/ mv_prog cC + mv_prog_len cC <= blk_addr hb).
    { assert (D : blk_addr hb + blk_size hb <= blk_addr (ac_buf F) \/ blk_addr (ac_buf F) + blk_size (ac_buf F) <= blk_addr hb)
        by (eapply pre_apart_allO; [exact HP| exact INhb| apply in_or_app; left; exact INB]).
      rewrite F1, F2. pose proof IB2 as IB2z. pose proof IB3 as IB3z. zl8h IB2z. zl8h IB3z. zl8g. clear - D HBS IB1 IB2z IB3z. lia. }
    (* ==== the model's six steps against V's record ==== *)
    pose proof (dh_simO hp F dC cC REL WF DI NB0) as SIM. cbv zeta in SIM.
    destruct SIM as (V1 & V2 & V3 & V4 & V5 & V6 & R6 & (WF6 & DK6 & DI6 & MF6)).
    unfold a8_fieldsMO.
    eapply (implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    eapply (implMD_run_bind DslPrimD.dsl_u32 u32DO); [intros st0; apply dsl_u32_runO|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 256) (A26D.choiceD 256)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind (DslPrimD.dsl_choice 256) (A26D.choiceD 256)); [intros st0; apply A26D.dsl_choice_run|]. cbv beta.
    eapply (implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    unfold a8_eMO.
    eapply (implMD_run_bind DslPrimD.dsl_flag PA_model.flagD); [intros st0; apply PA_model.dsl_flag_run|]. cbv beta.
    set (P := to_bytes (d_prog dC)) in *.
    set (text := fst (PA_model.flagD dC)) in *. set (d1 := snd (PA_model.flagD dC)) in *.
    set (time := fst (u32DO d1)) in *. set (d2 := snd (u32DO d1)) in *.
    set (os := fst (A26D.choiceD 256 d2)) in *. set (d3 := snd (A26D.choiceD 256 d2)) in *.
    set (xf := fst (A26D.choiceD 256 d3)) in *. set (d4 := snd (A26D.choiceD 256 d3)) in *.
    set (hcrc := fst (PA_model.flagD d4)) in *. set (d5 := snd (PA_model.flagD d4)) in *.
    set (d6 := snd (PA_model.flagD d5)) in *.
    assert (B1 : 0 <= fst (dh_ob cC P 1) < 256) by exact (proj1 (obn_bounds _ P _ 1 PCFE)).
    assert (B2 : 0 <= fst (dh_ob cC P 2) < 256) by exact (proj1 (obn_bounds _ P _ 2 PCFE)).
    assert (B3 : 0 <= fst (dh_ob cC P 3) < 256) by exact (proj1 (obn_bounds _ P _ 3 PCFE)).
    assert (B4 : 0 <= fst (dh_ob cC P 4) < 256) by exact (proj1 (obn_bounds _ P _ 4 PCFE)).
    assert (B5 : 0 <= fst (dh_ob cC P 5) < 256) by exact (proj1 (obn_bounds _ P _ 5 PCFE)).
    assert (B6 : 0 <= fst (dh_ob cC P 6) < 256) by exact (proj1 (obn_bounds _ P _ 6 PCFE)).
    assert (TR : 0 <= time < 2^32) by (rewrite V2; clear - B1 B2 B3 B4; lia).
    assert (OSR : (os < 256)%N) by (clear - V3 B5; lia).
    assert (XFR : (xf < 256)%N) by (clear - V4 B6; lia).
    assert (NB5 : 2 <= mv_nbits (dh_vmc cC P)) by (change (2 <= 5); lia).
    assert (PB : u8ro psegs mC (mv_prog cC) P) by (rewrite F1; unfold u8ro; exact PAY).
    (* what both ways out of the readers share *)
    assert (STEP : forall m1, VAT psegs m1 (ac_sp F + 520) (dh_vmc cC P) -> rw_cells psegs m1 (blk_addr hb + 16) (dh_hdr cC P) ->
                     mem_inv psegs m1 -> munch (dh_W (ac_sp F) (blk_addr hb)) mC m1 -> wmono psegs mC m1 ->
                     A8K F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre d6 st m1 (dh_vmc cC P)
                     /\ a8_struct m1 (blk_addr hb) (if text then 1 else 0) time (Z.of_N xf) (Z.of_N os) 0 (if hcrc then 1 else 0) 0 0 0).
    { (*       a CLOSED side goal, its kernel check apart from the lemma's Qed *)
      abstract (intros m1 V1' HDR1 MI1 MU1 WM1; split;
        [ eapply (A8K_STORE F d m slot hn hnv hn1 rw pv z1 ds1 LA0 bD hb pre dC d6 st mC m1 cC (dh_vmc cC P) (dh_W (ac_sp F) (blk_addr hb)));
            first [ exact AOK | exact K | exact MU1 | exact WM1 | exact MI1 | exact V1' | exact R6 | exact WF6 | exact DI6 | exact MF6 | exact DK6
                  | reflexivity
                  | (unfold wsA, dh_W; constructor; [left; cbn [fst snd]; lia|]; constructor; [left; cbn [fst snd]; lia|];
                     constructor; [right; exists hb; cbn [fst snd]; split; [exact INhb| lia]| constructor]) ]
        | unfold dh_hdr in HDR1; destruct (hdr8_parts m1 (blk_addr hb) _ _ _ _ _ HDR1) as (S1 & S2 & S3 & S4);
          rewrite <- V1, <- V2, <- V4, <- V3 in S1; rewrite <- V5 in S3;
          split; [exact S1|]; split; [exact S2|]; split; [exact S3| exact S4] ]). }
    (* ==== +0x32d4: the readers ==== *)
    apply implM_prefix'.
    eapply (dh_s5 _ (ac_sp F) (blk_addr hb) cC P mC FR fc);
      [ lia | lia | exact RH1 | clear - RH4 HBS CE ALO AL; lia | exact V | exact PB | exact MEMI | exact PRE | exact PLO | exact PSEP | exact HZ | |].
    - (* ===== the extra flag is set ===== (      a CLOSED branch, checked apart) *)
      abstract (
      intros m1 y5 y11 y12 y13 y14 y15 y16 y17 FE V1' HDR1 PB1 MI1 MU1 WM1;
      destruct (STEP m1 V1' HDR1 MI1 MU1 WM1) as (K1 & STR1);
      revert V6; destruct (fst (PA_model.flagD d5)); intros V6;
        [ apply evt_done; cbv beta iota;
          (* A8S_e.dhdr_extra states the model text in this goal's own (spelt-out) form: the application is syntactic (speed) *)
          eapply (EXTRA F d d6 m m1 st (dh_vmc cC P) LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc hb FR fc);
            [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K1 | exact NB5 | exact STR1 | exact TR | exact OSR | exact XFR
            | exact FRM ]
        | exfalso; cbv beta iota delta [Z.b2z] in V6; clear - V6 FE; lia ]).
    - (* ===== no extra field: the name flag ===== (      a CLOSED branch, checked apart) *)
      abstract (
      intros m1 y5 y11 y12 y13 y14 y15 y16 y17 FE V1' HDR1 PB1 MI1 MU1 WM1;
      destruct (STEP m1 V1' HDR1 MI1 MU1 WM1) as (K1 & STR1);
      revert V6; destruct (fst (PA_model.flagD d5)); intros V6;
        [ exfalso; cbv beta iota delta [Z.b2z] in V6; clear - V6 FE; lia
        | apply evt_done; cbv beta iota;
          eapply (implMD_run_bind _ (fun d0 : DS => (@None (list Z), d0))); [intros st0; reflexivity|]; cbv beta; cbn [fst snd];
          change (Z_to_bv 64 5) with (Z_to_bv 64 (mv_nbits (dh_vmc cC P)));
          eapply (NAME F d d6 m m1 st (dh_vmc cC P) LA0 bD pre slot hn hnv ds1 z1 hn1 rw pv text time os xf hcrc None hb hb 0 FR fc);
            [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K1 | exact NB5 | exact STR1 | exact TR | exact OSR | exact XFR
            | exact eq_refl | intros X; exfalso; apply X; reflexivity | exact FRM ] ]).
  Qed.

  (* ------------------------------------------------------------------- *)
  (** *** the struct's grant (11-15 l.324)                                *)
  (* ------------------------------------------------------------------- *)
  (** +0x3278: the inlined dsl_zalloc(80): refused: DSL_SKIP (s11 = 2 since the head) ; granted: the readers *)
  Lemma dhdr_body_proof : dhdr_body_stmt librep hp.
  Proof using LR_FRAME LR_VM acct_post_generic_r2 dsethdr_siteO_r2 note_siteG_r2 TW cstr_siteG_r2 take_siteG_r2
              zinl_mallocO_r2 MALLOC zinl_grantO_r2.
    unfold dhdr_body_stmt.
    intros F d dM m mM st cM slot hn ds1 z1 hn1 rw pv FR fc
           y1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x28 x29 x30 x31
           AOK ROOM NOK NLE NSK MC DI MF NB0 SLT NTH PWSL USED RWR BD PRA FRM.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P in *.
    (* the relation, pinned at its own lists from here on *)
    destruct (minvp_open librep hp F dM st mM cM MC) as (LA0 & MCP).
    pose proof MCP as (LA & LBL & errv & V & REL & WF & BAND & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof LR as [ELA [L4 LP]]. subst LA.
    pose proof (u8_pre_ofA hp F dM st mM cM ([] ++ LA0) LBL AOK V REL WF CH HP IB1 IB2 IB3) as (WFC & _ & _ & _).
    assert (ELV : mv_live cM = d_live dM).
    { pose proof REL as RR. unfold vm_rel in RR. do 25 (destruct RR as [_ RR]). exact (proj1 RR). }
    assert (ENB : mv_nbits cM = 0).
    { pose proof REL as RR. unfold vm_rel in RR. repeat match type of RR with _ /\ _ /\ _ => destruct RR as [_ RR] end.
      rewrite (proj2 RR). exact NB0. }
    pose proof (vw_live _ WF) as RLV.
    assert (PCM : d_pc dM <= d_fe dM) by (pose proof (vw_cur _ WF) as X; lia).
    pose proof BAND as (af & rp & PC).
    (* ==== the model: dsl_zalloc(80), then the fields ==== *)
    unfold a8_bodyMO. change SIZEOF_gz_header with (Z.to_N 80). apply implMD_bind_cps.
    (* ==== +0x3278: the live-cap test ==== *)
    apply implM_prefix'.
    eapply (dh_s3 _ (ac_sp F) af rp (ac_k F) cM mM FR fc); [lia| lia| exact V| exact WFC| exact PC| rewrite ELV; lia| |].
    - (* ===== the cap refuses: DSL_SKIP, the exit ===== *)
      intros y10 y11 y12 BIG. apply evt_done.
      eapply (zinl_refusedO dM st 80); [lia| lia| rewrite <- ELV; clear - BIG; lia|].
      apply evt_done. cbv beta. cbn [fst snd negb]. cbv beta iota.
      apply implMD_ret. apply evt_done. cbn [fst snd].
      rewrite accountD_eq. unfold DslPrimD.modify. apply implMD_modify.
      assert (PSCR : pscratch F mM) by exact (a8_bands_pscratchO F mM hn BD).
      assert (AF : arm_frame d dM) by (eapply (mf_arm_frame 6); [exact MF| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia]).
      eapply (dhdr_exit librep hp LR_FRAME LR_VM acct_post_generic_r2 F d dM m mM st cM DSL_SKIP FR fc);
        [ exact AOK | exact NOK | exact NLE | exact NSK | unfold DSL_SKIP; lia | exact MC | exact PSCR | exact PRA | exact DI | exact AF | exact FRM ].
    - (* ===== the cap passes: the heap's call, memset and the link, the grant's packaging ===== *)
      intros y11 y12 OKL. apply evt_done.
      assert (OKD : d_live dM + (16 + 80) <= 4194304) by (rewrite <- ELV; clear - OKL; lia).
      eapply P_vnote.implM_post_evt_sp.
      { eapply (zinl_mallocO_r2 MALLOC (ac_lo F) (ac_ab F) (ac_sp F) 80 dM st (ac_lb F ++ ([] ++ LA0) ++ LBL) mM FR fc errv);
          [ exact HP | exact AUX | lia | exact AB47 | exact ST | exact CE | unfold ZINL_STACK_P, RMALLOC_STACK; lia | exact ERR | exact MEMI
          | lia | lia | exact OKD ]. }
      cbv beta. intros [ok dz] st3 ms3 PO.
      destruct PO as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m2 & errv2 & p & A & -> & E & MALP).
      injection E as -> ->.
      pose proof MALP as (MI2 & ST2 & ERR2 & AUX2 & HPR & FAE & SOE & BR & HEAP2 & (junk & BLK2)).
      pose proof BR as (BA1 & BA2 & BA3 & BA4 & BA5).
      rewrite (ret_pc_even P8_RET_MAL) by (unfold P8_RET_MAL; cbn; lia).
      unfold wz in *.
      assert (V2 : VAT psegs m2 (ac_sp F + 520) cM).
      { unfold VAT in *. eapply rheap_pres_rw_cells; [exact HPR| exact V| left; unfold P_V_OFF; lia]. }
      eapply (dh_s4 _ (ac_sp F) A cM junk m2 FR fc);
        [ lia | lia | clear - BA1 BA4 AH; lia | exact V2 | exact WFC | exact (flag_okO hp _ _ dM cM REL WF) | exact MI2
        | intros _; split; [exact BLK2| clear - BA4 CE ALO AL; lia] | intros X; exfalso; clear - X BA1; lia |].
      intros m3 y5 y6 y7 z11 y13 y14 y15 y16 y17 y28 y29 y30 y31 _ V3 BH3 MU23 WM23 MI3.
      assert (GP : zinl_grantP (librepPin librep LA0 dM) hp F dM st cM ([] ++ LA0) LBL mM (ac_sp F) 80 st3 m3 errv2 p A).
      { eapply (zinl_grantO_r2 (librepPin librep LA0 dM) (pin_frame librep LA0 dM LR_FRAME) (pin_arena librep LA0 dM)
                  F dM st st3 mM m2 m3 cM ([] ++ LA0) LBL errv errv2 (ac_sp F) 80 p A);
          first [ exact AOK | exact V | exact REL | exact WF | exact CH | exact SCR | exact HP | exact LP | exact AEF | exact SO
                | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3 | exact ERR | exact UP | exact UR | exact MEMI | exact AUX
                | exact ST | exact A16 | exact MALP | exact MU23 | exact WM23 | exact MI3 | exact BH3 | exact V3 | exact OKD | idtac ].
        all: try (unfold ZINL_STACK_P, RMALLOC_STACK; lia). }
      destruct (zinl_pin_closeO librep hp F dM st st3 cM LA0 dM [] LBL mM m3 errv2 80 p A AOK BAND HP L4 IB1 IB2 IB3 GP)
        as (MC3 & NIN & TRC & PR3 & KEEPB & BR' & QC3).
      set (hb := (p, A, 16 + 80)) in *.
      assert (HZ : rw_cells psegs m3 (blk_addr hb + 16) (hdr8 ZC4 ZC8 ZC4 ZC4 ZC4)).
      { eapply rw_cells_recast; [exact QC3| | |].
        - unfold hdr8, ZC4, ZC8. cbn [cells_wf cell_wf]. repeat split; try reflexivity; try exact I.
        - reflexivity.
        - reflexivity. }
      assert (K3 : A8K F d m slot hn hn hn1 rw pv z1 ds1 LA0 dM hb [hb] (zgrant dM p (16 + 80)) st3 m3 (zgrow_c cM A (16 + 80))).
      { split; [exact MC3|].
        split; [exact (zgrant_dinv dM p (16 + 80) DI ltac:(lia) OKD)|].
        split; [exact (mf_trans 6 0 _ _ _ MF (zgrant_mf dM p (16 + 80) PCM) ltac:(lia) ltac:(lia))|].
        split; [exact SLT|]. split; [exact NTH|]. split; [exact PWSL|]. split; [exact USED|]. split; [reflexivity|]. split; [exact RWR|].
        split; [left; reflexivity|]. split; [reflexivity|].
        split; [exact (a8_bands_siteO F mM m3 hn AOK BD TRC PR3)|].
        eapply presP_trans; [exact PRA| exact (presP_weakenO F (winVP F) (winArmP F) mM m3 (winVP_armO F) PR3)]. }
      assert (NB3 : mv_nbits (zgrow_c cM A (16 + 80)) = 0) by exact ENB.
      rewrite ENB.
      apply evt_done. cbv beta. cbn [fst snd negb]. cbv beta iota.
      eapply (dhdr_fields F d (zgrant dM p (16 + 80)) m m3 st3 (zgrow_c cM A (16 + 80)) LA0 dM [hb] slot hn hn ds1 z1 hn1 rw pv hb FR fc);
        [ exact AOK | exact ROOM | exact NOK | exact NLE | exact NSK | exact K3 | exact NB3 | exact HZ | exact FRM ].
  Qed.
End Arm8F.
