(*                          (                      ,                     ; api r2          PLAIN, lps         ):
   D17b/DP/Tr2/Sp/P_serrawT.v = the serializer kinds 1 / 2 (the arm_machP fields am_ser_raw / am_ser_zbuf) on r2: the 11-15
   D17b/DP/Sp/P_serrawT.v (ser_rawz_P, ser_raw_P, ser_zbuf_P) RETARGETED to the r2 vocabulary Tr2/{PSpFrame, ArmStmtP, PSpInv}
   in the form of the shared header Tr2/Sp/SerKindsBaseP (GENERIC in librep / hp, RULING R7; agreed with               for the
   DU twin): the 11-15 Section fixed librep := librepP and took its frame laws; here the Section takes the three arm_machP
   fields the proof uses, word for word: LR_FRAME (lr_frame), LR_VM (lr_vm), LR_BYTES (lr_bytes). The walk is           's r2
   edition sr1 of D17b/DP/Sp/P_serraw.v (          dsl_ser_bytes inlined in dsl_serialize, kinds 1 / 2 at
   dsl_serialize+0x54 .. +0xc8, frame 48, saves ra s0 s1 s2), used through its exported p_ser_rawz_spec (statement unchanged).
   r2 changes in the glue: S at SPF + P_S_OFF = SPF + 280; pactx_ok's 7 conjuncts (CHANGES C1); the r2 constant band carried
   by SerKindsBaseP.pconsts_any_frame; MemInvP closed by Tr2/Pf/P_fr_lib.minv_reframe.
   Theorems: ser_raw_P, ser_zbuf_P : Tr2/ArmStmtP.ser_stmtP librep hp K_RAW / K_ZBUF ser_bytes_streamf. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import DPImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require Import PSpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts VmRep ArmSpec DslMonad.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Pf Require Import P_fr_lib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require Import SerKindsBaseP.   (* the shared retarget header *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Sp Require P_serraw.   (* LAST, qualified:           's r2 walk sr1 *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).
#[local] Abbreviation mem := (word -> option byte).

Section SerRawP.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the arm_machP fields the proof uses (Tr2/ArmStmtP l.345, l.354, l.383), word for word *)
  Hypothesis LR_FRAME : LR_FRAME_law librep.
  Hypothesis LR_VM : LR_VM_law librep.
  Hypothesis LR_BYTES : LR_BYTES_law librep.

  Theorem ser_rawz_P : forall kind, kind = K_RAW \/ kind = K_ZBUF -> @ser_stmtP rc librep hp kind ser_bytes_streamf.
  Proof.
    intros kind KK F d s c i o n stream ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc m
           AOK MC DI S0 Hi NTH SF -> -> -> RA -> -> -> -> FRM.
    pose proof MC as (LA & LBL & errv & V & REL & WF & PCS & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold P_TR_FRAME, ARM_STACK_P, P_S_OFF in *.
    assert (RAE : bv_unsigned ra mod 2 = 0) by (destruct RA as [-> | ->]; reflexivity).
    assert (OB : o = ZO_raw stream \/ o = ZO_zbuf stream) by (destruct o; cbn in SF; try discriminate SF; injection SF as <-; tauto).
    assert (HPo : h_p (nthN i (d_h d) h_empty) = Some o) by (rewrite NTH; reflexivity).
    destruct (LR_BYTES m d (pws c) LA LBL i o stream LR Hi HPo OB) as (HN & BY & (p & A0 & t & INA & EP & SZ)).
    rewrite NTH in HN. cbn [h_n] in HN.
    assert (SB : Forall (fun b => 0 <= b < 256) stream).
    { pose proof (di_bytes _ DI) as DB. rewrite Forall_forall in DB.
      apply (DB (nthN i (d_h d) h_empty)); [| rewrite HPo; destruct OB as [-> | ->]; [left| right]; reflexivity].
      rewrite nthN_nth. apply nth_In. rewrite (vw_h_len _ WF). lia. }
    assert (INAL : In (p, A0, t) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply in_lib_arena; exact INA).
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP INAL) as (B1 & B2 & B3 & B4 & B5). cbn in B1, B2, B3, B4, B5.
    assert (LEN : Z.of_nat (length (to_bytes stream)) = n) by (rewrite HN; unfold to_bytes, zlength; rewrite length_map; reflexivity).
    assert (ZN : 0 <= zlength stream) by (unfold zlength; lia).
    unfold wz in *.
    epose proof (P_serraw.p_ser_rawz_spec (ac_sp F) (ac_lo F) kind (ac_sp F + 280) (nthN i (pws c) 0) n [] (to_bytes stream) m FR fc)
      as SPEC.
    eapply evt_mono.
    { eapply SPEC;
        [ exact MEMI | exact ST | clear - ALO; lia | exact A16 | exact RAE
        | unfold K_RAW, K_ZBUF in KK; exact KK
        | clear - A16; Z.div_mod_to_equations; lia | clear - CE ALO AL; lia | clear - AAB AB47; lia | clear; lia
        | exact BY | rewrite EP; clear - B1; lia | exact LEN | rewrite EP; clear - B4 SZ CE HN ZN; lia
        | exact S0 ]. }
    intros ms' PO. destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & m' & -> & MU & WM & MI' & ST' & SC').
    cbn [app] in SC'. rewrite (to_bytes_unsigned_pr stream SB) in SC'.
    unfold ser_postP. exists x5, x6, x7, x11, x12, x13, x14, x15, x16, x17, t3, t4, t5, t6, FR, fc, m'.
    split; [reflexivity|]. split; [exact FRM|].
    split.
    { (* the constant band at the new memory (the walk writes below the frame and S's 20 bytes) *)
      assert (PCS' : PCONSTS_any F m')
        by (eapply pconsts_any_frame; [exact PCS| exact MU| exact WM| unfold P_BAND_OFF; cbn; clear - ALO; lia| unfold P_PRIME_OFF; cbn; clear - ALO; lia]).
      eapply (minv_reframe librep hp LR_FRAME LR_VM F d d s m m' _ c c LA LBL errv);
        try first [exact V| exact REL| exact WF| exact CH| exact SCR| exact HP| exact LR| exact AEF| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                  | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact PCS'| exact MU| exact WM| exact MI'| exact ST'| reflexivity].
      all: try (eapply arena_chain_blocks_of; exact CH).
      all: try (unfold wbelow; repeat constructor; cbn; clear - ALO; lia).
      all: try (unfold zlength in *; lia).
      unfold P_V_OFF, VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM| rewrite vcells_size; cbn; clear - ALO; lia]. }
    split; [unfold PS_cellsN, wz, P_S_OFF; cbv zeta; exact SC'|].
    eapply (presP_ser F s (LA ++ LBL) m m' HP AOK); [unfold P_S_OFF; exact MU| exact WM].
  Qed.

  Theorem ser_raw_P : @ser_stmtP rc librep hp K_RAW ser_bytes_streamf.
  Proof. apply ser_rawz_P. left. reflexivity. Qed.
  Theorem ser_zbuf_P : @ser_stmtP rc librep hp K_ZBUF ser_bytes_streamf.
  Proof. apply ser_rawz_P. right. reflexivity. Qed.
End SerRawP.
