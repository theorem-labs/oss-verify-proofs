(*                          (                ; api r2          ASAN, pin                     , lps         ): the digest arm's
   walks of row A_V2_SUB0 (V_check_stmtA 1) in the FOOTPRINT form (LibA/ExecF.evtF, DUA/Sp/FpKitA), over
   D17b/DUA/Tr2/Sp/A_tr_J.lregs0 (V in s10, the shadow base SHB in s6, s5 = 1), under the 11-15 names of        
   D17b/DUA/Sp/A_tr_V1A.v (replay 0): A_tr_VDG (l.46-70) and A_tr_VDGr (l.74-93). Module
   OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf.A_V2_SUB0_wF. The same r2 code as my evt walk A_V2_SUB0_walk (        ),
   whose header lists it; what differs from 11-15: the offsets (+0x31d8 -> +0x2f10, the compare site +0x4a50 -> +0x47a8 =
                 's A_tr_VCMP.A_TR_VCMP1), V in s10 (11-15 s11), and the arm sets s4 := 1 at +0xad0 for the shared fail tail
   (A_S06_VOP_wH.A_tr_VF stores failed := s4). The short line goes to              's A_S06_VOP_wH.A_TR_VS0 (+0x2ab4).
   String objects by AddrA name (.str.5 / .str.6 / .str.7 / .str.8;           's                    checked the auipc sums
   for the evt walk). Symbol plus offset only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Seg Require A_V_stmts.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Pf Require Import A_S06_VOP_wH A_tr_VCMP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import A_tr_J.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition A_TR_VDGR : Z := AddrA.f_target_run + 0x2f10.   (** after the digest arm's dsl_vop_u64 (11-15 + 0x31d8) *)

Section TrV1.
  Context {rc : runConstT}.

  (** the digest arm + 0xacc: sub a3,a3,a5 ; li s4,1 ; li a0,7 ; bgeu a0,a3 -> + 0xae0 (a1 = .str.5 ; j the short tail
      + 0x2ab4); else j + 0x2f04: ld s2,160(s10) ; mv a0,s10 ; jal dsl_vop_u64 (ra + 0x2f10) *)
  Lemma A_tr_VDG : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB fe pc : Z) (v : vmc)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x10 x11 x12 x14 x16 x17 x18 x19 x20 x28 x29 x30 x31 : word),
    AddrA.img_hi <= V -> V + VSIZE <= 2^64 -> 0 <= pc <= fe -> fe < 2^64 -> VAT psegs m V v ->
    rng RNG V VSIZE -> rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) ->
    (forall y10 : word, fe - pc <= 7 ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 y10 (Z_to_bv 64 AddrA.d_dsl____str__5)
                                     x12 (Z_to_bv 64 (fe - pc)) x14 (Z_to_bv 64 pc) x16 x17 x18 x19 (Z_to_bv 64 1)
                                     x28 x29 x30 x31)
                              F (Z_to_bv 64 A_TR_VS0) fc None m (seg_rom psegs))) ->
    (7 < fe - pc ->
       ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VDGR) x5 x6 x7 (Z_to_bv 64 V) x11
                                     x12 (Z_to_bv 64 (fe - pc)) x14 (Z_to_bv 64 pc) x16 x17 (Z_to_bv 64 (mv_digest v)) x19
                                     (Z_to_bv 64 1) x28 x29 x30 x31)
                              F (Z_to_bv 64 AddrA.f_dsl_vop_u64) fc None m (seg_rom psegs))) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 x10 x11 x12 (Z_to_bv 64 fe) x14 (Z_to_bv 64 pc)
                                  x16 x17 x18 x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 (vop_targetA 1)) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros VI VB PC FE V0 RV RI KS KF. unfold lregs0 in *. unfold VSIZE in *.
    unfold vop_targetA, A_V_stmts.A_V_ENTRY, A_V_stmts.A_V_DIGEST. cbn [Z.eqb Pos.eqb]. cbv iota.
    vat_open V0.
    zstep. zstep. zstep. zstep.
    destruct (Z.le_gt_cases (fe - pc) 7) as [LE7|GT7].
    - brF_t Br. clear Br. zstep. zstep. zstep. unfold A_TR_VS0 in KS. exact (KS _ LE7).
    - brF_f Br. clear Br. zstep. zstep. zstep. zstep. unfold A_TR_VDGR in KF. exact (KF GT7).
  Qed.

  (** after dsl_vop_u64, + 0x2f10 (a0 = want): mv s3,a0 ; bne a0,s2 -> + 0x2f1c (a4 = .str.8, FAIL ; j + 0x4468), else
      j + 0x4460 (a4 = .str.7, pass) ; a1 = .str.6 ; j + 0x4798: mv a0,s10 ; mv a2,s3 ; mv a3,s2 ; jal dsl_vnote
      (ra = the compare site A_TR_VCMP1 = + 0x47a8) *)
  Lemma A_tr_VDGr : forall (RNG : footprint) (Q : machine_state -> Prop) (GP SPE S1 V FB want got : Z)
      (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
      (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x19 x20 x28 x29 x30 x31 : word),
    0 <= want < 2^64 -> 0 <= got < 2^64 ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB (Z_to_bv 64 A_TR_VCMP1) x5 x6 x7 (Z_to_bv 64 V)
                                  (Z_to_bv 64 AddrA.d_dsl____str__6) (Z_to_bv 64 want) (Z_to_bv 64 got)
                                  (Z_to_bv 64 (if want =? got then AddrA.d_dsl____str__7 else AddrA.d_dsl____str__8))
                                  x15 x16 x17 (Z_to_bv 64 got) (Z_to_bv 64 want) x20 x28 x29 x30 x31)
                           F (Z_to_bv 64 AddrA.f_dsl_vnote) fc None m (seg_rom psegs)) ->
    ExecF.evtF psegs RNG Q (MS (lregs0 GP SPE S1 V FB x1 x5 x6 x7 (Z_to_bv 64 want) x11 x12 x13 x14 x15 x16 x17
                                  (Z_to_bv 64 got) x19 x20 x28 x29 x30 x31) F (Z_to_bv 64 A_TR_VDGR) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros WR GR K. unfold lregs0 in *. unfold A_TR_VDGR.
    zstep. zstep.
    destruct (Z.eqb_spec want got) as [E|N].
    - brF_f Br. clear Br. do 10 zstep. unfold A_TR_VCMP1 in K. exact K.
    - brF_t Br. clear Br. do 10 zstep. unfold A_TR_VCMP1 in K. exact K.
  Qed.
End TrV1.
