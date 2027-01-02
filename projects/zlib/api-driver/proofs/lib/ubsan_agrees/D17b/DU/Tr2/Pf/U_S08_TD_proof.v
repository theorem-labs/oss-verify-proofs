(*                          proof of the fixed statement D17b/DU/Tr2/Seg/U_S08_TD.v (md5                                 ) on the
   r2 UBSan pin             (        ), lps           Segment target_run+0x2afc -> target_run+0x2b4c (teardown: the kind loop
   k = 64..1 over the 16 slots, then the plain loop i = 0..15), 7 lemmas.
   ROUTE (        UBSan section: r2 UBSan has the plain shape): the 11-15 PLAIN proof D17b/DP/Sp/P_fr_td.v (frag_* lemmas) over
   D17b/DP/Sp/P_tr_TD.v (tr_* machine walks), the same steps with the r2 UBSan offsets, frame and registers:
     V = SPF+504, &V.h[0] = s6 = SPF+696 (P_VH_OFF), &V.h[16] = s9 = SPF+1080 (P_VH_END), s10 = 16, s11 = 1, frame 1312;
     i in s0 (x8), k in s1 (x9), &V.h[i] in s2 (x18).
   r2 UBSan code (objdump of the pin, symbol + offset; my                 ):
     +0x2afc li a0,64 | +0x2b00 li s0,0 ; mv s1,a0 ; mv s2,s6 | +0x2b0c lw a0,0(s2) ; bne a0,s1,+0x2b20 ; add a0,sp,504 ;
     mv a1,s0 ; jal dsl_hclear | +0x2b20 add s2,s2,24 ; addw s0,s0,1 ; bne s2,s9,+0x2b0c | +0x2b2c addw a0,s1,-1 ;
     bltu s11,s1,+0x2b00 ; li s0,0 | +0x2b38 add a0,sp,504 ; mv a1,s0 ; jal dsl_hclear | +0x2b44 addw s0,s0,1 ;
     bne s0,s10,+0x2b38 | +0x2b4c (E0a).
   dsl_hclear is OUT OF LINE (as in 11-15): its walk is the shared site P_dsl_hclear_seg_r2, DU twin (                  ;
                                         , from 11-15 D17b/DU/Sp/U_hclear.v l.48; proved: sites/du/P_dsl_hclear_seg_r2_proof.v),
   a Section hypothesis here.
   VERSION 2 (      ;            ,    ,      built against       alone, no local copies): the library half of the 11-15
   P_fr_td.v and the frame lemmas come from the BUILT DU twins in        D17b/DU/Tr2/Sp/P_fr_td (      's piece by             
   hs_rel_clear, vm_wf_hclr, pws_hclear, pws_length, minvK_reframe, minv_reframe_clear, Z_nat_N, pws_nthN, slot_facts, over AMP),
   P_fr_lib (DU twin of                ), P_fr_core (hs_rel_nth_error), U_hclear (hclear_list). So the Section hypotheses are
   EXACTLY the 11-15 proof's (RULING R1): AMP : arm_machP (graded D17b/DP/Sp/P_fr_td.v l.46), plus the site P_dsl_hclear_seg_r2
   (the 11-15 proof used the PROVED 11-15 walk P_hclear.P_dsl_hclear_seg through P_tr_TD.tr_TD_istep). Version 1 (        )
   carried AMP as six field laws and proved the frame lemmas locally (   ) because the DU twins were not built yet. *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DP.Sp Require Import PSpMD.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common Require Import DrvAgree.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts VmRep DriverD ArmSpec DslPrimD DslRunD DslZlibD SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require ExitKitU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import BudDef.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import PSpInv.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sp Require Import U_hclear P_fr_lib P_fr_core P_fr_td.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Sites Require Import P_dsl_hclear_seg_r2.   (*                  the DU twin *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import SegBase.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2.Seg Require Import U_S08_TD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlib.zt DslZlib.zobj).

(* ===================================================================== *)
(** * Part 1: the machine walks of the segment's own code (port of 11-15 D17b/DP/Sp/P_tr_TD.v)                          *)
(* ===================================================================== *)
Local Ltac unf := unfold plregs, P_FNV_BASIS, P_VH_OFF, P_VH_END, P_TD_HEAD, P_TD_OHEAD, P_TD_ISTEP, P_TD_ITAIL, P_TD_OTAIL,
                         P_TD2_STEP, P_TD2_TAIL, P_E0a in *.

(** ** loop heads / tails: register-only code (11-15 P_tr_TD.v l.23-93) *)
Lemma tr_TD_head : forall (Q : machine_state -> Prop) (SPF cfg cl : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 64) (Z_to_bv 64 64) x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 (SPF + P_VH_OFF)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_HEAD) fc None m (seg_rom psegs)).
Proof. intros. unf. zstep. zstep. zstep. zstep. assumption. Qed.

Lemma tr_TD_ohead : forall (Q : machine_state -> Prop) (SPF cfg cl k : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 (SPF + P_VH_OFF)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 k) x11 x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_OHEAD) fc None m (seg_rom psegs)).
Proof. intros. unf. zstep. zstep. zstep. assumption. Qed.

Lemma tr_TD_itail : forall (Q : machine_state -> Prop) (SPF cfg cl k i : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word),
  0 <= SPF -> SPF + P_TR_FRAME <= 2^64 -> 0 <= i < 16 ->
  (i + 1 < 16 -> evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (i + 1)) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17
                                         (Z_to_bv 64 (SPF + P_VH_OFF + 24 * (i + 1))) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs))) ->
  (i + 1 = 16 -> evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 16) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17
                                         (Z_to_bv 64 (SPF + P_VH_END)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_OTAIL) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17
                          (Z_to_bv 64 (SPF + P_VH_OFF + 24 * i)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_ITAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros SP0 SPB IR K1 K2. unfold P_TR_FRAME in SPB. unf.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - br_f Br. clear Br. replace (SPF + 696 + 24 * i + 24) with (SPF + 1080) by lia.
    match goal with |- context [Z_to_bv 64 (bv_swrap 32 (i + 1))] => rewrite (swrap32_id (i + 1)) by lia | _ => idtac end.
    replace (i + 1) with 16 by lia. apply K2. exact E16.
  - br_t Br. clear Br. replace (SPF + 696 + 24 * i + 24) with (SPF + 696 + 24 * (i + 1)) by lia.
    match goal with |- context [Z_to_bv 64 (bv_swrap 32 (i + 1))] => rewrite (swrap32_id (i + 1)) by lia | _ => idtac end.
    apply K1. lia.
Qed.

Lemma tr_TD_otail : forall (Q : machine_state -> Prop) (SPF cfg cl k : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
  1 <= k <= 64 ->
  (1 < k -> evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 k) (Z_to_bv 64 (k - 1)) x11 x12 x13 x14 x15 x16 x17 x18 x21
                                    (Z_to_bv 64 16) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD_OHEAD) fc None m (seg_rom psegs))) ->
  (k = 1 -> evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 0) (Z_to_bv 64 k) (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x21
                                    (Z_to_bv 64 16) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD2_STEP) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 x8 (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD_OTAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros KR K1 K2. unf.
  zstep. match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  replace (k + -1) with (k - 1) by lia || idtac.
  zstep. destruct (Z.eq_dec k 1) as [E1|N1].
  - br_f Br. clear Br. zstep. subst k. cbn. replace (1 - 1) with 0 by lia || idtac. apply K2. reflexivity.
  - br_t Br. clear Br. apply K1. lia.
Qed.

Lemma tr_TD2_tail : forall (Q : machine_state -> Prop) (SPF cfg cl i : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
  0 <= i < 16 ->
  (i + 1 < 16 -> evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 (i + 1)) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21
                                         (Z_to_bv 64 16) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_TD2_STEP) fc None m (seg_rom psegs))) ->
  (i + 1 = 16 -> evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 16) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21
                                         (Z_to_bv 64 16) x28 x29 x30 x31)
                         F (Z_to_bv 64 P_E0a) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                  F (Z_to_bv 64 P_TD2_TAIL) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros IR K1 K2. unf.
  zstep. match goal with |- context [Z_to_bv 64 (bv_swrap 32 ?e)] => rewrite (swrap32_id e) by lia | _ => idtac end.
  zstep. destruct (Z.eq_dec (i + 1) 16) as [E16|N16].
  - br_f Br. clear Br. rewrite E16. apply K2. exact E16.
  - br_t Br. clear Br. apply K1. lia.
Qed.

(* ===================================================================== *)
(** * Part 2: the five register-only fragments (port of 11-15 D17b/DP/Sp/P_fr_td.v l.51-85)                             *)
(* ===================================================================== *)
Lemma frag_TD_head_proof : frag_TD_head_stmtP.
Proof.
  unfold frag_TD_head_stmtP. intros. unfold lregsP, wz.
  eapply (tr_TD_head _ (ac_sp F) _ _ m FR fc). apply evt_done. reflexivity.
Qed.

Lemma frag_TD_ohead_proof : frag_TD_ohead_stmtP.
Proof.
  unfold frag_TD_ohead_stmtP. intros. unfold lregsP, wz.
  eapply (tr_TD_ohead _ (ac_sp F) _ _ k m FR fc). apply evt_done. reflexivity.
Qed.

Lemma frag_TD_itail_proof : frag_TD_itail_stmtP.
Proof.
  unfold frag_TD_itail_stmtP. intros F k i m x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 FR fc SP0 SPB IR. unfold lregsP, wz.
  eapply (tr_TD_itail _ (ac_sp F) _ _ k i m FR fc); [exact SP0| exact SPB| exact IR| |].
  - intros LT. apply evt_done. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
  - intros E16. apply evt_done. rewrite E16. replace (16 <? 16) with false by reflexivity. cbv beta iota.
    replace (ac_sp F + P_VH_OFF + 24 * 16) with (ac_sp F + P_VH_END) by (unfold P_VH_OFF, P_VH_END; lia). reflexivity.
Qed.

Lemma frag_TD_otail_proof : frag_TD_otail_stmtP.
Proof.
  unfold frag_TD_otail_stmtP. intros F k m x1 x5 x6 x7 x8 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc KR. unfold lregsP, wz.
  eapply (tr_TD_otail _ (ac_sp F) _ _ k m FR fc); [exact KR| |].
  - intros LT. apply evt_done. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
  - intros E1. apply evt_done. rewrite E1. replace (1 <? 1) with false by reflexivity. cbv beta iota.
    replace (1 - 1) with 0 by reflexivity. reflexivity.
Qed.

Lemma frag_TD2_tail_proof : frag_TD2_tail_stmtP.
Proof.
  unfold frag_TD2_tail_stmtP. intros F i m x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc IR. unfold lregsP, wz.
  eapply (tr_TD2_tail _ (ac_sp F) _ _ i m FR fc); [exact IR| |].
  - intros LT. apply evt_done. rewrite (proj2 (Z.ltb_lt _ _) LT). reflexivity.
  - intros E16. apply evt_done. rewrite E16. replace (16 <? 16) with false by reflexivity. cbv beta iota. reflexivity.
Qed.

(* ===================================================================== *)
(** * Part 3: the Section of the two body fragments (11-15 P_fr_td.v l.35-46: Section FrTd, Hypothesis AMP)              *)
(* ===================================================================== *)
Section FrTd.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  (** the 11-15 proof's Hypothesis (graded         D17b/DP/Sp/P_fr_td.v l.46; w2 copy l.44), carried to the r2 UBSan record
      D17b/DU/Tr2/ArmStmtP.arm_machP (RULING R1) *)
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  (** the shared site (                  ), proved in                                               the UBSan dsl_hclear walk
      (11-15 D17b/DU/Sp/U_hclear.v l.48; the 11-15 plain proof used the proved P_hclear.P_dsl_hclear_seg through P_tr_TD.v l.142 /
      l.182) *)
  Hypothesis P_dsl_hclear_seg_r2 : P_dsl_hclear_seg_r2_stmt.
  #[local] Abbreviation MINV := (MemInvP librep hp).

  (* ------------------------------------------------------------------ *)
  (** ** the two bodies' machine walks (port of 11-15 P_tr_TD.v l.96-192), over the site *)
  (* ------------------------------------------------------------------ *)
  (** the first loop's body for slot i: test kind == k, call dsl_hclear on a match *)
  Lemma tr_TD_istep : forall (Q : machine_state -> Prop) (SPF cfg cl k i : Z) (v : vmc) (kd p n : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> SPF mod 16 = 0 -> 1 <= k <= 64 -> 0 <= i < 16 ->
    VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
    (* exit A: no match, nothing happens *)
    (kd <> k -> forall y10 : word,
       evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) y10 x11 x12 x13 x14 x15 x16 x17
                               (Z_to_bv 64 (SPF + P_VH_OFF + 24 * i)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD_ITAIL) fc None m (seg_rom psegs))) ->
    (* exit B: match, a kind without destructor: slot cleared, back at target_run+0x2b20 *)
    (kd = k -> k <> 3 -> k <> 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + P_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + P_VH_OFF + 24 * i, SPF + P_VH_OFF + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 P_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13
                               x14 x15 x16 x17 (Z_to_bv 64 (SPF + P_VH_OFF + 24 * i)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD_ITAIL) fc None m' (seg_rom psegs))) ->
    (* exit C: match, K_DEF: at deflateEnd's entry, ra = target_run+0x2b20 *)
    (kd = k -> k = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + P_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + P_VH_OFF + 24 * i, SPF + P_VH_OFF + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 P_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13
                               x14 x15 x16 x17 (Z_to_bv 64 (SPF + P_VH_OFF + 24 * i)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (* exit D: match, K_INF *)
    (kd = k -> k = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + P_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + P_VH_OFF + 24 * i, SPF + P_VH_OFF + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 P_TD_ITAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) (Z_to_bv 64 p) y11 y12 y13
                               x14 x15 x16 x17 (Z_to_bv 64 (SPF + P_VH_OFF + 24 * i)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) (Z_to_bv 64 k) x10 x11 x12 x13 x14 x15 x16 x17
                            (Z_to_bv 64 (SPF + P_VH_OFF + 24 * i)) x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD_ISTEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB SP16 KR IR V WF MI NTH KA KB KC KD. unfold P_TR_FRAME, P_V_OFF in *. unf.
    pose proof (wf_h_len v WF) as HL. pose proof (wf_h v WF) as HWF.
    pose proof (proj1 (Forall_forall _ _) HWF _ (nth_error_In _ _ NTH)) as EWF. cbn in EWF. unfold zi31, zu64 in EWF.
    pose proof V as V0.
    apply (proj1 (VAT_hsplit psegs m (SPF + 504) v HL)) in V. destruct V as (VLO & VH & VHI).
    destruct (nth_error_split _ _ _ NTH) as (pre & post & EHS & LPRE). rewrite EHS in VH.
    apply (proj1 (hcells_split3 psegs m (SPF + 504 + 192) pre (kd, p, n) post)) in VH. destruct VH as (VH1 & VE & VH2).
    rewrite LPRE, Z2Nat.id in VE by lia. unfold hcell in VE.
    replace (SPF + 504 + 192 + 24 * i) with (SPF + 696 + 24 * i) in VE by lia.
    remember (SPF + 696 + 24 * i) as hA eqn:EhA.
    (* lw kind(i) ; bne kind,k -> target_run+0x2b20 *)
    zstep. rewrite (sx32_small kd) by lia. zstep.
    destruct (Z.eq_dec kd k) as [EK|NK].
    2:{ br_t Br. clear Br. apply (KA NK). }
    br_f Br. clear Br. subst kd.
    (* add a0 = &V ; mv a1 = i ; jal dsl_hclear *)
    zstep. zstep. zstep. clear VLO VH1 VE VH2 VHI.
    eapply (P_dsl_hclear_seg_r2 _ (SPF + 504) i v k p n m F fc); [exact V0| exact WF| lia| lia| unfold VSIZE; lia| exact MI| lia| exact NTH| | | |].
    - intros E0. exfalso. lia.
    - intros _ N3 N4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b20)))) with (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b20)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      eapply (KB eq_refl N3 N4); [exact V'| replace (SPF + 696 + 24 * i) with (SPF + 504 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E3 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA.
      eapply (KC eq_refl E3); [exact V'| replace (SPF + 696 + 24 * i) with (SPF + 504 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'. subst hA.
      eapply (KD eq_refl E4); [exact V'| replace (SPF + 696 + 24 * i) with (SPF + 504 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  Qed.

  (** the second loop's body: dsl_hclear(i) unconditionally *)
  Lemma tr_TD2_step : forall (Q : machine_state -> Prop) (SPF cfg cl i : Z) (v : vmc) (kd p n : Z) (m : word -> option byte)
      (F : bvmap 5 word) (fc : bv 32) (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 : word),
    AddrU.img_hi <= SPF -> SPF + P_TR_FRAME <= 2^64 -> SPF mod 16 = 0 -> 0 <= i < 16 ->
    VAT psegs m (SPF + P_V_OFF) v -> vmc_wf v -> mem_inv psegs m -> nth_error (mv_h v) (Z.to_nat i) = Some (kd, p, n) ->
    (kd = 0 -> forall y10 y11 y12 : word,
       evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 y10 y11 y12 x13 x14 x15 x16 x17 x18 x21
                               (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD2_TAIL) fc None m (seg_rom psegs))) ->
    (kd <> 0 -> kd <> 3 -> kd <> 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + P_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + P_VH_OFF + 24 * i, SPF + P_VH_OFF + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x21
                               (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_TD2_TAIL) fc None m' (seg_rom psegs))) ->
    (kd = 3 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + P_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + P_VH_OFF + 24 * i, SPF + P_VH_OFF + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x21
                               (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_DEFLATE_END) fc None m' (seg_rom psegs))) ->
    (kd = 4 -> forall (m' : word -> option byte) (y11 y12 y13 : word),
       VAT psegs m' (SPF + P_V_OFF) (set_h v (hclear_list (mv_h v) (Z.to_nat i))) ->
       munch [(SPF + P_VH_OFF + 24 * i, SPF + P_VH_OFF + 24 * i + 24)] m m' -> wmono psegs m m' -> mem_inv psegs m' ->
       evt psegs Q (MS (plregs SPF cfg cl (Z_to_bv 64 P_TD2_TAIL) x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 (Z_to_bv 64 p) y11 y12 y13 x14 x15 x16 x17 x18 x21
                               (Z_to_bv 64 16) x28 x29 x30 x31)
             F (Z_to_bv 64 P_INFLATE_END) fc None m' (seg_rom psegs))) ->
    evt psegs Q (MS (plregs SPF cfg cl x1 x3 x4 x5 x6 x7 (Z_to_bv 64 i) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 (Z_to_bv 64 16) x28 x29 x30 x31)
                    F (Z_to_bv 64 P_TD2_STEP) fc None m (seg_rom psegs)).
  Proof.
    intros until x31. intros SP0 SPB SP16 IR V WF MI NTH KA KB KC KD. unfold P_TR_FRAME, P_V_OFF in *. unf.
    (* add a0 = &V ; mv a1 = i ; jal dsl_hclear *)
    zstep. zstep. zstep.
    eapply (P_dsl_hclear_seg_r2 _ (SPF + 504) i v kd p n m F fc); [exact V| exact WF| lia| lia| unfold VSIZE; lia| exact MI| lia| exact NTH| | | |].
    - intros E0 y10 y11 y12.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44)))) with (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      apply (KA E0).
    - intros N0 N3 N4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'.
      replace (ret_pc (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44)))) with (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44)))
        by (symmetry; apply ret_pc_even; [lia| reflexivity]).
      eapply (KB N0 N3 N4); [exact V'| replace (SPF + 696 + 24 * i) with (SPF + 504 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E3 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'.
      eapply (KC E3); [exact V'| replace (SPF + 696 + 24 * i) with (SPF + 504 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
    - intros E4 m' y11 y12 y13 V' MU' WM' MI'. unfold VH_OFF in MU'.
      eapply (KD E4); [exact V'| replace (SPF + 696 + 24 * i) with (SPF + 504 + 192 + 24 * i) by lia; exact MU'| exact WM'| exact MI'].
  Qed.

  (* ------------------------------------------------------------------ *)
  (** ** the two body fragments (port of 11-15 P_fr_td.v l.266-516)  *)
  (* ------------------------------------------------------------------ *)
  Lemma frag_TD1_body_proof : frag_TD1_body_stmtP zkill_def zkill_inf librep hp.
  Proof.
    unfold frag_TD1_body_stmtP. intros F K d st m s sv k i x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x21 x28 x29 x30 x31 FR fc
      SP MI SPR DC DINV KR IR FRM.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM). pose proof (proj1 SP) as AOK.
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_VH_OFF, P_TD_ITAIL, P_TD2_TAIL in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    destruct (slot_facts _ _ _ _ _ _ _ AMP F d c m (pws c) LA LBL i REL WF LR IR) as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold lregsP, wz in *.
    (* the model's head: handle_at is pure *)
    unfold handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply implM_prefix.
    eapply (tr_TD_istep _ (ac_sp F) _ _ k i c kd p n m FR fc); [lia| unfold P_TR_FRAME; lia| exact A16| exact KR| exact IR| exact V| exact WFC| exact MEMI| exact NTH| | | |].
    - (* exit A: kind <> k, nothing happens *)
      intros NK y10. apply evt_done. rewrite (proj2 (Z.eqb_neq _ _) NK). apply implMD_ret. apply evt_done.
      exists x1, x5, x6, x7, y10, x11, x12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presP_refl|]. split; [exact DINV|].
      unfold td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_neq _ _) NK). reflexivity.
    - (* exit B: kind = k without destructor: slot cleared *)
      intros EK N3 N4 m' y11 y12 y13 V' MU WM MI'. unfold P_VH_OFF in *. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. rewrite <- EK. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. rewrite <- EK. apply (proj2 KI). exists z, st0. reflexivity. }
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MINV' : MINV F (hclr (Z.to_N i) d) st m').
      { eapply (minv_reframe_clear _ _ _ _ _ _ _ AMP F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact NLP| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clear _ _ _ _ _ _ _ AMP); [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply implMD_ret; apply evt_done.
      all: exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b20))), x5, x6, x7, (Z_to_bv 64 p), y11, y12, y13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [exact MINV'|].
      all: split; [eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]|].
      all: split; [eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia]|].
      all: split; [apply dinv_clear_slot; exact DINV|].
      all: unfold td1_rel; subst e0; rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK); unfold hclear_rel; right; split; [rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by the destructor premise *)
      intros EK E3 m' y11 y12 y13 V' MU WM MI'. unfold P_VH_OFF in *. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KD ltac:(unfold K_DEF; lia)) as (z & ds & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe _ _ _ _ _ _ _ AMP F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clear _ _ _ _ _ _ _ AMP); [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (am_kill_def _ _ _ _ _ _ _ AMP F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtP in KS.
      unfold plregs.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD_ITAIL, P_TD2_TAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF).
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2b20))) by lia.
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b20))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| unfold P_TR_FRAME; lia| unfold P_TR_FRAME; lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK). unfold hclear_rel. right. split; [rewrite <- EKD; lia| exact (proj1 KF)].
    - (* exit D: K_INF: inflateEnd *)
      intros EK E4 m' y11 y12 y13 V' MU WM MI'. unfold P_VH_OFF in *. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) EK).
      unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KI ltac:(unfold K_INF; lia)) as (z & st0 & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe _ _ _ _ _ _ _ AMP F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clear _ _ _ _ _ _ _ AMP); [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (am_kill_inf _ _ _ _ _ _ _ AMP F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtP in KS.
      unfold plregs.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD_ITAIL, P_TD2_TAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF).
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2b20))) by lia.
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b20))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| unfold P_TR_FRAME; lia| unfold P_TR_FRAME; lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold td1_rel. subst e0. rewrite <- EKD, (proj2 (Z.eqb_eq _ _) EK). unfold hclear_rel. right. split; [rewrite <- EKD; lia| exact (proj1 KF)].
  Qed.

  Lemma frag_TD2_body_proof : frag_TD2_body_stmtP zkill_def zkill_inf librep hp.
  Proof.
    unfold frag_TD2_body_stmtP. intros F K d st m s sv i x1 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x28 x29 x30 x31 FR fc
      SP MI SPR DC DINV IR FRM.
    pose proof DC as (DP & DCF & DR & DT & DSM).
    pose proof MI as MI0. destruct MI as (c & LA & LBL & errv & V & REL & WF & BANDA & CH & SC & HP & LR & ALLOCINJ & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & MEMI & ST & AUX).
    pose proof SP as ((A16 & CE & ALO & AAB & AB47 & INB) & SC1 & SC2 & SC3 & SC4 & FB1 & FB2 & KRR & KSM). pose proof (proj1 SP) as AOK.
    pose proof ATOP_lo as AL. unfold P_TR_FRAME, ARM_STACK_P, P_V_OFF, P_VH_OFF, P_TD_ITAIL, P_TD2_TAIL in *.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as (R1 & R2 & R3 & R4 & R5).
    assert (WFC : vmc_wf c).
    { eapply (vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF); unfold zlength in *; try lia.
      all: try (eapply (arena_head_range st); [exact CH| exact HP| intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb]).
      all: exact (proj1 (VAT_lengths _ _ _ V)). }
    destruct (slot_facts _ _ _ _ _ _ _ AMP F d c m (pws c) LA LBL i REL WF LR IR) as (kd & p & n & NTH & EKD & HPP & PR & EN & KD & KI & K0 & KDR).
    set (e0 := nthN (Z.to_N i) (d_h d) h_empty) in *.
    unfold lregsP, wz in *.
    (* the model: dsl_hclear's head is the pure handle_at *)
    unfold dsl_hclear, handle_at. apply implMD_pure_bind. cbn [fst snd]. fold e0. rewrite <- EKD.
    apply implM_prefix.
    eapply (tr_TD2_step _ (ac_sp F) _ _ i c kd p n m FR fc); [lia| unfold P_TR_FRAME; lia| exact A16| exact IR| exact V| exact WFC| exact MEMI| exact NTH| | | |].
    - (* exit A: empty slot, nothing happens *)
      intros K00 y10 y11 y12. apply evt_done. rewrite (proj2 (Z.eqb_eq _ _) K00). apply implMD_ret. apply evt_done.
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44))), x5, x6, x7, y10, y11, y12, x13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m.
      split; [reflexivity|]. split; [exact FRM|]. split; [exact MI0|]. split; [exact SPR|]. split; [apply presP_refl|]. split; [exact DINV|].
      unfold hclear_rel. left. split; [| reflexivity].
      pose proof (proj1 (Forall_forall _ _) (di_h0 _ DINV) e0 ltac:(subst e0; rewrite nthN_nth; apply nth_In; pose proof (vw_h_len _ WF); rewrite Z_nat_N by lia; lia)) as H00.
      apply H00. subst e0. rewrite <- EKD. exact K00.
    - (* exit B: a kind without destructor: slot cleared *)
      intros N0 N3 N4 m' y11 y12 y13 V' MU WM MI'. unfold P_VH_OFF in *. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) N0). apply implMD_modify_bind. unfold z_killD.
      assert (NLP : lib_payload (h_p e0) = false).
      { destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try reflexivity; exfalso.
        - apply N3. apply (proj2 KD). exists z, ds. reflexivity.
        - apply N4. apply (proj2 KI). exists z, st0. reflexivity. }
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MINV' : MINV F (hclr (Z.to_N i) d) st m').
      { eapply (minv_reframe_clear _ _ _ _ _ _ _ AMP F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact NLP| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clear _ _ _ _ _ _ _ AMP); [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      destruct (h_p e0) as [[bs|bs|z ds|z st0]|] eqn:EP; try discriminate NLP.
      all: apply implMD_ret; apply evt_done.
      all: exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44))), x5, x6, x7, (Z_to_bv 64 p), y11, y12, y13, x14, x15, x16, x17, x28, x29, x30, x31, FR, fc, m'.
      all: split; [reflexivity|]; split; [exact FRM|]; split; [exact MINV'|].
      all: split; [eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]|].
      all: split; [eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia]|].
      all: split; [apply dinv_clear_slot; exact DINV|].
      all: unfold hclear_rel; right; split; [subst e0; rewrite <- EKD; lia| constructor; [reflexivity| apply incl_refl]].
    - (* exit C: K_DEF: deflateEnd by the destructor premise *)
      intros E3 m' y11 y12 y13 V' MU WM MI'. unfold P_VH_OFF in *. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KD ltac:(unfold K_DEF; lia)) as (z & ds & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe _ _ _ _ _ _ _ AMP F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clear _ _ _ _ _ _ _ AMP); [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (am_kill_def _ _ _ _ _ _ _ AMP F d (Z.to_N i) z ds p EP) as KS. unfold kill_stmtP in KS.
      unfold plregs.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD_ITAIL, P_TD2_TAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF).
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2b44))) by lia.
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| unfold P_TR_FRAME; lia| unfold P_TR_FRAME; lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| exact (proj1 KF)].
    - (* exit D: K_INF: inflateEnd *)
      intros E4 m' y11 y12 y13 V' MU WM MI'. unfold P_VH_OFF in *. apply evt_done.
      rewrite (proj2 (Z.eqb_neq kd 0) ltac:(lia)). apply implMD_modify_bind. unfold z_killD.
      destruct (proj1 KI ltac:(unfold K_INF; lia)) as (z & st0 & EP). rewrite EP. rewrite EP in HPP.
      assert (ST' : stk psegs m' (ac_lo F) (ac_sp F)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      assert (MK : MemInvPKc librep hp F (Z.to_N i) p d st m' (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL).
      { rewrite <- (pws_nthN c i kd p n ltac:(lia) NTH). eapply (minvK_reframe _ _ _ _ _ _ _ AMP F d (Z.to_N i) st m m' _ c (set_h c (hclear_list (mv_h c) (Z.to_nat i))) LA LBL errv);
          try first [exact V| exact REL| exact WF| exact CH| exact SC| exact HP| exact LR| exact ALLOCINJ| exact SO| exact PAY| exact CFG| exact IB1| exact IB2| exact IB3
                    | exact ERR| exact UP| exact UR| exact AUX| exact AOK| exact MU| exact WM| exact MI'| exact V'| exact ST'| reflexivity].
        all: try (eapply spriv_band; eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]).
        all: try (rewrite DCF; unfold zlength in *; lia). all: try (eapply arena_chain_blocks_of; exact CH). all: try (unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia).
        unfold hclr. pose proof REL as RR. unfold vm_rel in RR |- *. dvcbn_in RR. dvcbn.
          repeat match type of RR with _ /\ _ => destruct RR as [? RR] end.
          repeat (split; [first [assumption| reflexivity]|]); try (split; [| split; [assumption| assumption]]).
          rewrite set_nthN_set_nth, Z_nat_N by lia. apply (hs_rel_clear _ _ _ _ _ _ _ AMP); [assumption|]. pose proof (wf_h_len _ WFC) as HL16. unfold NHANDLES in HL16. lia.
        all: pose proof (wf_h_len _ WFC) as HL16; unfold NHANDLES in HL16.
        all: try (rewrite set_nthN_set_nth, Z_nat_N by lia; apply pws_hclear; lia).
        all: try (rewrite Z_nat_N by lia; lia). }
      pose proof (am_kill_inf _ _ _ _ _ _ _ AMP F d (Z.to_N i) z st0 p EP) as KS. unfold kill_stmtP in KS.
      unfold plregs.
      eapply implMD_mono.
      { eapply (KS st); [exact AOK| exact MK| exact DINV| rewrite unsigned_lit by lia; unfold ARM_STACK_P, KILL_STACK_P; lia| rewrite unsigned_lit by lia; exact A16
                         | reflexivity| reflexivity| unfold P_TD_ITAIL, P_TD2_TAIL; rewrite unsigned_lit by lia; reflexivity| reflexivity| exact FRM]. }
      cbv beta. intros [[] d'] st' ms' PO. unfold kill_postP in PO. cbn [snd] in PO.
      destruct PO as (t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & FR' & fc' & m'' & -> & FRM' & MI2 & PR2 & PA2 & STK2 & DINV' & KF).
      rewrite (ret_pc_even (addr! (AddrU.f_target_run + 0x2b44))) by lia.
      exists (Z_to_bv 64 (addr! (AddrU.f_target_run + 0x2b44))), t0, t1, t2, a0, a1, a2, a3, a4, a5, a6, a7, t3, t4, t5, t6, FR', fc', m''.
      split; [reflexivity|]. split; [exact FRM'|]. split; [eexists; exact MI2|].
      split. { eapply spriv_presP_none; [| exact PR2| unfold P_TR_FRAME; lia| unfold P_TR_FRAME; lia].
               eapply spriv_frame; [exact SPR| exact MU| exact WM| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia| unfold P_V_OFF, P_LOCALS_OFF, P_TR_FRAME; cbn; lia]. }
      split. { eapply presP_trans; [| apply presP_none_winF; exact PR2].
               eapply (presP_of_munch F st (LA ++ LBL)); [exact HP| lia| exact MU| exact WM| unfold wbelow, P_TR_FRAME, P_LOCALS_OFF; repeat constructor; cbn; lia]. }
      split; [exact DINV'|].
      unfold hclear_rel. right. split; [subst e0; rewrite <- EKD; lia| exact (proj1 KF)].
  Qed.
End FrTd.

(* ===================================================================== *)
(** * Part 4: the segment, all seven statements (the top lemma)                                                            *)
(* ===================================================================== *)
Section Top.
  Context {rc : runConstT}.
  Variable zstepD : N -> MD PState bptr DslZlib.zt DslZlib.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlib.zt DslZlib.zobj unit.
  Variable zser_def : DslZlib.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : DslZlib.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable librep : (word -> option byte) -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlib.zobj -> Z -> Prop.
  Hypothesis AMP : arm_machP zstepD zkill_def zkill_inf zser_def zser_inf librep hp.
  Hypothesis P_dsl_hclear_seg_r2 : P_dsl_hclear_seg_r2_stmt.

  Theorem U_S08_TD_proof :
    frag_TD_head_stmtP /\ frag_TD_ohead_stmtP /\ frag_TD1_body_stmtP zkill_def zkill_inf librep hp /\ frag_TD_itail_stmtP
    /\ frag_TD_otail_stmtP /\ frag_TD2_body_stmtP zkill_def zkill_inf librep hp /\ frag_TD2_tail_stmtP.
  Proof.
    split; [exact frag_TD_head_proof|]. split; [exact frag_TD_ohead_proof|].
    split; [eapply frag_TD1_body_proof; eassumption|].
    split; [exact frag_TD_itail_proof|]. split; [exact frag_TD_otail_proof|].
    split; [eapply frag_TD2_body_proof; eassumption|].
    exact frag_TD2_tail_proof.
  Qed.
End Top.
(* Print Assumptions U_S08_TD_proof: in my check text Chk_U_S08_TD.v, kept out of this file (RULING    's 2 s sentence gate). *)
