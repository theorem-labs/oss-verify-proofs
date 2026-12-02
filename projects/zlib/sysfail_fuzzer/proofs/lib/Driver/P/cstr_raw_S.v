(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.    
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition P_CSTR_S : Z := AddrPS.f_dsl_cstr.
Definition P_CS_RET_TAKE_S : Z := (addr! (AddrPS.f_dsl_cstr + 0x20)).      
Definition P_CS_RET_ZALLOC_S : Z := (addr! (AddrPS.f_dsl_cstr + 0x44)).    

 
Lemma cs_len_recastS : forall m A (a b : list byte) rest, rw_cells psegsS m A (CB 8 a :: CB 8 b :: rest) ->
  rw_cells psegsS m A (CB 8 a :: C8 (Z_to_bv 64 (zjunk b)) :: rest).
Proof.
  intros m A a b rest [[Hwf Hb] Hw]. cbn [cells_wf cell_wf] in Hwf. destruct Hwf as (La & Lb & Hr).
  split; [split|].
  - cbn [cells_wf cell_wf]. tauto.
  - pose proof (junk8_C8 b Lb) as J. cbn [cells_bytes cbytes] in J, Hb |- *. rewrite app_nil_r in J. rewrite J. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Section CStrS.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^64.

   
  Definition cs_frameS (m : word -> option byte) (j : list byte) (len : word) : Prop :=
    rw_cells psegsS m (sp + -48) [CB 8 j; C8 len; C8 x18; C8 x9; C8 x8; C8 x1].

   
  Lemma csS_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegsS m lo sp -> mem_inv psegsS m ->
    (forall (m' : word -> option byte) (j : list byte) (lw : word),
       munch [(sp - 48, sp)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo (sp + -48) ->
       cs_frameS m' j lw ->
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_CS_RET_TAKE_S) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 vA)
                  (Z_to_bv 64 vA) x11 (Z_to_bv 64 (sp + -40)) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrPS.f_dsl_take) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_CSTR_S) fc None m (seg_rom psegsS)).
  Proof.
    intros Q m x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI K. unfold zu64 in HvA.
    unfold P_CSTR_S, P_CS_RET_TAKE_S, cs_frameS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. carve_frame 48%nat ST.
    eapply (rw_cells_split_CB psegsS _ _ [] 48 junk [] [8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    name_mem m1.
    lazymatch goal with H : rw_cells psegsS m1 (sp + -48) (CB 8 ?a :: CB 8 ?b :: ?rest) |- _ =>
      pose proof (cs_len_recastS m1 (sp + -48) a b rest H) as FRc end.
    eapply K; eassumption.
  Qed.

  

  Lemma csS_mid : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y8 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 : word),
    0 <= len < 65536 -> cs_frameS m j (Z_to_bv 64 len) ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_CS_RET_ZALLOC_S) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 len) (Z_to_bv 64 vA)
               (Z_to_bv 64 vA) (Z_to_bv 64 (len + 1)) y12 y13 y14 y15 x16 x17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrPS.f_dsl_zalloc) fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 (Z_to_bv 64 vA) pw y11 y12 y13 y14 y15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 P_CS_RET_TAKE_S)) fc None m (seg_rom psegsS)).
  Proof.
    intros Q m j len pw y1 y8 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 LR FR K. unfold zu64 in HvA.
    unfold P_CS_RET_TAKE_S, P_CS_RET_ZALLOC_S, cs_frameS in *.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_cstr + 0x20)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_cstr + 0x20))) by (apply bv_eq; vm_compute; reflexivity).
     
    zstep. zstep. zstep.
    br_t_by B0 ltac:(rewrite Z.shiftr_div_pow2 in B0 by lia; rewrite Z.div_small in B0 by lia; lia). try clear B0.
     
    zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma csS_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegsS m lo (sp + -48) -> cs_frameS m j (Z_to_bv 64 len) -> mem_inv psegsS m ->
    (forall (m' : word -> option byte), m' = m -> stk psegsS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 len) (Z_to_bv 64 vA) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_CS_RET_ZALLOC_S)) fc None m (seg_rom psegsS)).
  Proof.
    intros Q m j len pw y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K. unfold zu64 in HvA.
    unfold P_CS_RET_ZALLOC_S, cs_frameS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_cstr + 0x44)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_cstr + 0x44))) by (apply bv_eq; vm_compute; reflexivity).
     
    zstep. br_t B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. eapply K; [reflexivity| exact ST].
  Qed.

  

  Lemma csS_copy : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len p q : Z) (src junk : list byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegsS m lo (sp + -48) -> cs_frameS m j (Z_to_bv 64 len) -> mem_inv psegsS m ->
    0 < q -> q + len < 2^64 -> 0 <= len < 65536 -> length src = Z.to_nat len -> rw_cells psegsS m q [CB (Z.to_nat len) junk] ->
    (0 < len -> zu64 p /\ p + len <= 2^64 /\ bytes_at psegsS m p src /\ (p + len <= q \/ q + len <= p)) ->
    (q + len <= lo \/ sp <= q) ->
    (forall (m' : word -> option byte) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(q, q + len)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
       rw_cells psegsS m' q [CB (Z.to_nat len) src] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 q) z11 z12 z13 z14 z15 z16 z17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
              F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 len) (Z_to_bv 64 vA) (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_CS_RET_ZALLOC_S)) fc None m (seg_rom psegsS)).
  Proof.
    intros Q m j len p q src junk y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI Hq QB LR LEN DST SRCF APART K.
    unfold zu64 in HvA. unfold P_CS_RET_ZALLOC_S, cs_frameS in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrPS.f_dsl_cstr + 0x44)))) with (Z_to_bv 64 (addr! (AddrPS.f_dsl_cstr + 0x44))) by (apply bv_eq; vm_compute; reflexivity).
     
    zstep. try (br_f B0; try clear B0).
    zstep. destruct (Z.eq_dec len 0) as [L0|L1].
    - subst len. try (br_t B1; try clear B1).
      assert (Es : src = []) by (destruct src; [reflexivity| cbn in LEN; lia]). subst src.
      zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. eapply K; [apply munch_refl| apply wmono_refl| exact MI| exact ST|].
      destruct junk; [exact DST| cbn in DST; destruct DST as [[[W _] _] _]; cbn in W; lia].
    - destruct (SRCF ltac:(lia)) as (HP & PB & SRC & SEP). unfold zu64 in HP.
      pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
      try (br_f B1; try clear B1).
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      eapply evt_cut.
      { eapply (memcpy_spec x1 (Z_to_bv 64 sp) x3 x4 _ _ _ x8 x9
                  (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 len) _ _ _ _ _
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ F fc m src junk);
          rewrite ?unsigned_lit by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
      cbv beta. intros ms' PO. unfold memcpy_post in PO.
      destruct PO as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI' & DST' & SRC').
      rewrite ?unsigned_lit in MU by lia. rewrite ?unsigned_lit in DST' by lia.
      apply evt_done. eapply K; [exact MU| exact WM| exact MI'| | exact DST'].
      eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia].
  Qed.
End CStrS.
