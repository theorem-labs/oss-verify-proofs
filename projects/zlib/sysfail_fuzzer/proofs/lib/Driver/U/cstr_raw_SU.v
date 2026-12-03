(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg F_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition SU_CS : Z := AddrUS.f_dsl_cstr.
Definition SU_CS_RET_TAKE : Z := (addr! (AddrUS.f_dsl_cstr + 0x24)).      
Definition SU_CS_RET_ZALLOC : Z := (addr! (AddrUS.f_dsl_cstr + 0x40)).    
Definition SU_CS_RET_MEMCPY : Z := (addr! (AddrUS.f_dsl_cstr + 0x5c)).    

Section CStrSU.
  Variables (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
            (F : bvmap 5 word) (fc : bv 32) (sp vA lo : Z).
  Hypothesis HvA : zu64 vA.
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^64.

   
  Definition cs_frameSU (m : word -> option byte) (j : list byte) (len : word) : Prop :=
    rw_cells psegsUS m (sp + -48) [CB 8 j; C8 len; C8 x18; C8 x9; C8 x8; C8 x1].

   
  Lemma csSU_enter : forall (Q : machine_state -> Prop) (m : word -> option byte)
      (x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word),
    stk psegsUS m lo sp -> mem_inv psegsUS m ->
    (forall (m' : word -> option byte) (j : list byte),
       munch [(sp - 48, sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (sp + -48) ->
       cs_frameSU m' j (Z_to_bv 64 0) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 SU_CS_RET_TAKE) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9
                  (Z_to_bv 64 vA) x11 (Z_to_bv 64 (sp + -40)) x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 AddrUS.f_dsl_take) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 vA) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU_CS) fc None m (seg_rom psegsUS)).
  Proof using x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA lo HvA LO SPH.
    intros Q m x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 ST MI K. unfold zu64 in HvA.
    unfold SU_CS, SU_CS_RET_TAKE, cs_frameSU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 48, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 48%nat ST.
    eapply (rw_cells_split_CB psegsUS _ _ [] 48 junk [] [8;8;8;8;8;8]%nat) in FR; [| reflexivity]. cbn [mk_CB_cells app] in FR.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; eassumption.
  Qed.

  

  Lemma csSU_mid : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 : word),
    0 <= len < 65536 -> cs_frameSU m j (Z_to_bv 64 len) ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 SU_CS_RET_ZALLOC) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) (Z_to_bv 64 len)
               (Z_to_bv 64 vA) (Z_to_bv 64 (len + 1)) y12 y13 y14 y15 x16 x17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 AddrUS.f_dsl_zalloc) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 vA) x9 pw y11 y12 y13 y14 y15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 SU_CS_RET_TAKE)) fc None m (seg_rom psegsUS)).
  Proof using x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA lo HvA LO SPH.
    intros Q m j len pw y1 y11 y12 y13 y14 y15 x16 x17 x28 x29 x30 x31 LR FR K. unfold zu64 in HvA.
    unfold SU_CS_RET_TAKE, SU_CS_RET_ZALLOC, cs_frameSU in *.
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x24)))) with (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x24))) by (apply bv_eq; vm_compute; reflexivity).
     
    zstep. zstep. zstep.
    br_f_by B0 ltac:(rewrite Z.shiftr_div_pow2 in B0 by lia; rewrite Z.div_small in B0 by lia; lia). try clear B0.
     
    zstep. zstep. zstep. zstep. exact K.
  Qed.

   
  Lemma csSU_null : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len : Z) (pw : word)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegsUS m lo (sp + -48) -> cs_frameSU m j (Z_to_bv 64 len) -> mem_inv psegsUS m ->
    (forall (m' : word -> option byte), m' = m -> stk psegsUS m' lo sp ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
              F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               pw x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 SU_CS_RET_ZALLOC)) fc None m (seg_rom psegsUS)).
  Proof using x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA lo HvA LO SPH.
    intros Q m j len pw y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI K. unfold zu64 in HvA.
    unfold SU_CS_RET_ZALLOC, cs_frameSU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x40)))) with (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x40))) by (apply bv_eq; vm_compute; reflexivity).
     
    zstep. br_t B0. try clear B0.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evt_done. eapply K; [reflexivity| exact ST].
  Qed.

  

  Lemma csSU_copy : forall (Q : machine_state -> Prop) (m : word -> option byte) (j : list byte) (len p q : Z) (src junk : list byte)
      (y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
    stk psegsUS m lo (sp + -48) -> cs_frameSU m j (Z_to_bv 64 len) -> mem_inv psegsUS m ->
    0 < q -> q + len < 2^64 -> 0 <= len < 65536 -> length src = Z.to_nat len -> rw_cells psegsUS m q [CB (Z.to_nat len) junk] ->
    (0 < len -> zu64 p /\ p + len <= 2^64 /\ bytes_at psegsUS m p src /\ (p + len <= q \/ q + len <= p)) ->
    (q + len <= lo \/ sp <= q) ->
    (forall (m' : word -> option byte) (z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 : word),
       munch [(q, q + len)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' q [CB (Z.to_nat len) src] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 z5 z6 z7 x8 x9 (Z_to_bv 64 q) z11 z12 z13 z14 z15 z16 z17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 z28 z29 z30 z31)
              F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 y5 y6 y7 (Z_to_bv 64 vA) (Z_to_bv 64 len) (Z_to_bv 64 q) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 SU_CS_RET_ZALLOC)) fc None m (seg_rom psegsUS)).
  Proof using x1 x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc sp vA lo HvA LO SPH.
    intros Q m j len p q src junk y1 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 ST FR MI Hq QB LR LEN DST SRCF APART K.
    unfold zu64 in HvA. unfold SU_CS_RET_ZALLOC, cs_frameSU in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x40)))) with (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x40))) by (apply bv_eq; vm_compute; reflexivity).
     
    zstep. try (br_f B0; try clear B0).
    zstep. zstep. destruct (Z.eq_dec len 0) as [L0|L1].
    - subst len. try (br_t B1; try clear B1).
      assert (Es : src = []) by (destruct src; [reflexivity| cbn in LEN; lia]). subst src.
       
      zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. eapply K; [apply munch_refl| apply wmono_refl| exact MI| exact ST|].
      destruct junk; [exact DST| cbn in DST; destruct DST as [[[W _] _] _]; cbn in W; lia].
    - destruct (SRCF ltac:(lia)) as (HP & PB & SRC & SEP). unfold zu64 in HP.
      pose proof (bytes_at_bound _ _ _ _ SRC) as SB.
      try (br_f B1; try clear B1).
       
      zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (memcpy_spec (Z_to_bv 64 SU_CS_RET_MEMCPY) (Z_to_bv 64 (sp + -48)) x3 x4 _ _ _ (Z_to_bv 64 q) (Z_to_bv 64 len)
                  (Z_to_bv 64 q) (Z_to_bv 64 p) (Z_to_bv 64 len) _ _ _ _ _
                  (Z_to_bv 64 p) x19 x20 x21 x22 x23 x24 x25 x26 x27 _ _ _ _ F fc m src junk);
          rewrite ?unsigned_lit by lia; [exact SRC| exact LEN| exact DST| exact SEP| exact MI]. }
      cbv beta. intros ms' PO. unfold memcpy_post in PO.
      destruct PO as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MU & WM & MI' & DST' & SRC').
      rewrite ?unsigned_lit in MU by lia. rewrite ?unsigned_lit in DST' by lia.
      assert (FR' : rw_cells psegsUS m' (sp + -48) [CB 8 j; C8 (Z_to_bv 64 len); C8 x18; C8 x9; C8 x8; C8 x1])
        by (eapply rw_cells_transport; [exact FR| exact MU| exact WM| cbn; lia]).
      assert (ST' : stk psegsUS m' lo (sp + -48)) by (eapply stk_transport_disjoint; [exact ST| exact MU| exact WM| cbn; lia]).
      clear FR ST SRC MI. rename FR' into FR. rename ST' into ST.
      unfold SU_CS_RET_MEMCPY. replace (ret_pc (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x5c)))) with (Z_to_bv 64 (addr! (AddrUS.f_dsl_cstr + 0x5c)))
        by (apply bv_eq; vm_compute; reflexivity).
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
      apply evt_done. eapply K; [exact MU| exact WM| exact MI'| exact ST| exact DST'].
  Qed.
End CStrSU.
