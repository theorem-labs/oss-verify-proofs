(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg DPSImgFacts SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_u16_u64 P_aflag TakeModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import P_take_S.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

 
Local Lemma take_w_range : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= take_w v payload cap /\ u16_pc v payload + take_w v payload cap <= mv_frame_end v /\ take_w v payload cap <= cap.
Proof.
  intros v payload cap Hc LE. pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R B].
  unfold take_w, u16_val, u16_pc in *. pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)).
  destruct (Z.ltb_spec (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) (mv_frame_end v)); lia.
Qed.

 
Local Lemma v_remuw_small' : forall x y, 0 <= x < 2^31 -> 0 < y < 2^31 -> v_remuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ Z.of_N 64) with (2^64).
  rewrite !(Z.mod_small y) by lia. rewrite !(Z.mod_small x) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)). rewrite swrap32_id by lia. reflexivity.
Qed.

 
Local Lemma opnd_of_u8_pre' : forall vA v P, u8_pre vA v P -> opnd_pre vA v P.
Proof. intros vA v P (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9). split; [exact A1|]. unfold VSIZE in *. repeat split; try assumption; lia. Qed.

Theorem P_dsl_take_S : P_dsl_take_S_stmt.
Proof.
  unfold P_dsl_take_S_stmt. intros until x31. intros V PB MI PRE CAP OC OAL OSV OSS OSP ST LO SP8 SEPV SEPP.
  pose proof PRE as (WF & AL & VP & VB & PL & PCFE & FEPL & PP & SEP). unfold VSIZE in *.
  pose proof (wf_h_len v WF) as HL. pose proof (wf_pc v WF) as Rpc. pose proof (wf_prog_len v WF) as Rpl. pose proof (wf_prog v WF) as Rpg.
  pose proof (wf_frame_end v WF) as Rfe. unfold zu64 in Rpc, Rpl, Rpg, Rfe.
  pose proof (bytes_at_bound _ _ _ _ PB) as PBB. pose proof (rw_cells_bound _ _ _ _ OC) as OB. cbn [cells_size csize Nat.add] in OB.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
  pose proof (munch_refl [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  vat_open V.
  unfold S_DSL_TAKE.
   
  zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. zstep.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => assert (V1 : VAT psegsS mx vA v) by (vat_close; exact V) end. clear V.
  lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) => set (mq := mx) in * end.
  assert (PB1 : u8ro psegsS mq (mv_prog v) payload) by (match goal with H : u8ro psegsS mq _ payload |- _ => exact H end).
  assert (MI1 : mem_inv psegsS mq) by (match goal with H : mem_inv psegsS mq |- _ => exact H end).
  eapply evt_cut; [eapply (P_dsl_u16_spec vA v payload mq); [exact V1| exact PB1| exact MI1| exact (opnd_of_u8_pre' _ _ _ PRE)]|].
  cbv beta. intros ms1 (u11 & u12 & u13 & u14 & m2 & -> & MU2 & WM2 & MI2 & V2 & PB2).
  rewrite (ret_pc_even (addr! (AddrPS.f_dsl_take + 0x24))) by (cbn; lia).
  change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_pc v payload) in V2.
  change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_val v payload).
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) PCFE) as [U16R PC1R].
  change (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_val v payload) in U16R.
  change (snd (u16_fun (mv_frame_end v) payload (mv_pc v))) with (u16_pc v payload) in PC1R.
  pose proof (take_w_range v payload cap ltac:(lia) PCFE) as (TW0 & TW1 & TW2).
   
  lazymatch goal with H : rw_cells psegsS mq (sp + -32) ?cs |- _ =>
    assert (FR2 : rw_cells psegsS m2 (sp + -32) cs) by (eapply rw_cells_transport; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
  lazymatch goal with H : rw_cells psegsS mq OA _ |- _ =>
    assert (OC2 : rw_cells psegsS m2 OA [C8 junk]) by (eapply rw_cells_transport; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
  lazymatch goal with H : stk psegsS mq lo (sp + -32) |- _ =>
    assert (ST2 : stk psegsS m2 lo (sp + -32)) by (eapply stk_transport_disjoint; [exact H| exact MU2| exact WM2| cbn; lia]); clear H end.
  assert (MUa : munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m m2).
  { eapply munch_trans; [match goal with H : munch _ m mq |- _ => exact H end|]. eapply munch_weaken; [| exact MU2]. unfold sub_fp; cbn [outside]; intros; lia. }
  assert (WMa : wmono psegsS m m2) by (eapply wmono_trans; [match goal with H : wmono psegsS m mq |- _ => exact H end| exact WM2]).
  clear MU2 WM2.
  vat_open V2.
   
  zstep. zstep. zstep.
   
  assert (J : forall (mj : word -> option byte) (y11 y12 y13 y14 y18 : word),
    VAT psegsS mj vA (take_vmc v payload cap) -> u8ro psegsS mj (mv_prog v) payload -> mem_inv psegsS mj ->
    rw_cells psegsS mj (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegsS mj OA [C8 junk] -> stk psegsS mj lo (sp + -32) ->
    munch [(vA + 16, vA + 24); (OA, OA + 8); (sp - 32, sp)] m mj -> wmono psegsS m mj ->
    y11 = Z_to_bv 64 (take_w v payload cap) ->
    evt psegsS (P_dsl_take_S_post x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
      (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_take + 0x24))) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 OA) (Z_to_bv 64 vA)
               (Z_to_bv 64 (take_ptrS v payload)) y11 y12 y13 y14 x15 x16 x17 y18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 (addr! (AddrPS.f_dsl_take + 0x64))) fc None mj (seg_rom psegsS))).
  { intros mj y11 y12 y13 y14 y18 Vj PBj MIj FRj OCj STj MUj WMj E11. subst y11.
    vat_open Vj.
    destruct OSV as [D1|D1]; destruct OSS as [D2|D2]; destruct OSP as [D3|D3].
     
    1: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    2: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    3: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    4: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    5: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    6: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    7: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    8: (zstep; zstep; zstep; zstep; zstep; zstep; release_frame FRj STj sp; zstep).
    all: apply evt_done; unfold P_dsl_take_S_post; do 6 eexists.
    all: split; [reflexivity|].
    all: split; [eassumption|]; split; [eassumption|]; split; [eassumption|]; split; [vat_close; eassumption|];
         split; [eassumption|]; split; eassumption. }
  destruct (Z.ltb_spec (u16_pc v payload) (mv_frame_end v)) as [LT|GE].
  - br_f B. clear B.
     
    zstep. zstep.
    rewrite v_remuw_small' by lia.
    set (n := u16_val v payload mod (cap + 1)).
    pose proof (Z.mod_pos_bound (u16_val v payload) (cap + 1) ltac:(lia)) as NR. fold n in NR.
    assert (TWE : take_w v payload cap = Z.min n (mv_frame_end v - u16_pc v payload))
      by (unfold take_w; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
    assert (TPE : take_ptrS v payload = mv_prog v + u16_pc v payload)
      by (unfold take_ptrS; rewrite (proj2 (Z.ltb_lt _ _) LT); reflexivity).
     
    zstep. zstep.
     
    assert (J2 : forall y11 : word, y11 = Z_to_bv 64 (take_w v payload cap) ->
      evt psegsS (P_dsl_take_S_post x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc x1 sp vA OA v payload cap lo m)
        (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_dsl_take + 0x24))) (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 OA) (Z_to_bv 64 vA)
                 (Z_to_bv 64 n) y11 (Z_to_bv 64 (u16_pc v payload)) u13 u14 x15 x16 x17
                 (Z_to_bv 64 (cap + 1)) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 (addr! (AddrPS.f_dsl_take + 0x44))) fc None m2 (seg_rom psegsS))).
    { intros y11 E11. subst y11.
      destruct OSV as [D1|D1].
       
      all: zstep; zstep; zstep; zstep; zstep.
      all: rewrite <- TPE.
      all: eapply (J _ _ _ _ _ _); [unfold take_vmc; replace (u16_pc v payload + take_w v payload cap) with (take_w v payload cap + u16_pc v payload) by lia;
                                     vat_close; assumption
                                   | assumption| assumption| eassumption| eassumption| eassumption| eassumption| eassumption| reflexivity]. }
    destruct (Z.ltb_spec (mv_frame_end v - u16_pc v payload) n) as [L2|L2].
    +  
      br_t B. clear B. apply J2. rewrite TWE. f_equal. lia.
    + br_f B. clear B.   zstep. apply J2. rewrite TWE. f_equal. lia.
  -  
    br_t B. clear B.
    assert (TWE : take_w v payload cap = 0) by (unfold take_w; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
    assert (TPE : take_ptrS v payload = S_EMPTY_STR) by (unfold take_ptrS; rewrite (proj2 (Z.ltb_ge _ _) GE); reflexivity).
     
    zstep. zstep. zstep.
     
    replace (Z_to_bv 64 AddrPS.a_dsl_take_1) with (Z_to_bv 64 (take_ptrS v payload)) by (rewrite TPE; reflexivity).
    eapply (J _ _ _ _ _ _); [unfold take_vmc; rewrite TWE, Z.add_0_r; vat_close; assumption
                            | assumption| assumption| eassumption| eassumption| eassumption| eassumption| eassumption| rewrite TWE; reflexivity].
Qed.
