(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Frame Mem RunConst AddrEval MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8 H_hget H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame ShadowA LayoutA ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hget0A A_u16f A_dflagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require A_dflagA_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A39_walk.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation wz := (Z_to_bv 64).

 
Ltac ret_even39 :=
  first [ lia | (cbn; lia) | (vm_compute; reflexivity) | (vm_compute; lia)
        | (idtac "RETEVEN39"; match goal with |- ?G => idtac G end; fail 1) ].

 
Definition sa39_W (va sp : Z) : list ivl := [(va + 16, va + 24); (va + 576, va + 584); (sp - 16, sp)].

Lemma sa39_W_sub1 : forall va sp, sub_fp [(va + 16, va + 24); (sp - 16, sp)] (sa39_W va sp).
Proof.
  intros va sp x O. unfold sa39_W in O.
  first [ (cbn in *; intuition lia)
        | (unfold outside in *; cbn in *; intuition lia)
        | (idtac "W_SUB1"; match goal with |- ?G => idtac G end; match type of O with ?T => idtac "O:" T end; fail 1) ].
Qed.

Lemma sa39_W_sub2 : forall va sp, sub_fp [(va + 16, va + 24); (va + 576, va + 584); (sp - 8, sp)] (sa39_W va sp).
Proof.
  intros va sp x O. unfold sa39_W in O.
  first [ (cbn in *; intuition lia)
        | (unfold outside in *; cbn in *; intuition lia)
        | (idtac "W_SUB2"; match goal with |- ?G => idtac G end; match type of O with ?T => idtac "O:" T end; fail 1) ].
Qed.

Section SA39Reads.
  Context {rc : runConstT}.
  Variables (RNG : footprint) (F : actxA) (FB lo : Z) (v : vmc) (payload : list byte)
            (m : word -> option byte) (FR : bvmap 5 word) (fc : bv 32).
  Variables ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6 : word.
  #[local] Abbreviation sp := (ac_s1 F).
  #[local] Abbreviation va := (V_A F).
   
  Definition sa39_v1 : vmc := set_pc v (u8_pc v).
  Definition sa39_v2 : vmc := set_pc sa39_v1 (u16_pc sa39_v1 payload).
  Definition sa39_v3 : vmc := flag_vmc sa39_v2 payload.

  Lemma sa39_to_test :
    VAT psegsAS m va v -> u8ro psegsAS m (mv_prog v) payload -> mem_inv psegsAS m ->
    u8_pre va v payload -> u8_pre va sa39_v2 payload -> flag_ok sa39_v2 -> vmc_wf sa39_v2 -> va mod 8 = 0 ->
    stk psegsAS m lo sp -> lo + 16 <= sp -> ATOP <= lo ->
    (sp <= va \/ va + VSIZE <= sp - 16) -> mv_prog v + mv_prog_len v <= lo -> 0 < mv_prog_len v ->
    shbase_ok psegsAS m -> shz0 psegsAS m va VSIZE -> shz psegsAS m (mv_prog v) (mv_prog_len v) ->
    amem_rng va VSIZE -> amem_rng (mv_prog v) (mv_prog_len v) -> AddrAS.img_hi <= va ->
    rng RNG lo (sp - lo) -> rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    rng RNG va VSIZE -> rng RNG (shadow_of va) (Z.of_nat (nshz va VSIZE)) ->
    rng RNG (mv_prog v) (mv_prog_len v) -> rng RNG (shadow_of (mv_prog v)) (Z.of_nat (nshz (mv_prog v) (mv_prog_len v))) ->
    evtF psegsAS RNG (fun ms => exists (link t0' b1 b2 b3 b4 b5 b6 b7 : word) (m' : word -> option byte),
      ms = MS (arm_regsSA F FB (wz 2) link gp tp t0' t1 t2 (wz (flag_val sa39_v2 payload)) b1 b2 b3 b4 b5 b6 b7
               (wz FB) (wz (hget_p (hget_res v payload 5))) (wz (u16_val sa39_v1 payload)) s9 s10 (wz SHB) t3 t4 t5 t6)
              FR (wz SA39_RET_FLAG) fc None m' (seg_rom psegsAS) /\
      munch (sa39_W va sp) m m' /\ wmono psegsAS m m' /\ mem_inv psegsAS m' /\
      VAT psegsAS m' va sa39_v3 /\ u8ro psegsAS m' (mv_prog v) payload /\ stk psegsAS m' lo sp /\
      shbase_ok psegsAS m' /\ shz0 psegsAS m' va VSIZE /\ shz psegsAS m' (mv_prog v) (mv_prog_len v) /\
      0 <= u16_val sa39_v1 payload < 2^16)
      (MS (arm_regsSA F FB (wz 2) ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (wz FB) s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
          FR (wz (SA_ARM_ENTRY 39%N)) fc None m (seg_rom psegsAS)).
  Proof.
    intros VM PB MI PRE PRE2 FOK WF2 AL8 ST LO TOP SEP PL POS SHB0 SV SP AV AP IMG RS RI RV RVS RP RPS.
    pose proof (u8_pre_next va v payload PRE) as PRE1. fold sa39_v1 in PRE1.
    assert (BND : 0 <= u16_val sa39_v1 payload < 2^16).
    { destruct PRE1 as (_ & _ & _ & _ & _ & LE & _).
      exact (proj1 (u16_bounds (mv_frame_end sa39_v1) payload (mv_pc sa39_v1) LE)). }
    assert (PG2 : mv_prog sa39_v2 = mv_prog v /\ mv_prog_len sa39_v2 = mv_prog_len v).
    { unfold sa39_v2, sa39_v1. destruct v. split; reflexivity. }
    destruct PG2 as [PG2 PGL2].
    rewrite <- sa39_entry_arm.
    unfold arm_regsSA.
     
    eapply sa39_s0. eapply evtF_cut.
    - eapply (A_hget0A.dsl_hget0_specA RNG sp va v payload 5 lo); first [eassumption | lia].
    - intros ms (b1 & b2 & b3 & b4 & b5 & b6 & b7 & m1 & -> & M1 & W1 & MI1 & V1 & P1 & ST1 & SH1 & SV1 & SP1).
      rewrite (ret_pc_even SA39_RET_HGET) by (unfold SA39_RET_HGET; ret_even39).
       
      eapply sa39_s1. eapply evtF_cut.
      + eapply (A_u16f.dsl_u16_specA RNG sp va sa39_v1 payload lo); eassumption.
      + intros ms (link & c1 & c2 & c3 & c4 & c5 & c6 & c7 & m2 & -> & M2 & W2 & MI2 & V2 & P2 & ST2 & SH2 & SV2 & SP2).
        rewrite (ret_pc_even SA39_RET_U16) by (unfold SA39_RET_U16; ret_even39).
        fold sa39_v2 in V2.
         
        eapply sa39_s2. eapply evtF_cut.
        * eapply (A_dflagA_proof.dsl_flag_specSA RNG sp va sa39_v2 payload lo);
            first [ eassumption | (rewrite PG2; eassumption) | (rewrite PG2, PGL2; eassumption)
                  | (rewrite PG2, PGL2; lia) | lia
                  | (idtac "FLAGPRE"; match goal with |- ?G => idtac G end; fail 1) ].
        * intros ms (link3 & t0' & d1 & d2 & d3 & d4 & d5 & d6 & d7 & m3 & -> & M3 & W3 & MI3 & V3 & P3 & ST3 & SH3 & SV3 & SP3).
          rewrite (ret_pc_even SA39_RET_FLAG) by (unfold SA39_RET_FLAG; ret_even39).
          rewrite PG2 in P3. rewrite PG2, PGL2 in SP3.
          apply evtF_done. exists link3, t0', d1, d2, d3, d4, d5, d6, d7, m3. split; [reflexivity|].
          split.
          { eapply munch_trans; [eapply munch_trans|].
            - eapply munch_weaken; [apply sa39_W_sub1| exact M1].
            - eapply munch_weaken; [apply sa39_W_sub1| exact M2].
            - eapply munch_weaken; [apply sa39_W_sub2| exact M3]. }
          split; [eapply wmono_trans; [eapply wmono_trans; [exact W1| exact W2]| exact W3]|].
          exact (conj MI3 (conj V3 (conj P3 (conj ST3 (conj SH3 (conj SV3 (conj SP3 BND))))))).
  Qed.
End SA39Reads.
