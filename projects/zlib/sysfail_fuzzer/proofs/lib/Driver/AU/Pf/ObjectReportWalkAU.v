(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslRunD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_ser_callS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU SAUSpInv ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpPresSAU ASpKitSAU ASpCloseSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ASpKitFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Seg Require Import SAU_V_stmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_Vkit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require dsl_u8_specA_r2 dsl_u8_specA_r2_proof dsl_u32_specA_r2 dsl_u32_specA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 U_u32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Local Ltac obj_literal :=
  lazymatch goal with |- ExecF.evtF ?g ?r ?q (MS ?rs ?fr ?pc ?fc ?rv ?m ?rom) =>
    let n := eval vm_compute in (bv_unsigned pc) in
    tryif StepF.is_closed_lits n then
      let resumed := constr:(ExecF.evtF g r q (MS rs fr (wz n) fc rv m rom)) in
      first [change resumed | cut resumed; [let H := fresh in intro H;
        exact (eq_rect (wz n) (fun k : word => ExecF.evtF g r q (MS rs fr k fc rv m rom)) H pc (MState.Z_to_bv_bv_unsigned pc))|idtac]]
    else fail 0 "OBJ OPEN RETURN PC" end.

Local Lemma join_hash_words (low high : Z) :
  0 <= low < 2^32 -> 0 <= high < 2^32 ->
  bv_unsigned (wz (Z.lor (Z.land (Z.shiftl high 32) 18446744073709551615) low)) = low + 2^32*high.
Proof.
  intros L H. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia.
  change (2^64) with 18446744073709551616.
  rewrite USpTac.shl_mod64_small by lia.
  rewrite USpTac.lor_pow2 by lia.
  rewrite unsigned_lit by lia. lia.
Qed.

Local Lemma close_hash_word h t (T : t = 0 \/ t = 1) :
  bv_unsigned (wz (Z.lxor (Z.land h 18446744073709551615) (Z.b2z (0 <? t)) *
                   Z.land SAU_FNV_PRIME 18446744073709551615)) =
    (Z.lxor h t * SAU_FNV_PRIME) mod 2^64.
Proof.
  replace (Z.b2z (0 <? t)) with t by (destruct T as [-> | ->]; reflexivity).
  change (Z.land SAU_FNV_PRIME 18446744073709551615) with SAU_FNV_PRIME.
  change 18446744073709551615 with (Z.ones 64).
  assert (X : Z.lxor (Z.land h (Z.ones 64)) t = Z.lxor h t mod 2^64).
  { rewrite <- Z.land_ones by lia.
    replace t with (Z.land t (Z.ones 64)) at 1 by (destruct T as [-> | ->]; reflexivity).
    apply Z.bits_inj. intros i. rewrite Z.lxor_spec, !Z.land_spec, Z.lxor_spec.
    destruct (Z.testbit h i), (Z.testbit t i), (Z.testbit (Z.ones 64) i); reflexivity. }
  rewrite X, Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  apply Z.mul_mod_idemp_l. lia.
Qed.

Section SupportedWalk.
Context {rc : runConstT}.

Lemma obj_supported_walkSAU : forall
  (F : actxA) (K : spconstSAU) (SPE : Z) (RNG : ExecF.footprint)
  (m : word -> option byte) (s : trslotsSAU) (FR : bvmap 5 word) (fc : bv 32)
  (slot kind count low high hash n t : Z)
  (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
  spctx_okSAU F K SPE -> fpA F RNG -> slots_invSAU F K s ->
  rw_cells psegsAUS m (ac_sp F+8) [C8 (wz count)] ->
  rw_cells psegsAUS m (ac_sp F+16) [C8 (wz low)] ->
  rw_cells psegsAUS m (ac_sp F+SAU_SLOT_OFF) (slotsSAU_cells s) ->
  rw_cells psegsAUS m (ac_sp F+SAU_S_OFF) (serSAU_cells hash n t) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk psegsAUS m (ac_lo F) (ac_sp F) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS m ->
  0 <= slot < 2^32 -> 0 <= kind < 2^32 -> 0 <= count < 2^64 -> 0 <= low < 2^32 -> 0 <= high < 2^32 ->
  0 <= n < 2^64 -> (t = 0 \/ t = 1) ->
  ExecF.evtF psegsAUS RNG (fun call => exists (mw : word -> option byte)
      (ra wsp y5 y6 y7 w10 w11 w12 w13 w14 w15 w16 w17 x20 x22 y28 y29 y30 y31 wsfx wpf : word),
      call = MS (mkR ra wsp (wz (ac_gp F)) (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)
                 y5 y6 y7 (wz SPE) (wz (ac_sp F))
                 w10 w11 w12 w13 w14 w15 w16 w17 (wz (V_A F+192)) (wz 16) x20 (wz SHB) x22
                 (wz (shadow_of (ac_fr F))) (wz high) (wz (V_A F)) (wz 1) (wz (V_A F+576)) y28 y29 y30 y31)
              FR (wz SAU_DSL_VNOTE) fc None mw (seg_rom psegsAUS) /\
      rw_cells psegsAUS mw (ac_sp F-16) [C8 wsfx; C8 wpf] /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch
        [(ac_sp F-16, ac_sp F-16+16); (ac_sp F+320, ac_sp F+344)] m mw /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono psegsAUS m mw /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv psegsAUS mw /\
      wsp = wz (ac_sp F-16) /\ w10 = wz (V_A F) /\ w11 = wz AddrAUS.d___str__26 /\
      w12 = wz slot /\ w13 = wz kind /\ w14 = wz count /\
      bv_unsigned w15 = low + 2^32*high /\
      bv_unsigned w17 = (Z.lxor hash t * SAU_FNV_PRIME) mod 2^64 /\
      wsfx = wz (if t =? 0 then AddrAUS.d___str__28 else AddrAUS.d___str__27) /\
      ((n <> count /\ ra = wz (AddrAUS.f_target_run + 3176) /\ w16 = wz n /\ x20 = wz kind /\ x22 = wz slot /\
        wpf = wz AddrAUS.d_dsl____str__8) \/
       (n = count /\ ra = wz (AddrAUS.f_target_run + 3240) /\ w16 = wz count /\ x20 = w15 /\ x22 = w17 /\
        wpf = wz (if bv_eqb w17 w15 then AddrAUS.d_dsl____str__7 else AddrAUS.d_dsl____str__8))))
    (MS (mkR (wz SAU_ser_callS.SAU_SER_RA_P2) (wz (ac_sp F)) (wz (ac_gp F))
             (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.RTlsA.RATP_A)
             t0 t1 t2 (wz SPE) (wz (ac_sp F)) (wz 0) a1 a2 a3 a4 a5 a6 a7
             (wz (V_A F+192)) (wz 16) (wz kind) (wz SHB) (wz slot) (wz (shadow_of (ac_fr F))) (wz high)
             (wz (V_A F)) (wz 1) (wz (V_A F+576)) t3 t4 t5 t6)
        FR (wz SAU_ser_callS.SAU_SER_RA_P2) fc None m (seg_rom psegsAUS)).
Proof.
  intros F K SPE RNG m s FR fc slot kind count low high hash n t
         t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6.
  intros SP FP SINV CntCell LowCell SlotCells SerCells STK MI
         SlotR KindR CountR LowR HighR NR TR.
  close_ctxSAU F K SPE SP.
  pose proof FP as (IR0 & _).
  pose proof (ASpKitFSAU.al_top_speSAU F K SPE SP) as ATS.
  unfold ARM_STACK_A in ALS.
  remember (ac_sp F - 16) as SPL eqn:ESPL.
  assert (FrameR : ExecF.rng RNG (ac_sp F) 344).
  { first [apply (ExecF.rng_sub' RNG _ _ (ac_sp F) 344 IR0); lia | eapply ExecF.rng_sub; [exact IR0|lia|lia]]. }
  assert (PushR : ExecF.rng RNG SPL 16).
  { first [apply (ExecF.rng_sub' RNG _ _ SPL 16 IR0); lia | eapply ExecF.rng_sub; [exact IR0|lia|lia]]. }
  assert (Prime : ta_fnvp s = SAU_FNV_PRIME) by
    (clear - SINV; unfold slots_invSAU, slots_ctxSAU in SINV;
     repeat match goal with h : _ /\ _ |- _ => destruct h end; assumption).
  unfold SAU_SLOT_OFF in SlotCells. unfold slotsSAU_cells, slotsSAU_list in SlotCells. cbn [map] in SlotCells.
  first [rewrite Prime in SlotCells | idtac].
  unfold SAU_S_OFF, serSAU_cells in SerCells.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.stk_carve psegsAUS m (ac_lo F) (ac_sp F) 16 STK
              ltac:(change (ac_lo F <= ac_sp F - 16); lia)) as [STKlo [pushjunk PushCells]].
  assert (PushC : rw_cells psegsAUS m SPL [CB 16 pushjunk]) by (rewrite ESPL; exact PushCells).
  clear PushCells STK.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.munch_refl
                [(SPL, SPL+16); (ac_sp F+320, ac_sp F+344)] m) as Writes.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.wmono_refl psegsAUS m) as WritesMono.
  destruct (Z.eq_dec n count) as [EQ|NE].
  all: destruct TR as [T0|T1]; subst t.
  all: obj_literal.
  all: let arith := ltac:(fun _ => first [congruence|lia|rewrite ?unsigned_lit by lia; Z.div_mod_to_equations; lia]) in
       let reduce := ltac:(fun _ => repeat first [progress rewrite USpTac.sx32_small by lia
                            | progress rewrite USpTac.zext32_small by lia
                            | progress rewrite (USpTac.shl_mod64_small high 32) by lia
                            | progress replace (ac_sp F + -16) with SPL by lia
                            | progress rewrite <- ESPL]) in
       let rec walk fuel stepno :=
         lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ ?k _ _ _ _) =>
           tryif unify k (wz SAU_DSL_VNOTE) then idtac else
           lazymatch fuel with
           | O => fail 1 "OBJ B6W WALK BOUND" stepno
           | S ?rest =>
               reduce constr:(tt);
               tryif first [let B := fresh in brF_f_by B ltac:(arith constr:(tt)) | let B := fresh in brF_t_by B ltac:(arith constr:(tt))]
               then idtac
               else lazymatch goal with
                    | |- ExecF.evtF _ _ _ (MS _ _ (if ?test then _ else _) _ _ _ _) =>
                        idtac;
                        let G := fresh "HashTest" in destruct test eqn:G; cbv iota
                    | _ => (tryif StepF.step then idtac
                            else (idtac;
                                  lazymatch goal with |- ExecF.evtF _ _ _ (MS ?rs _ ?pc _ _ ?mm _) =>
                                    idtac end;
                                  fail 1 "OBJ B6W STEP FAILED" stepno));
                           try zsimp
                    end;
               let next := eval compute in (S stepno) in walk rest next
           end end in
       walk 64%nat O.
  all: subst SPL.
  all: lazymatch goal with |- ExecF.evtF _ _ _ (MS _ _ _ _ _ ?mw _) =>
         apply ExecF.evtF_done; cbv beta; exists mw; do 21 eexists;
         split; [first [ reflexivity
                       | lazymatch goal with |- MS ?rl _ _ _ _ _ _ = MS ?rr _ _ _ _ _ _ =>
                           assert (RG : rl = rr) by
                             (cbv beta iota delta [mkR]; repeat first [reflexivity | f_equal; lia
                                |lazymatch goal with |- TNode _ _ _ = TNode _ _ _ => f_equal end
                                |lazymatch goal with |- Some _ = Some _ => f_equal end]);
                           rewrite RG; reflexivity end
                       | idtac; fail 1]|];
         idtac;
         split; [first [exact PushC | idtac; fail 1]|];
         split; [first [exact Writes | idtac; fail 1]|];
         split; [first [exact WritesMono | idtac; fail 1]|];
         split; [first [exact MI | idtac; fail 1]|];
         idtac;
         split; [first [reflexivity | f_equal; lia | idtac; fail 1]|];
         split; [first [reflexivity | idtac; fail 1]|];
         split; [first [reflexivity | vm_compute; reflexivity | idtac; fail 1]|];
         split; [first [reflexivity | idtac; fail 1]|];
         split; [first [reflexivity | idtac; fail 1]|];
         split; [first [reflexivity | idtac; fail 1]|];
         idtac;
         split; [apply join_hash_words; assumption|];
         idtac;
         split; [apply close_hash_word; auto|];
         idtac;
         split; [first [reflexivity | vm_compute; reflexivity | idtac; fail 1]|];
         idtac;
         first [ left;
                 split; [assumption|];
                 split; [first [reflexivity|vm_compute; reflexivity]|];
                 split; [reflexivity|]; split; [reflexivity|]; split; [reflexivity|];
                 first [reflexivity|vm_compute; reflexivity]
               | right;
                 split; [assumption|];
                 split; [first [reflexivity|vm_compute; reflexivity]|];
                 split; [first [reflexivity|rewrite EQ; reflexivity|rewrite <- EQ; reflexivity]|];
                 split; [reflexivity|]; split; [reflexivity|];
                 first [ reflexivity
                       | match goal with G : _ = true |- _ => rewrite G; first [reflexivity|vm_compute; reflexivity] end
                       | match goal with G : _ = false |- _ => rewrite G; first [reflexivity|vm_compute; reflexivity] end ]
               | idtac; fail 1 ];
         idtac
       end.
Qed.
End SupportedWalk.
