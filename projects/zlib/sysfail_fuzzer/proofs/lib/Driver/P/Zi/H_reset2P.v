(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require H_reset2U.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac brc :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) then _ else ?e) ?fc ?rv ?m ?ro) =>
      change (evt segs Q (MS R F e fc rv m ro))
  end.
Local Ltac brf := first [brc | let B := fresh "B" in br_f B; try clear B | idtac].
Local Ltac brt := first [brc | let B := fresh "B" in br_t B; try clear B | idtac].

Definition P_IR2 : Z := AddrPS.f_inflateReset2.
Definition P_IR2_WIN : Z := (addr! (AddrPS.f_inflateReset2 + 0x8c)).      
Definition P_IR2_FREE : Z := (addr! (AddrPS.f_inflateReset2 + 0x9c)).     
Definition P_IR2_RA_ZF : Z := (addr! (AddrPS.f_inflateReset2 + 0xb4)).    
Definition P_IR2_SET : Z := (addr! (AddrPS.f_inflateReset2 + 0xc0)).      
Definition P_IR2_ERR : Z := (addr! (AddrPS.f_inflateReset2 + 0xf0)).      
Definition P_IR : Z := AddrPS.f_inflateReset.
Definition P_IR_WIN : Z := (addr! (AddrPS.f_inflateReset + 0x70)).        
Definition P_IR_FREE : Z := (addr! (AddrPS.f_inflateReset + 0x84)).       
Definition P_IR_RA_ZF : Z := (addr! (AddrPS.f_inflateReset + 0x8c)).      
Definition P_IR_BODY : Z := (addr! (AddrPS.f_inflateReset + 0xbc)).       
Definition P_IR_TAIL : Z := (addr! (AddrPS.f_inflateReset + 0xcc)).       
Definition P_ZFREE_HOOK : Z := AddrPS.f_fa_zfree_hook.



Notation ir2_wb := H_reset2U.ir2_wb (only parsing).
Notation ir2_ok := H_reset2U.ir2_ok (only parsing).
Notation ir2_frees := H_reset2U.ir2_frees (only parsing).
Notation ir_frees := H_reset2U.ir_frees (only parsing).
Notation ir_body_W := H_reset2U.ir_body_W (only parsing).
Notation mode_off := H_reset2U.mode_off (only parsing).
Notation srl4_small := H_reset2U.srl4_small (only parsing).
Notation negw_small := H_reset2U.negw_small (only parsing).
Notation zx32_small := H_reset2U.zx32_small (only parsing).

Section Ir2P.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.

   
  Definition ir2_frame (m : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
    rw_cells psegsS m (sp + -48) [CB 8 j0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
   
  Definition ir_frame (m : word -> option byte) (x1 x8 x9 x18 : word) : Prop :=
    rw_cells psegsS m (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1].

   
  Definition ir2_pre (m : word -> option byte) (za zf mode : Z) : Prop :=
    stk psegsS m lo sp /\ mem_inv psegsS m
    /\ rw_cells psegsS m (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsS m (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsS m (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
    /\ 0 < za < 2^64 /\ 0 < zf < 2^64 /\ 16180 <= mode <= 16211.

   
  Definition ir2_mid (m m' : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) (za zf mode : Z) : Prop :=
    munch [(sp - 48, sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (sp + -48)
    /\ ir2_frame m' j0 x1 x8 x9 x18 x19
    /\ rw_cells psegsS m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsS m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsS m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)].

   
  Definition ir_mid (m m' : word -> option byte) (x1 x8 x9 x18 : word) (za zf mode : Z) : Prop :=
    munch [(sp - 32, sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (sp + -32)
    /\ ir_frame m' x1 x8 x9 x18
    /\ rw_cells psegsS m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsS m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsS m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)].

   
  Local Ltac ir2_prologue m ST :=
    unfold P_IR2, ir2_frame in *;
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA';
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
    let MU := fresh "MU" in let WM := fresh "WM" in
    pose proof (munch_refl [(sp - 48, sp)] m) as MU; pose proof (wmono_refl psegsS m) as WM;
    zstep; carve_frame 48%nat ST; do 5 zstep;
    zstep; brf;                     
    zstep; zstep; brf;              
    zstep; zstep; brf;              
    zstep; zstep; brf;              
    zstep; zstep; brf.              

  Local Ltac ir2_fin K :=
    lazymatch goal with H : rw_cells psegsS _ (sp + -48) _ |- _ =>
      eapply K; unfold ir2_mid, ir2_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "LEFT" G end]
    end.

   
  Lemma ir2_enter_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb wr w : Z) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> H_reset2U.ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
    (forall (m' : word -> option byte) (j0 : list byte) (z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv)
                  (Z_to_bv 64 w) z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_WIN) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR OK WOK K.
    unfold P_IR2_WIN in *.
    ir2_prologue m ST.
     
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (H_reset2U.mode_off mode) by lia. brf.
     
    zstep. unfold H_reset2U.ir2_wb in OK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. cbv beta iota zeta in OK.
      assert (Ew : (wb <? -15) = false /\ wr = 0 /\ w = - wb) by (repeat split; congruence).
      destruct Ew as (EB & -> & ->). clear OK.
       
      apply Z.ltb_ge in EB. zstep. zstep. br_f B1. zstep. zstep.
      rewrite (H_reset2U.negw_small wb) by lia.
      zstep. zstep. zstep. br_f B2. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in OK. cbv beta iota zeta in OK.
      assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
      destruct Ew as (-> & ->). clear OK.
       
      zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
      destruct (Z_lt_le_dec wb 48) as [W48|W48].
      + rewrite (proj2 (Z.ltb_lt _ _) W48) in WOK, K. cbv beta iota zeta in WOK, K. br_f B1. zstep. zstep. zstep.
        assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
        assert (LH : Z.land wb 15 <= 15).
        { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
          pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
        zstep. zstep. zstep.
        destruct (Z.eq_dec (Z.land wb 15) 0) as [L0|L0].
        * br_t B2. zstep. br_t B3. ir2_fin K.
        * br_f B2. ir2_fin K.
      + rewrite (proj2 (Z.ltb_ge _ _) W48) in WOK. cbv beta iota zeta in WOK. lia.
  Qed.

   
  Lemma ir2_enter_bad : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb : Z) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> ~ H_reset2U.ir2_ok wb ->
    (forall (m' : word -> option byte) (j0 : list byte) (z9 z11 z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) z9 (Z_to_bv 64 pv)
                  z11 z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_ERR) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR NOK K.
    unfold P_IR2_ERR in *.
    ir2_prologue m ST.
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (H_reset2U.mode_off mode) by lia. brf.
    zstep. unfold H_reset2U.ir2_ok, H_reset2U.ir2_wb in NOK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in NOK.
      zstep. zstep. destruct (Z_lt_le_dec wb (-15)) as [W15|W15].
      + br_t B1. ir2_fin K.
      + br_f B1. rewrite (proj2 (Z.ltb_ge _ _) W15) in NOK. cbv beta iota zeta in NOK.
        assert (WS : 1 <= - wb <= 7).
        { destruct (Z_le_gt_dec 8 (- wb)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
        zstep. zstep. rewrite (H_reset2U.negw_small wb) by lia.
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in NOK.
      zstep. zstep. rewrite (H_reset2U.srl4_small wb) by lia. zstep.
      destruct (Z_lt_le_dec wb 48) as [W48|W48].
      + rewrite (proj2 (Z.ltb_lt _ _) W48) in NOK. cbv beta iota zeta in NOK. br_f B1. zstep. zstep. zstep.
        assert (LN : 0 <= Z.land wb 15) by (apply Z.land_nonneg; lia).
        assert (LH : Z.land wb 15 <= 15).
        { change (Z.land wb 15) with (Z.land wb (Z.ones 4)). rewrite (Z.land_ones wb 4) by lia.
          pose proof (Z.mod_pos_bound wb (2^4) ltac:(lia)). change (2^4) with 16 in *. lia. }
        assert (WS : 1 <= Z.land wb 15 <= 7).
        { destruct (Z.eq_dec (Z.land wb 15) 0) as [E0|E0];
            [exfalso; apply NOK; split; [reflexivity| left; exact E0]|].
          destruct (Z_le_gt_dec 8 (Z.land wb 15)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
      + rewrite (proj2 (Z.ltb_ge _ _) W48) in NOK. br_t B1. zstep. zstep.
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
  Qed.

   
  Lemma ir2_err_exit : forall (Q : machine_state -> Prop) (m : word -> option byte) (j0 : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y9 y18 y19 : word),
    stk psegsS m lo (sp + -48) -> mem_inv psegsS m -> ir2_frame m j0 x1 x8 x9 x18 x19 ->
    (stk psegsS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_IR2_ERR) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR K. unfold P_IR2_ERR, ir2_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 6 zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

   

   
  Lemma ir2_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsS m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegsS m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= w <= 15 ->
    (forall z13 : word, ~ H_reset2U.ir2_frees W w wbits ->
       evt psegsS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_SET) fc None m (seg_rom psegsS))) ->
    (forall z13 : word, H_reset2U.ir2_frees W w wbits ->
       evt psegsS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_FREE) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_WIN) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CWB CW WR WBR WWR KK KF. unfold P_IR2_WIN in *.
    destruct SS as (S0 & S8 & SH).
    zstep. zstep. destruct (Z.eq_dec W 0) as [W0|W0].
    - br_t B0. eapply KK. intros (? & _). contradiction.
    - br_f B0. zstep. rewrite (sx32_small wbits) by lia. zstep.
      destruct (Z.eq_dec wbits w) as [EQ|NE].
      + br_t B1. eapply KK. intros (_ & ?). contradiction.
      + br_f B1. eapply KF. split; [exact W0| exact NE].
  Qed.

  

  Lemma ir2_free_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w opq : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x13 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_IR2_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W)
               (Z_to_bv 64 opq) (Z_to_bv 64 P_ZFREE_HOOK) x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 w) x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ZFREE_HOOK) fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) x13
               (Z_to_bv 64 P_ZFREE_HOOK) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_FREE) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold P_IR2_FREE, P_IR2_RA_ZF, P_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "FREECALL" G end].
  Qed.

   
  Lemma ir2_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (w : Z) (W0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsS m (S + 88) [C8 W0] -> mem_inv psegsS m ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegsS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR2_SET) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 P_IR2_RA_ZF)) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CW MI K. unfold P_IR2_RA_ZF, P_IR2_SET in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    zstep. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "AFTERFREE" G end].
  Qed.

  

  Lemma ir2_set : forall (Q : machine_state -> Prop) (m : word -> option byte) (w wr : Z) (j0 : list byte)
      (v16 v20 v64 v68 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y18 y19 : word),
    stk psegsS m lo (sp + -48) -> mem_inv psegsS m -> ir2_frame m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegsS m (S + 16) [C4 v16] -> rw_cells psegsS m (S + 20) [C4 v20] ->
    rw_cells psegsS m (S + 64) [C4 v64] -> rw_cells psegsS m (S + 68) [C4 v68] ->
    (forall (m' : word -> option byte),
       munch [(S + 16, S + 24); (S + 64, S + 72)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
       rw_cells psegsS m' (S + 16) [C4 (Z_to_bv 64 wr)] -> rw_cells psegsS m' (S + 20) [C4 (Z_to_bv 64 wr)] ->
       rw_cells psegsS m' (S + 64) [C4 (Z_to_bv 64 w)] -> rw_cells psegsS m' (S + 68) [C4 (Z_to_bv 64 w)] ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv) (Z_to_bv 64 w)
               x12 x13 x14 x15 x16 x17 y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR2_SET) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR C16 C20 C64 C68 K.
    unfold P_IR2_SET, P_IR, ir2_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    zstep. zstep. zstep. zstep.
     
    do 5 zstep. release_frame FR ST sp. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "IR2SET" G end].
  Qed.

   
   

  Local Ltac ir_fin K :=
    lazymatch goal with H : rw_cells psegsS _ (sp + -32) _ |- _ =>
      eapply K; unfold ir_mid, ir_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "IRLEFT" G end]
    end.

  

  Lemma ir_enter : forall (Q : machine_state -> Prop) (m : word -> option byte) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode ->
    (forall (m' : word -> option byte) (z11 z13 : word),
       ir_mid m m' x1 x8 x9 x18 za zf mode ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) (Z_to_bv 64 (-2))
                  z11 (Z_to_bv 64 zf) z13 x14 x15 x16 x17 (Z_to_bv 64 S) x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_WIN) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) K.
    unfold P_IR, P_IR_WIN, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    zstep. carve_frame 32%nat ST. do 4 zstep.
    zstep. zstep. zstep. brf.
     
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brt.
     
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (H_reset2U.mode_off mode) by lia. brf.
    ir_fin K.
  Qed.

   

  

  Lemma ir_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W rb wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsS m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegsS m (S + 68) [C4 (Z_to_bv 64 wbits)] ->
    rw_cells psegsS m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> mem_inv psegsS m ->
    (forall (m' : word -> option byte) (z11 : word), ~ H_reset2U.ir_frees W rb wbits ->
       munch [(S + 68, S + 72)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (S + 68) [C4 (Z_to_bv 64 rb)] ->
       evt psegsS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 z11 x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_BODY) fc None m' (seg_rom psegsS))) ->
    (H_reset2U.ir_frees W rb wbits ->
       evt psegsS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 W) x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_FREE) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_WIN) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CRB CWB CW WR WBR RBR MI KK KF. unfold P_IR_WIN, P_IR_BODY, P_IR_FREE in *.
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 68, S + 72)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
     
    zstep. rewrite (sx32_small rb) by lia. zstep. rewrite (sx32_small wbits) by lia. zstep.
    destruct (Z.eq_dec wbits rb) as [EQ|NE].
    - br_t B0. subst wbits. eapply KK; [intros (? & _); contradiction| exact MU| exact WM| exact MI| exact CWB].
    - br_f B0.
       
      zstep. zstep. destruct (Z.eq_dec W 0) as [W0|W0].
      + br_t B1.
         
        zstep.
        first [eapply KK; [intros (_ & ?); contradiction| eassumption| eassumption| eassumption| eassumption]
              | match goal with |- ?G => idtac "IRWIN" G end].
      + br_f B1. eapply KF. split; [exact NE| exact W0].
  Qed.

   
  Lemma ir_free_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (W opq : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_IR_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W)
               (Z_to_bv 64 P_ZFREE_HOOK) x13 x14 x15 x16 x17 (Z_to_bv 64 S) x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ZFREE_HOOK) fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 (Z_to_bv 64 W) (Z_to_bv 64 P_ZFREE_HOOK) x13 x14
               x15 x16 x17 (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_FREE) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold P_IR_FREE, P_IR_RA_ZF, P_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
     
    zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "IRFREECALL" G end].
  Qed.

  

  Lemma ir_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (rb rqw za : Z)
      (W0 v16 v68 v72 v80 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsS m (S + 20) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegsS m (S + 64) [C4 (Z_to_bv 64 rb)] ->
    rw_cells psegsS m (S + 16) [C4 v16] -> rw_cells psegsS m (S + 68) [C4 v68] ->
    rw_cells psegsS m (S + 72) [C8 v72] -> rw_cells psegsS m (S + 80) [C4 v80] ->
    rw_cells psegsS m (S + 88) [C8 W0] -> rw_cells psegsS m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    0 <= rb < 2^31 -> 0 <= rqw < 2^31 -> 0 < za < 2^64 -> pv + 112 <= S \/ S + 7176 <= pv -> mem_inv psegsS m ->
    (forall (m' : word -> option byte) (z11 z12 z13 : word),
       munch [(S + 88, S + 96); (S + 16, S + 20); (S + 68, S + 72); (S + 72, S + 80); (S + 80, S + 84)] m m' ->
       wmono psegsS m m' -> mem_inv psegsS m' ->
       rw_cells psegsS m' (S + 16) [C4 (Z_to_bv 64 rqw)] -> rw_cells psegsS m' (S + 68) [C4 (Z_to_bv 64 rb)] ->
       rw_cells psegsS m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (S + 80) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegsS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (-2)) z11 z12 z13 x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_IR_TAIL) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 P_IR_RA_ZF)) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros C20 CRB C16 C68 C72 C80 CW ZA RBR RQR ZAR PVS MI K. unfold P_IR_RA_ZF, P_IR_TAIL in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96); (S + 16, S + 20); (S + 68, S + 72); (S + 72, S + 80); (S + 80, S + 84)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
    

    zstep. zstep. rewrite (sx32_small rqw) by lia. zstep. rewrite (sx32_small rb) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. brt.
    first [eapply K; eassumption | match goal with |- ?G => idtac "IRAFTERFREEP" G end].
  Qed.

  

  Lemma ir_tail : forall (Q : machine_state -> Prop) (m : word -> option byte) (rqw zf mode : Z)
      (v8 v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 p16 p40 p48 p88 p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 : word),
    stk psegsS m lo (sp + -32) -> mem_inv psegsS m -> ir_frame m x1 x8 x9 x18 ->
    rw_cells psegsS m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    rw_cells psegsS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegsS m (S + 16) [C4 (Z_to_bv 64 rqw)] ->
    rw_cells psegsS m (S + 8) [C8 v8] -> rw_cells psegsS m (S + 24) [C8 v24] ->
    rw_cells psegsS m (S + 32) [C4 v32] -> rw_cells psegsS m (S + 48) [C8 v48] -> rw_cells psegsS m (S + 56) [C8 v56] ->
    rw_cells psegsS m (S + 72) [C8 v72] -> rw_cells psegsS m (S + 80) [C4 v80] -> rw_cells psegsS m (S + 96) [C8 v96] ->
    rw_cells psegsS m (S + 104) [C4 v104] -> rw_cells psegsS m (S + 120) [C8 v120] ->
    rw_cells psegsS m (S + 128) [C8 v128] -> rw_cells psegsS m (S + 160) [C8 v160] ->
    rw_cells psegsS m (S + 7160) [C8 v7160] ->
    rw_cells psegsS m (pv + 16) [C8 p16] -> rw_cells psegsS m (pv + 40) [C8 p40] -> rw_cells psegsS m (pv + 48) [C8 p48] ->
    rw_cells psegsS m (pv + 88) [C4 p88] -> rw_cells psegsS m (pv + 96) [C8 p96] ->
    0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rqw < 2^31 ->
    pv + 112 <= S \/ S + 7176 <= pv ->
    (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (H_reset2U.ir_body_W pv S)) m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
       rw_cells psegsS m' (S + 8) [C8 (Z_to_bv 64 16180)] -> rw_cells psegsS m' (S + 16) [C4 (Z_to_bv 64 rqw)] ->
       rw_cells psegsS m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
       rw_cells psegsS m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
       rw_cells psegsS m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (S + 56) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (S + 72) [C8 v72] -> rw_cells psegsS m' (S + 80) [C4 v80] ->
       rw_cells psegsS m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (S + 104) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegsS m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegsS m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegsS m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
       rw_cells psegsS m' (pv + 16) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 40) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 88) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (pv + 96) [C8 (if rqw =? 0 then p96 else Z_to_bv 64 (Z.land rqw 1))] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_TAIL) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y1.
    intros ST MI FR ZS ZF CS0 C16 C8 C24 C32 C48 C56 C72 C80 C96 C104 C120 C128 C160 C7160 P16 P40 P48 P88 P96
      ZFR MR RQR PVS K.
    unfold P_IR_TAIL, H_reset2U.ir_body_W, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84);
                            (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168);
                            (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)] m) as MU.
    pose proof (wmono_refl psegsS m) as WM.
     
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
     
    zstep. rewrite (sx32_small mode) by lia. zstep.
    first [rewrite (H_reset2U.mode_off mode) by lia | match goal with |- context [bv_swrap 32 ?x] => idtac "ADDWP" x end].
    zstep. zstep. brf.
     
    zstep. zstep. zstep. zstep. zstep. rewrite (H_reset2U.zx32_small rqw) by lia.
     
    zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec rqw 0) as [W0|W0].
    - br_t B. rewrite (proj2 (Z.eqb_eq _ _) W0) in K. cbv beta iota in K.
       
      do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRTAILP0" G end].
    - br_f B. rewrite (proj2 (Z.eqb_neq _ _) W0) in K. cbv beta iota in K.
       
      zstep. zstep.  
      do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep. do 2 zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRTAILP1" G end].
  Qed.

  

  Lemma ir_body : forall (Q : machine_state -> Prop) (m : word -> option byte) (rqw za zf mode : Z)
      (v8 v16 v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 p16 p40 p48 p88 p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 : word),
    stk psegsS m lo (sp + -32) -> mem_inv psegsS m -> ir_frame m x1 x8 x9 x18 ->
    rw_cells psegsS m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsS m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegsS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegsS m (S + 20) [C4 (Z_to_bv 64 rqw)] ->
    rw_cells psegsS m (S + 8) [C8 v8] -> rw_cells psegsS m (S + 16) [C4 v16] -> rw_cells psegsS m (S + 24) [C8 v24] ->
    rw_cells psegsS m (S + 32) [C4 v32] -> rw_cells psegsS m (S + 48) [C8 v48] -> rw_cells psegsS m (S + 56) [C8 v56] ->
    rw_cells psegsS m (S + 72) [C8 v72] -> rw_cells psegsS m (S + 80) [C4 v80] -> rw_cells psegsS m (S + 96) [C8 v96] ->
    rw_cells psegsS m (S + 104) [C4 v104] -> rw_cells psegsS m (S + 120) [C8 v120] ->
    rw_cells psegsS m (S + 128) [C8 v128] -> rw_cells psegsS m (S + 160) [C8 v160] ->
    rw_cells psegsS m (S + 7160) [C8 v7160] ->
    rw_cells psegsS m (pv + 16) [C8 p16] -> rw_cells psegsS m (pv + 40) [C8 p40] -> rw_cells psegsS m (pv + 48) [C8 p48] ->
    rw_cells psegsS m (pv + 88) [C4 p88] -> rw_cells psegsS m (pv + 96) [C8 p96] ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rqw < 2^31 ->
    pv + 112 <= S \/ S + 7176 <= pv ->
    (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: (H_reset2U.ir_body_W pv S)) m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo sp ->
       rw_cells psegsS m' (S + 8) [C8 (Z_to_bv 64 16180)] -> rw_cells psegsS m' (S + 16) [C4 (Z_to_bv 64 rqw)] ->
       rw_cells psegsS m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
       rw_cells psegsS m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
       rw_cells psegsS m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (S + 56) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (S + 80) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (S + 104) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegsS m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegsS m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegsS m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
       rw_cells psegsS m' (pv + 16) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 40) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegsS m' (pv + 88) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsS m' (pv + 96) [C8 (if rqw =? 0 then p96 else Z_to_bv 64 (Z.land rqw 1))] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_IR_BODY) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y1.
    intros ST MI FR ZS ZA ZF CS0 C20 C8 C16 C24 C32 C48 C56 C72 C80 C96 C104 C120 C128 C160 C7160 P16 P40 P48 P88 P96
      ZAR ZFR MR RQR PVS K.
    unfold P_IR_BODY, ir_frame in *.
    pose proof PV as (PV0 & PV8 & PVH). pose proof SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl ((sp - 32, sp) :: (H_reset2U.ir_body_W pv S)) m) as MU. unfold H_reset2U.ir_body_W in MU.
    pose proof (wmono_refl psegsS m) as WM.
     
    zstep. rewrite (sx32_small rqw) by lia. zstep. zstep. zstep.
    match type of MU with munch _ _ ?mm => rename mm into m1 end.
    eapply (ir_tail Q m1 rqw zf mode) with (x1 := x1) (x8 := x8) (x9 := x9) (x18 := x18)
                                              (v72 := Z_to_bv 64 0) (v80 := Z_to_bv 64 0) (p96 := p96).
    

    all: try (lazymatch goal with
              | |- forall _, _ => fail
              | |- rw_cells ?p ?mm ?A _ => first [match goal with H : rw_cells p mm A _ |- _ => exact H end | eassumption]
              | _ => eassumption end).
    all: try exact FR.
    intros m' z11 z12 z13 z14 z15 MU' WM' MI' ST' N8 N16 N24 N32 N48 N56 N72 N80 N96 N104 N120 N128 N160 N7160 Q16 Q40 Q48 Q88 Q96.
    apply K; first [assumption
                   | eapply munch_trans; [unfold H_reset2U.ir_body_W; exact MU| exact MU']
                   | eapply wmono_trans; [exact WM| exact WM']
                   | match goal with |- ?G => idtac "IRBODYP" G end].
  Qed.
End Ir2P.
