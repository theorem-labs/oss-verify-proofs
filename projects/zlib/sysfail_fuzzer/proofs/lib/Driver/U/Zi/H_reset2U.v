(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Ltac brc :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if negb (bv_eqb (Z_to_bv 64 0) (Z_to_bv 64 0)) then _ else ?e) ?fc ?rv ?m ?ro) =>
      change (evt segs Q (MS R F e fc rv m ro))
  end.
Local Ltac brv :=
  lazymatch goal with
  | |- evt ?segs ?Q (MS ?R ?F (if ?c then ?t else ?e) ?fc ?rv ?m ?ro) =>
      let v := eval vm_compute in c in
      lazymatch v with
      | true => change (evt segs Q (MS R F t fc rv m ro))
      | false => change (evt segs Q (MS R F e fc rv m ro))
      end
  end.
Local Ltac brf := first [brc | let B := fresh "B" in br_f B; try clear B | idtac].
Local Ltac brt := first [brc | let B := fresh "B" in br_t B; try clear B | idtac].

Definition U_IR2 : Z := AddrUS.f_inflateReset2.
Definition U_IR2_WIN : Z := (addr! (AddrUS.f_inflateReset2 + 0x9c)).      
Definition U_IR2_FREE : Z := (addr! (AddrUS.f_inflateReset2 + 0xac)).     
Definition U_IR2_RA_ZF : Z := (addr! (AddrUS.f_inflateReset2 + 0xc4)).    
Definition U_IR2_SET : Z := (addr! (AddrUS.f_inflateReset2 + 0xd0)).      
Definition U_IR2_ERR : Z := (addr! (AddrUS.f_inflateReset2 + 0x100)).     
Definition U_IR : Z := AddrUS.f_inflateReset.
Definition U_IR_WIN : Z := (addr! (AddrUS.f_inflateReset + 0x80)).        
Definition U_IR_FREE : Z := (addr! (AddrUS.f_inflateReset + 0x94)).       
Definition U_IR_RA_ZF : Z := (addr! (AddrUS.f_inflateReset + 0x9c)).      
Definition U_IR_BODY : Z := (addr! (AddrUS.f_inflateReset + 0xac)).       
Definition U_ZFREE_HOOK : Z := AddrUS.f_fa_zfree_hook.

 
Definition ir2_wb (wb : Z) : bool * Z * Z :=
  if wb <? 0 then (wb <? -15, 0, - wb)
  else (false, Z.shiftr wb 4 + 5, if wb <? 48 then Z.land wb 15 else wb).

 
Definition ir2_ok (wb : Z) : Prop :=
  let '(bad, _, w) := ir2_wb wb in bad = false /\ (w = 0 \/ 8 <= w <= 15).



Lemma mode_off : forall x, 16180 - 2^31 <= x < 16180 + 2^31 -> bv_swrap 32 (x + 18446744073709535436) = x - 16180.
Proof.
  intros x Hx. replace (x + 18446744073709535436) with ((x - 16180) + 4294967296 * 4294967296) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (x - 16180 + 4294967296 * 4294967296 + 2147483648) with ((x - 16180 + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma srl4_small : forall wb, 0 <= wb < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 wb) 4) = Z.shiftr wb 4.
Proof.
  intros wb H. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. rewrite Z.mod_small by lia.
  assert (R : 0 <= Z.shiftr wb 4 < 2^27).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma negw_small : forall wb, -15 <= wb < 0 -> bv_swrap 32 (0 - wb mod 18446744073709551616) = - wb.
Proof.
  intros wb H.
  assert (E : wb mod 18446744073709551616 = wb + 18446744073709551616).
  { rewrite <- (Z_mod_plus_full wb 1). rewrite Z.mod_small by lia. lia. }
  rewrite E. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (0 - (wb + 18446744073709551616) + 2147483648) with ((- wb + 2147483648) + (-4294967296) * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma zx32_small : forall e, 0 <= e < 2^32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e He. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section Ir2U.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.

   
  Definition ir2_frame (m : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
    rw_cells psegsUS m (sp + -48) [CB 8 j0; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].
   
  Definition ir_frame (m : word -> option byte) (x1 x8 x9 x18 : word) : Prop :=
    rw_cells psegsUS m (sp + -32) [C8 x18; C8 x9; C8 x8; C8 x1].

   
  Definition ir2_pre (m : word -> option byte) (za zf mode : Z) : Prop :=
    stk psegsUS m lo sp /\ mem_inv psegsUS m
    /\ rw_cells psegsUS m (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsUS m (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsUS m (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsUS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)]
    /\ 0 < za < 2^64 /\ 0 < zf < 2^64 /\ 16180 <= mode <= 16211.

   
  Definition ir2_mid (m m' : word -> option byte) (j0 : list byte) (x1 x8 x9 x18 x19 : word) (za zf mode : Z) : Prop :=
    munch [(sp - 48, sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (sp + -48)
    /\ ir2_frame m' j0 x1 x8 x9 x18 x19
    /\ rw_cells psegsUS m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsUS m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsUS m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsUS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)].

   
  Definition ir_mid (m m' : word -> option byte) (x1 x8 x9 x18 : word) (za zf mode : Z) : Prop :=
    munch [(sp - 32, sp)] m m' /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo (sp + -32)
    /\ ir_frame m' x1 x8 x9 x18
    /\ rw_cells psegsUS m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsUS m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsUS m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsUS m' S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)].

   
  Local Ltac ir2_prologue m ST :=
    unfold U_IR2, ir2_frame in *;
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA';
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
    let MU := fresh "MU" in let WM := fresh "WM" in
    pose proof (munch_refl [(sp - 48, sp)] m) as MU; pose proof (wmono_refl psegsUS m) as WM;
    zstep; carve_frame 48%nat ST; do 5 zstep;
    zstep; brf;
    zstep; rewrite (land7_mod8 pv) by lia; zstep; brf;
    zstep; zstep; brf;
    zstep; zstep; brf;
    zstep; zstep; brf;
    zstep; rewrite (land7_mod8 S) by lia; zstep; brf;
    zstep; zstep; brf.

  Local Ltac ir2_fin K :=
    lazymatch goal with H : rw_cells psegsUS _ (sp + -48) _ |- _ =>
      eapply K; unfold ir2_mid, ir2_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "LEFT" G end]
    end.

   
  Lemma ir2_enter_ok : forall (Q : machine_state -> Prop) (m : word -> option byte) (wb wr w : Z) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> ir2_wb wb = (false, wr, w) -> (w = 0 \/ 8 <= w <= 15) ->
    (forall (m' : word -> option byte) (j0 : list byte) (z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegsUS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv)
                  (Z_to_bv 64 w) z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_WIN) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR OK WOK K.
    unfold U_IR2_WIN in *.
    ir2_prologue m ST.
     
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off mode) by lia. brf.
     
    zstep. unfold ir2_wb in OK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in OK. cbv beta iota zeta in OK.
      assert (Ew : (wb <? -15) = false /\ wr = 0 /\ w = - wb) by (repeat split; congruence).
      destruct Ew as (EB & -> & ->). clear OK.
       
      apply Z.ltb_ge in EB. zstep. zstep. br_f B1. zstep. zstep.
      rewrite (negw_small wb) by lia.
      zstep. zstep. zstep. br_f B2. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in OK. cbv beta iota zeta in OK.
      assert (Ew : wr = Z.shiftr wb 4 + 5 /\ w = (if wb <? 48 then Z.land wb 15 else wb)) by (split; congruence).
      destruct Ew as (-> & ->). clear OK.
       
      zstep. zstep. rewrite (srl4_small wb) by lia. zstep.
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
    ir2_pre m za zf mode -> -2^31 <= wb < 2^31 -> ~ ir2_ok wb ->
    (forall (m' : word -> option byte) (j0 : list byte) (z9 z11 z12 z13 : word),
       ir2_mid m m' j0 x1 x8 x9 x18 x19 za zf mode ->
       evt psegsUS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) z9 (Z_to_bv 64 pv)
                  z11 z12 z13 (Z_to_bv 64 zf) x15 x16 x17 x18 x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_ERR) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 wb) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) WR NOK K.
    unfold U_IR2_ERR in *.
    ir2_prologue m ST.
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off mode) by lia. brf.
    zstep. unfold ir2_ok, ir2_wb in NOK. destruct (Z_lt_le_dec wb 0) as [WN|WP].
    - br_t BN. clear BN. rewrite (proj2 (Z.ltb_lt _ _) WN) in NOK.
      zstep. zstep. destruct (Z_lt_le_dec wb (-15)) as [W15|W15].
      + br_t B1. ir2_fin K.
      + br_f B1. rewrite (proj2 (Z.ltb_ge _ _) W15) in NOK. cbv beta iota zeta in NOK.
        assert (WS : 1 <= - wb <= 7).
        { destruct (Z_le_gt_dec 8 (- wb)) as [G|G]; [exfalso; apply NOK; split; [reflexivity| right; lia]| lia]. }
        zstep. zstep. rewrite (negw_small wb) by lia.
        zstep. zstep. zstep. br_t B2. zstep. br_f B3. ir2_fin K.
    - br_f BP. clear BP. rewrite (proj2 (Z.ltb_ge _ _) WP) in NOK.
      zstep. zstep. rewrite (srl4_small wb) by lia. zstep.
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
    stk psegsUS m lo (sp + -48) -> mem_inv psegsUS m -> ir2_frame m j0 x1 x8 x9 x18 x19 ->
    (stk psegsUS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_IR2_ERR) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR K. unfold U_IR2_ERR, ir2_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 6 zstep. release_frame FR ST sp. zstep. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

   
  Definition ir2_frees (W w wbits : Z) : Prop := W <> 0 /\ wbits <> w.

   
  Lemma ir2_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W w wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsUS m (S + 68) [C4 (Z_to_bv 64 wbits)] -> rw_cells psegsUS m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= w <= 15 ->
    (forall z13 : word, ~ ir2_frees W w wbits ->
       evt psegsUS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_SET) fc None m (seg_rom psegsUS))) ->
    (forall z13 : word, ir2_frees W w wbits ->
       evt psegsUS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) z13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_FREE) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2_WIN) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CWB CW WR WBR WWR KK KF. unfold U_IR2_WIN in *.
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
    rw_cells psegsUS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 U_IR2_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W) (Z_to_bv 64 W)
               (Z_to_bv 64 opq) (Z_to_bv 64 U_ZFREE_HOOK) x15 x16 x17 (Z_to_bv 64 pv) (Z_to_bv 64 w) x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_ZFREE_HOOK) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) (Z_to_bv 64 W) x13
               (Z_to_bv 64 U_ZFREE_HOOK) x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2_FREE) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold U_IR2_FREE, U_IR2_RA_ZF, U_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "FREECALL" G end].
  Qed.

   
  Lemma ir2_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (w : Z) (W0 : word)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsUS m (S + 88) [C8 W0] -> mem_inv psegsUS m ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegsUS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
                  (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR2_SET) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 S) x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 pv) (Z_to_bv 64 w) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 U_IR2_RA_ZF)) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CW MI K. unfold U_IR2_RA_ZF, U_IR2_SET in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "AFTERFREE" G end].
  Qed.

  

  Lemma ir2_set : forall (Q : machine_state -> Prop) (m : word -> option byte) (w wr : Z) (j0 : list byte)
      (v16 v20 v64 v68 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y18 y19 : word),
    stk psegsUS m lo (sp + -48) -> mem_inv psegsUS m -> ir2_frame m j0 x1 x8 x9 x18 x19 ->
    rw_cells psegsUS m (S + 16) [C4 v16] -> rw_cells psegsUS m (S + 20) [C4 v20] ->
    rw_cells psegsUS m (S + 64) [C4 v64] -> rw_cells psegsUS m (S + 68) [C4 v68] ->
    (forall (m' : word -> option byte),
       munch [(S + 16, S + 24); (S + 64, S + 72)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' (S + 16) [C4 (Z_to_bv 64 wr)] -> rw_cells psegsUS m' (S + 20) [C4 (Z_to_bv 64 wr)] ->
       rw_cells psegsUS m' (S + 64) [C4 (Z_to_bv 64 w)] -> rw_cells psegsUS m' (S + 68) [C4 (Z_to_bv 64 w)] ->
       evt psegsUS Q
         (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 w) x12 x13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 S) (Z_to_bv 64 wr) (Z_to_bv 64 pv) (Z_to_bv 64 w)
               x12 x13 x14 x15 x16 x17 y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR2_SET) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR C16 C20 C64 C68 K.
    unfold U_IR2_SET, U_IR, ir2_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 16, S + 24); (S + 64, S + 72)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. zstep. zstep. zstep.
     
    do 5 zstep. release_frame FR ST sp. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "IR2SET" G end].
  Qed.

   
   

  Local Ltac ir_fin K :=
    lazymatch goal with H : rw_cells psegsUS _ (sp + -32) _ |- _ =>
      eapply K; unfold ir_mid, ir_frame;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "IRLEFT" G end]
    end.

  

  Lemma ir_enter : forall (Q : machine_state -> Prop) (m : word -> option byte) (za zf mode : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    ir2_pre m za zf mode ->
    (forall (m' : word -> option byte) (z11 z13 : word),
       ir_mid m m' x1 x8 x9 x18 za zf mode ->
       evt psegsUS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) (Z_to_bv 64 (-2))
                  z11 (Z_to_bv 64 zf) z13 x14 x15 x16 x17 (Z_to_bv 64 S) x19
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR_WIN) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR) K.
    unfold U_IR, U_IR_WIN, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. carve_frame 32%nat ST. do 4 zstep.
    zstep. zstep. zstep. brf.
     
    zstep. rewrite (land7_mod8 pv) by lia. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. rewrite (land7_mod8 S) by lia. zstep. brf.
    zstep. zstep. brt.
     
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off mode) by lia. brf.
    ir_fin K.
  Qed.

   
  Definition ir_frees (W rb wbits : Z) : Prop := wbits <> rb /\ W <> 0.

  

  Lemma ir_win : forall (Q : machine_state -> Prop) (m : word -> option byte) (W rb wbits : Z)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsUS m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegsUS m (S + 68) [C4 (Z_to_bv 64 wbits)] ->
    rw_cells psegsUS m (S + 88) [C8 (Z_to_bv 64 W)] ->
    0 <= W < 2^64 -> 0 <= wbits < 2^31 -> 0 <= rb < 2^31 -> mem_inv psegsUS m ->
    (forall (m' : word -> option byte) (z11 : word), ~ ir_frees W rb wbits ->
       munch [(S + 68, S + 72)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (S + 68) [C4 (Z_to_bv 64 rb)] ->
       evt psegsUS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 z11 x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR_BODY) fc None m' (seg_rom psegsUS))) ->
    (ir_frees W rb wbits ->
       evt psegsUS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 (Z_to_bv 64 W) x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR_FREE) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR_WIN) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CRB CWB CW WR WBR RBR MI KK KF. unfold U_IR_WIN, U_IR_BODY, U_IR_FREE in *.
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 68, S + 72)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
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
    rw_cells psegsUS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 U_IR_RA_ZF) x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 opq) (Z_to_bv 64 W)
               (Z_to_bv 64 U_ZFREE_HOOK) x13 x14 x15 x16 x17 (Z_to_bv 64 S) x19 x20
               x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_ZFREE_HOOK) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 x10 (Z_to_bv 64 W) (Z_to_bv 64 U_ZFREE_HOOK) x13 x14
               x15 x16 x17 (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR_FREE) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros COP K. unfold U_IR_FREE, U_IR_RA_ZF, U_ZFREE_HOOK in *.
    destruct PV as (PV0 & PV8 & PVH).
     
    zstep. zstep.
    first [exact K| rewrite ret_pc_even by (first [reflexivity| cbn; lia| lia]); exact K
          | match goal with |- ?G => idtac "IRFREECALL" G end].
  Qed.

   
  Lemma ir_after_free : forall (Q : machine_state -> Prop) (m : word -> option byte) (rb : Z) (W0 v68 : word)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    rw_cells psegsUS m (S + 64) [C4 (Z_to_bv 64 rb)] -> rw_cells psegsUS m (S + 68) [C4 v68] ->
    rw_cells psegsUS m (S + 88) [C8 W0] -> 0 <= rb < 2^31 -> mem_inv psegsUS m ->
    (forall m' : word -> option byte,
       munch [(S + 68, S + 72); (S + 88, S + 96)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (S + 68) [C4 (Z_to_bv 64 rb)] -> rw_cells psegsUS m' (S + 88) [C8 (Z_to_bv 64 0)] ->
       evt psegsUS Q
         (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (-2)) x11 x12 (Z_to_bv 64 rb) x14 x15 x16 x17
                  (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_IR_BODY) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (ret_pc (Z_to_bv 64 U_IR_RA_ZF)) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros CRB C68 CW RBR MI K. unfold U_IR_RA_ZF, U_IR_BODY in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 68, S + 72); (S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. zstep. rewrite (sx32_small rb) by lia. zstep. zstep.
    first [eapply K; eassumption | match goal with |- ?G => idtac "IRAFTERFREE" G end].
  Qed.

  

  Definition ir_body_W : list (Z * Z) :=
    [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
     (S + 160, S + 168); (S + 7160, S + 7168);
     (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)].

  

  Lemma ir_body : forall (Q : machine_state -> Prop) (m : word -> option byte) (rqw za zf mode : Z)
      (v8 v16 v24 v32 v48 v56 v72 v80 v96 v104 v120 v128 v160 v7160 p16 p40 p48 p88 p96 : word)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 : word),
    stk psegsUS m lo (sp + -32) -> mem_inv psegsUS m -> ir_frame m x1 x8 x9 x18 ->
    rw_cells psegsUS m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsUS m (pv + 64) [C8 (Z_to_bv 64 za)] ->
    rw_cells psegsUS m (pv + 72) [C8 (Z_to_bv 64 zf)] -> rw_cells psegsUS m S [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 mode)] ->
    rw_cells psegsUS m (S + 20) [C4 (Z_to_bv 64 rqw)] ->
    rw_cells psegsUS m (S + 8) [C8 v8] -> rw_cells psegsUS m (S + 16) [C4 v16] -> rw_cells psegsUS m (S + 24) [C8 v24] ->
    rw_cells psegsUS m (S + 32) [C4 v32] -> rw_cells psegsUS m (S + 48) [C8 v48] -> rw_cells psegsUS m (S + 56) [C8 v56] ->
    rw_cells psegsUS m (S + 72) [C8 v72] -> rw_cells psegsUS m (S + 80) [C4 v80] -> rw_cells psegsUS m (S + 96) [C8 v96] ->
    rw_cells psegsUS m (S + 104) [C4 v104] -> rw_cells psegsUS m (S + 120) [C8 v120] ->
    rw_cells psegsUS m (S + 128) [C8 v128] -> rw_cells psegsUS m (S + 160) [C8 v160] ->
    rw_cells psegsUS m (S + 7160) [C8 v7160] ->
    rw_cells psegsUS m (pv + 16) [C8 p16] -> rw_cells psegsUS m (pv + 40) [C8 p40] -> rw_cells psegsUS m (pv + 48) [C8 p48] ->
    rw_cells psegsUS m (pv + 88) [C4 p88] -> rw_cells psegsUS m (pv + 96) [C8 p96] ->
    0 < za < 2^64 -> 0 < zf < 2^64 -> 16180 <= mode <= 16211 -> 0 <= rqw < 2^31 ->
    pv + 112 <= S \/ S + 7176 <= pv ->
    (forall (m' : word -> option byte) (z11 z12 z13 z14 z15 : word),
       munch ((sp - 32, sp) :: ir_body_W) m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' (S + 8) [C8 (Z_to_bv 64 16180)] -> rw_cells psegsUS m' (S + 16) [C4 (Z_to_bv 64 rqw)] ->
       rw_cells psegsUS m' (S + 24) [C8 (Z_to_bv 64 18446744069414584320)] ->
       rw_cells psegsUS m' (S + 32) [C4 (Z_to_bv 64 32768)] ->
       rw_cells psegsUS m' (S + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (S + 56) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsUS m' (S + 72) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (S + 80) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsUS m' (S + 96) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (S + 104) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsUS m' (S + 120) [C8 (Z_to_bv 64 (S + 1384))] -> rw_cells psegsUS m' (S + 128) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegsUS m' (S + 160) [C8 (Z_to_bv 64 (S + 1384))] ->
       rw_cells psegsUS m' (S + 7160) [C8 (Z_to_bv 64 18446744069414584321)] ->
       rw_cells psegsUS m' (pv + 16) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (pv + 40) [C8 (Z_to_bv 64 0)] ->
       rw_cells psegsUS m' (pv + 48) [C8 (Z_to_bv 64 0)] -> rw_cells psegsUS m' (pv + 88) [C4 (Z_to_bv 64 0)] ->
       rw_cells psegsUS m' (pv + 96) [C8 (if rqw =? 0 then p96 else Z_to_bv 64 (Z.land rqw 1))] ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 z14 z15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -32)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 (-16180)) x10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 S) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_IR_BODY) fc None m (seg_rom psegsUS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y1.
    intros ST MI FR ZS ZA ZF CS0 C20 C8 C16 C24 C32 C48 C56 C72 C80 C96 C104 C120 C128 C160 C7160 P16 P40 P48 P88 P96
      ZAR ZFR MR RQR PVS K.
    unfold U_IR_BODY, ir_body_W, ir_frame in *.
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH).
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 32, sp); (S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84);
                            (S + 96, S + 108); (S + 120, S + 136); (S + 160, S + 168); (S + 7160, S + 7168);
                            (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)] m) as MU.
    pose proof (wmono_refl psegsUS m) as WM.
     
    zstep. rewrite (sx32_small rqw) by lia. zstep. zstep. zstep. zstep. zstep. brf.
     
    zstep. zstep. brf.
    zstep. zstep. brf.
    zstep. rewrite (land7_mod8 S) by lia. zstep. brf.
    zstep. zstep. brf.
     
    zstep. rewrite (sx32_small mode) by lia. zstep.
    first [rewrite (mode_off mode) by lia | match goal with |- context [bv_swrap 32 ?x] => idtac "ADDW" x end].
    zstep. zstep. brf.
     
    zstep. zstep. zstep. rewrite (zx32_small rqw) by lia.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec rqw 0) as [W0|W0].
    - br_t B. rewrite (proj2 (Z.eqb_eq _ _) W0) in K. cbv beta iota in K.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRBODY0" G end].
    - br_f B. rewrite (proj2 (Z.eqb_neq _ _) W0) in K. cbv beta iota in K.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      do 4 zstep. release_frame FR ST sp. zstep. zstep.
      apply evt_done.
      first [eapply K; eassumption | match goal with |- ?G => idtac "IRBODY1" G end].
  Qed.
End Ir2U.
