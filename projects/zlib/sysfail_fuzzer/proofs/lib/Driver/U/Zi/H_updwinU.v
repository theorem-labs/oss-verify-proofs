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

Definition U_UW : Z := AddrUS.f_updatewindow.
Definition U_UW_RA_ZA : Z := (addr! (AddrUS.f_updatewindow + 0x70)).     
Definition U_UW_WIN : Z := (addr! (AddrUS.f_updatewindow + 0x78)).       
Definition U_UW_RA_MF : Z := (addr! (AddrUS.f_updatewindow + 0x150)).    
Definition U_UW_RA_M1 : Z := (addr! (AddrUS.f_updatewindow + 0xd4)).     
Definition U_UW_RA_M2 : Z := (addr! (AddrUS.f_updatewindow + 0x104)).    
Definition U_UW_EXIT : Z := (addr! (AddrUS.f_updatewindow + 0x160)).     
Definition U_UW_FULL : Z := (addr! (AddrUS.f_updatewindow + 0x13c)).     
Definition U_UW_PART : Z := (addr! (AddrUS.f_updatewindow + 0x84)).      
Definition U_ZALLOC_HOOK : Z := AddrUS.f_fa_zalloc_hook.
Definition U_MEMCPY_UW : Z := AddrUS.f_memcpy.

 
Lemma shl1_swrap : forall w, 0 <= w < 31 -> bv_swrap 32 (Z.shiftl 1 (w mod 32)) = 2 ^ w.
Proof.
  intros w Hw. rewrite Z.mod_small by lia. rewrite Z.shiftl_1_l.
  assert (P : 1 <= 2 ^ w <= 2 ^ 30) by (split; [pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  change (2 ^ 30) with 1073741824 in P. rewrite Z.mod_small by lia. lia.
Qed.

Lemma zx32_lit : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma lxor_ones64 : forall a, 0 <= a < 2^64 -> Z.lxor a 18446744073709551615 = 18446744073709551615 - a.
Proof.
  intros a Ha.
  assert (E : Z.lxor a 18446744073709551615 = Z.land (Z.lxor a (-1)) (Z.ones 64)).
  { apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, !Z.lxor_spec, Z.bits_m1 by lia.
    change 18446744073709551615 with (Z.ones 64).
    destruct (Z_lt_ge_dec n 64) as [L|G].
    - rewrite Z.ones_spec_low by lia. destruct (Z.testbit a n); reflexivity.
    - rewrite Z.ones_spec_high by lia.
      assert (TB : Z.testbit a n = false).
      { destruct (Z.eq_dec a 0) as [->|NZ]; [apply Z.testbit_0_l|].
        apply Z.bits_above_log2; [lia|]. assert (Z.log2 a < 64) by (apply Z.log2_lt_pow2; lia). lia. }
      rewrite TB. reflexivity. }
  rewrite E, Z.land_ones by lia. rewrite Z.lxor_m1_r. unfold Z.lnot.
  rewrite <- (Z.mod_add _ 1) by lia. rewrite Z.mod_small by lia. lia.
Qed.

 
Lemma nullx_ok : forall e c, 0 <= c < e ->
  Z.lxor (Z.b2z (0 <? e)) (Z.b2z (Z.lxor e c <? 1)) = 1.
Proof.
  intros e c H. replace (0 <? e) with true by (symmetry; apply Z.ltb_lt; lia).
  replace (Z.lxor e c <? 1) with false; [reflexivity|].
  symmetry. apply Z.ltb_ge.
  assert (N0 : 0 <= Z.lxor e c) by (apply Z.lxor_nonneg; lia).
  assert (NZ : Z.lxor e c <> 0) by (rewrite Z.lxor_eq_0_iff; lia). lia.
Qed.

 
Lemma andmask_eq : forall x y, 0 <= x < 2^64 -> 0 <= y ->
  Z.land ((Z.b2z (Z.lxor x y <? 1) + -1) mod 18446744073709551616) x = if x =? y then 0 else x.
Proof.
  intros x y Hx Hy. destruct (Z.eqb_spec x y) as [->|NE].
  - rewrite Z.lxor_nilpotent. reflexivity.
  - replace (Z.lxor x y <? 1) with false.
    + change ((Z.b2z false + -1) mod 18446744073709551616) with (Z.ones 64).
      rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. lia.
    + symmetry. apply Z.ltb_ge.
      assert (N0 : 0 <= Z.lxor x y) by (apply Z.lxor_nonneg; lia).
      assert (NZ : Z.lxor x y <> 0) by (rewrite Z.lxor_eq_0_iff; exact NE). lia.
Qed.

 
Lemma rw_cells_reshape : forall m A cs1 cs2, rw_cells psegsUS m A cs1 -> cells_bytes cs2 = cells_bytes cs1 ->
  cells_size cs2 = cells_size cs1 -> cells_wf cs2 -> rw_cells psegsUS m A cs2.
Proof.
  intros m A cs1 cs2 [[W1 B1] WR] EB ES W2. split; [split; [exact W2| rewrite EB; exact B1]| rewrite ES; exact WR].
Qed.

 
Lemma nullx_ok1 : forall e c, 0 <= c < e -> Z.lxor 1 (Z.b2z (Z.lxor e c <? 1)) = 1.
Proof.
  intros e c H. replace (Z.lxor e c <? 1) with false; [reflexivity|].
  symmetry. apply Z.ltb_ge.
  assert (N0 : 0 <= Z.lxor e c) by (apply Z.lxor_nonneg; lia).
  assert (NZ : Z.lxor e c <> 0) by (rewrite Z.lxor_eq_0_iff; lia). lia.
Qed.



Definition uw_cells (wbits wsize whave wnext : Z) (pad : list byte) (win : Z) : list cell :=
  [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 wsize); C4 (Z_to_bv 64 whave); C4 (Z_to_bv 64 wnext); CB 4 pad;
   C8 (Z_to_bv 64 win)].

Section UpdWinU.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 64 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
   
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.
   
  Variable pad : list byte.

   
  Definition uw_frame (m : word -> option byte) (junk : list byte) (x1 x8 x9 x18 x19 x20 x21 : word) : Prop :=
    rw_cells psegsUS m (sp + -64) [CB 8 junk; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

   
  Lemma uwU_enter0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext : Z) (opq : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsUS m lo sp -> mem_inv psegsUS m ->
    rw_cells psegsUS m (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsUS m (pv + 64) [C8 (Z_to_bv 64 U_ZALLOC_HOOK)] ->
    rw_cells psegsUS m (pv + 80) [C8 (Z_to_bv 64 opq)] ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad 0) ->
    0 <= wbits < 31 -> 0 <= opq < 2^64 -> 0 <= e < 2^64 -> 0 <= copy < 2^64 ->
    (forall (m' : word -> option byte) (junk : list byte),
       munch [(sp - 64, sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (sp + -64) ->
       uw_frame m' junk x1 x8 x9 x18 x19 x20 x21 ->
       rw_cells psegsUS m' (pv + 56) [C8 (Z_to_bv 64 S)] -> rw_cells psegsUS m' (pv + 64) [C8 (Z_to_bv 64 U_ZALLOC_HOOK)] ->
       rw_cells psegsUS m' (pv + 80) [C8 (Z_to_bv 64 opq)] ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits wsize whave wnext pad 0) ->
       evt psegsUS Q
         (MS (mkR (Z_to_bv 64 U_UW_RA_ZA) (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 e) (Z_to_bv 64 copy)
                  (Z_to_bv 64 opq) (Z_to_bv 64 (2 ^ wbits)) (Z_to_bv 64 1) (Z_to_bv 64 U_ZALLOC_HOOK) x14 x15 x16 x17
                  (Z_to_bv 64 1) (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_ZALLOC_HOOK) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_UW) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros ST MI ZS ZA ZO WC WB OP EB CB K. unfold U_UW, U_UW_RA_ZA, U_ZALLOC_HOOK, uw_frame, uw_cells in *.
    destruct PV as (PV0 & PV8 & PVH). destruct SS as (S0 & S8 & SH). pose proof PVA as PVA'. pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 64%nat ST. do 9 zstep.
    zstep. rewrite (land7_mod8 pv) by lia. zstep. brf.
    zstep. zstep. brf.
    zstep. rewrite (land7_mod8 S) by lia. zstep. brf.
    zstep. zstep. zstep. brf.
    zstep. zstep. zstep. rewrite (sx32_small wbits) by lia. brf.
    do 6 zstep. rewrite (shl1_swrap wbits) by lia. try rewrite ret_pc_even by (cbn; lia).
    lazymatch goal with H : rw_cells psegsUS _ (sp + -64) _ |- _ => rename H into FR end.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR| exact ZS| exact ZA| exact ZO| exact WC].
  Qed.

   
  Lemma uwU_enterW : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext W : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    stk psegsUS m lo sp -> mem_inv psegsUS m ->
    rw_cells psegsUS m (pv + 56) [C8 (Z_to_bv 64 S)] ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
    0 < W < 2^64 -> 0 <= e < 2^64 -> 0 <= copy < 2^64 ->
    (forall (m' : word -> option byte) (junk : list byte),
       munch [(sp - 64, sp)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (sp + -64) ->
       uw_frame m' junk x1 x8 x9 x18 x19 x20 x21 ->
       rw_cells psegsUS m' (pv + 56) [C8 (Z_to_bv 64 S)] ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
       evt psegsUS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 (Z_to_bv 64 e) (Z_to_bv 64 copy)
                  (Z_to_bv 64 W) (Z_to_bv 64 e) (Z_to_bv 64 pv) x13 x14 x15 x16 x17
                  x18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 U_UW_WIN) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 e) (Z_to_bv 64 copy) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 U_UW) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros ST MI ZS WC WR EB CB K. unfold U_UW, U_UW_WIN, uw_frame, uw_cells in *.
    destruct PV as (PV0 & PV8 & PVH). destruct SS as (S0 & S8 & SH). pose proof PVA as PVA'. pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 64, sp)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. carve_frame 64%nat ST. do 9 zstep.
    zstep. rewrite (land7_mod8 pv) by lia. zstep. brf.
    zstep. zstep. brf.
    zstep. rewrite (land7_mod8 S) by lia. zstep. brf.
    zstep. zstep. zstep. brt.
    lazymatch goal with H : rw_cells psegsUS _ (sp + -64) _ |- _ => rename H into FR end.
    eapply K; [exact MU| exact WM| assumption| exact ST| exact FR| exact ZS| exact WC].
  Qed.

   
  Lemma uwU_exit : forall (Q : machine_state -> Prop) (m : word -> option byte) (rv : Z) (junk : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y9 y10 y19 y20 y21 : word),
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> uw_frame m junk x1 x8 x9 x18 x19 x20 x21 ->
    (stk psegsUS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 rv) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) x3 x4 x5 x6 x7 y8 y9 y10 x11 x12 x13 x14 x15 x16 x17
               (Z_to_bv 64 rv) y19 y20 y21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 U_UW_EXIT) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y21. intros ST MI FR K. unfold U_UW_EXIT, uw_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 9 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.

   
  Lemma uwU_za0 : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext : Z) (junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> uw_frame m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad 0) ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits wsize whave wnext pad 0) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 1) (Z_to_bv 64 S) x20 x21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_RA_ZA) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros ST MI FR WC K. unfold U_UW_RA_ZA, uw_frame, uw_cells in *.
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. brt.
    eapply uwU_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

   
  Lemma uwU_zaW : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < W < 2^64 ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad 0) ->
    (forall m' : word -> option byte,
       munch [(S + 88, S + 96)] m m' -> wmono psegsUS m m' ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
       evt psegsUS Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
                  (Z_to_bv 64 1) (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 U_UW_WIN) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 1) (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_RA_ZA) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros WR WC K. unfold U_UW_RA_ZA, U_UW_WIN, uw_cells in *.
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. brf.
    eapply K; assumption.
  Qed.

   
  Lemma uwU_win_full : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < wsize < 2^31 -> wsize <= copy < 2^64 ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 (Z_to_bv 64 wsize) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_FULL) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_WIN) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros WSZ CP WC K. unfold U_UW_WIN, U_UW_FULL, uw_cells in *.
    destruct SS as (S0 & S8 & SH).
    zstep. rewrite (sx32_small wsize) by lia. zstep. brf. zstep. brt. exact K.
  Qed.

  Lemma uwU_win_part : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < wsize < 2^31 -> 0 <= copy < wsize ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 (Z_to_bv 64 wsize) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_PART) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_WIN) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros WSZ CP WC K. unfold U_UW_WIN, U_UW_PART, uw_cells in *.
    destruct SS as (S0 & S8 & SH).
    zstep. rewrite (sx32_small wsize) by lia. zstep. brf. zstep. brf. exact K.
  Qed.

  

  Lemma uwU_win_norm : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 <= wbits < 31 -> 0 <= copy < 2^64 -> 0 <= whave < 2^32 -> 0 <= wnext < 2^32 -> mem_inv psegsUS m ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits 0 whave wnext pad W) ->
    (forall m' : word -> option byte,
       munch [(S + 72, S + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits (2 ^ wbits) 0 0 pad W) ->
       (2 ^ wbits <= copy ->
        evt psegsUS Q
          (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 wbits)
                   (Z_to_bv 64 (2 ^ wbits)) y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (Z_to_bv 64 U_UW_FULL) fc None m' (seg_rom psegsUS)))
       /\ (copy < 2 ^ wbits ->
        evt psegsUS Q
          (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) (Z_to_bv 64 wbits)
                   (Z_to_bv 64 (2 ^ wbits)) y13 y14 y15 y16 y17 y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
              F (Z_to_bv 64 U_UW_PART) fc None m' (seg_rom psegsUS)))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_WIN) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros WB CP WH WN MI WC K. unfold U_UW_WIN, U_UW_FULL, U_UW_PART, uw_cells in *.
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 72, S + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. brv. zstep. rewrite (sx32_small wbits) by lia. zstep. zstep. brf.
    zstep. zstep. rewrite (shl1_swrap wbits) by lia. zstep.
     
    zstep. zstep.
    destruct (K _ MU WM MI WC) as [KF KP].
    assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 30) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
    change (2 ^ 30) with 1073741824 in P2.
    zstep. destruct (Z_lt_ge_dec copy (2 ^ wbits)) as [CL|CG].
    - brt. exact (KP CL).
    - brf. apply KF. lia.
  Qed.

   
  Lemma uwU_full_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wsize W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < wsize < 2^31 -> wsize < e < 2^64 -> 0 <= copy < 2^64 -> 0 < W < 2^64 ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 U_UW_RA_MF) (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W)
               (Z_to_bv 64 (e - wsize)) (Z_to_bv 64 wsize) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_MEMCPY_UW) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 (Z_to_bv 64 wsize) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_FULL) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros WSZ EW CP WR K. unfold U_UW_FULL, U_UW_RA_MF, U_MEMCPY_UW in *.
    zstep. zstep. rewrite (Z.mod_small wsize 4294967296) by lia.
    zstep. brf. zstep. zstep. exact K.
  Qed.

   
  Lemma uwU_part_call : forall (Q : machine_state -> Prop) (m : word -> option byte) (e copy wbits wsize whave wnext W : Z)
      (y1 y3 y4 y5 y6 y7 y11 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 <= wnext <= wsize -> wsize < 2^31 -> 0 <= copy < wsize -> copy < e < 2^64 -> 0 < W -> W + wsize <= 2^47 ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 U_UW_RA_M1) (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 (W + wnext))
               (Z_to_bv 64 (e - copy)) (Z_to_bv 64 (Z.min (wsize - wnext) copy)) (Z_to_bv 64 1) y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 (Z.min (wsize - wnext) copy)) (Z_to_bv 64 1)
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_MEMCPY_UW) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) (Z_to_bv 64 W) y11 (Z_to_bv 64 wsize) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_UW_PART) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros WN WSZ CP EC WR WH WC K. unfold U_UW_PART, U_UW_RA_M1, U_MEMCPY_UW, uw_cells in *.
    destruct SS as (S0 & S8 & SH).
    zstep. rewrite (zx32_lit wnext) by lia. zstep. try rewrite Z_to_bv_unsigned, (bv_wrap_small 64 wnext) by (unfold bv_modulus; lia).
    rewrite (swrap32_small (wsize - wnext)) by lia.
    zstep. zstep.
    destruct (Z_lt_ge_dec (wsize - wnext) copy) as [DL|DG].
    - brt. rewrite (Z.min_l (wsize - wnext) copy) in K by lia.
      zstep. rewrite (lxor_ones64 W) by lia. zstep. brf.
      zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia.
      zstep. brf. zstep. zstep. zstep. zstep. zstep.
      rewrite (nullx_ok e copy) by lia. brv.
      zstep. zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small (wsize - wnext) 4294967296) by lia.
      replace (0 <? e) with true by (symmetry; apply Z.ltb_lt; lia). exact K.
    - brf. zstep. rewrite (Z.min_r (wsize - wnext) copy) in K by lia.
      zstep. rewrite (lxor_ones64 W) by lia. zstep. brf.
      zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia.
      zstep. brf. zstep. zstep. zstep. zstep. zstep.
      rewrite (nullx_ok e copy) by lia. brv.
      zstep. zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small copy 4294967296) by lia.
      replace (0 <? e) with true by (symmetry; apply Z.ltb_lt; lia). exact K.
  Qed.

   
  Lemma uwU_full_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (wbits wsize whave wnext W : Z) (junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (e copy : Z),
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> uw_frame m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) -> 0 <= wsize < 2^31 ->
    (forall m' : word -> option byte,
       munch [(S + 76, S + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits wsize wsize 0 pad W) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_UW_RA_MF)) fc None m (seg_rom psegsUS)).
  Proof.
    intros until copy. intros ST MI FR WC WSZ K. unfold U_UW_RA_MF, uw_frame, uw_cells in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 76, S + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. rewrite (sx32_small wsize) by lia. zstep. zstep.
    eapply uwU_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

   
  Lemma uwU_m2_ret : forall (Q : machine_state -> Prop) (m : word -> option byte) (wbits wsize whave wnext W c2 : Z) (junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (e : Z),
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> uw_frame m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) -> 0 <= wsize < 2^31 -> 0 <= c2 < 2^32 ->
    (forall m' : word -> option byte,
       munch [(S + 76, S + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits wsize wsize c2 pad W) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 c2) y10 y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_UW_RA_M2)) fc None m (seg_rom psegsUS)).
  Proof.
    intros until e. intros ST MI FR WC WSZ C2 K. unfold U_UW_RA_M2, uw_frame, uw_cells in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 76, S + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. zstep. rewrite (sx32_small wsize) by lia. zstep. zstep. zstep.
    eapply uwU_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

  

  Lemma uwU_m1_done : forall (Q : machine_state -> Prop) (m : word -> option byte) (wbits wsize whave wnext W copy : Z) (junk : list byte)
      (x1 x8 x9 x18 x19 x20 x21 : word)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word) (e : Z),
    stk psegsUS m lo (sp + -64) -> mem_inv psegsUS m -> uw_frame m junk x1 x8 x9 x18 x19 x20 x21 ->
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
    0 <= wnext <= wsize -> 0 <= whave <= wsize -> wsize < 2^31 -> 0 <= copy <= wsize - wnext ->
    (forall (m' : word -> option byte) (z11 z12 z13 : word),
       munch [(S + 76, S + 88)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo sp ->
       rw_cells psegsUS m' (S + 68) (uw_cells wbits wsize (if whave <? wsize then whave + copy else whave)
                                            (if wnext + copy =? wsize then 0 else wnext + copy) pad W) ->
       Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) z11 z12 z13 y14 y15 y16 y17
                 x18 x19 x20 x21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 copy) y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_UW_RA_M1)) fc None m (seg_rom psegsUS)).
  Proof.
    intros until e. intros ST MI FR WC WN WH WSZ CP K. unfold U_UW_RA_M1, uw_frame, uw_cells in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH). pose proof SA as SA'.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(S + 76, S + 88)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
    zstep. brt. zstep. rewrite (sx32_small wnext) by lia. zstep. rewrite (sx32_small wsize) by lia.
    zstep. rewrite (sx32_small whave) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (swrap32_small (wnext + copy)) by lia. rewrite (Z.mod_small (wnext + copy) 18446744073709551616) by lia.
    rewrite (andmask_eq (wnext + copy) wsize) by lia.
    zstep. zstep. zstep.
    destruct (Z_lt_ge_dec whave wsize) as [HL|HG].
    - brf. zstep. zstep. zstep.
      replace (whave <? wsize) with true in K by (symmetry; apply Z.ltb_lt; lia).
      eapply uwU_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
    - brt.
      replace (whave <? wsize) with false in K by (symmetry; apply Z.ltb_ge; lia).
      eapply uwU_exit; [exact ST| assumption| exact FR|]. intros ST2. apply K; assumption.
  Qed.

  

  Lemma uwU_m1_more : forall (Q : machine_state -> Prop) (m : word -> option byte) (wbits wsize whave wnext W copy e : Z)
      (y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegsUS m (S + 68) (uw_cells wbits wsize whave wnext pad W) ->
    0 <= wnext <= wsize -> wsize < 2^31 -> wsize - wnext < copy < 2^31 -> copy < e < 2^64 -> 0 < W < 2^64 ->
    evt psegsUS Q
      (MS (mkR (Z_to_bv 64 U_UW_RA_M2) (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 (copy - (wsize - wnext)))
               (Z_to_bv 64 W) (Z_to_bv 64 (e - (copy - (wsize - wnext)))) (Z_to_bv 64 (copy - (wsize - wnext))) y13 y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 1)
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 U_MEMCPY_UW) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -64)) y3 y4 y5 y6 y7 (Z_to_bv 64 e) (Z_to_bv 64 copy) y10 y11 y12 y13 y14 y15 y16 y17
               (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 S) (Z_to_bv 64 (wsize - wnext)) (Z_to_bv 64 1)
               y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 U_UW_RA_M1)) fc None m (seg_rom psegsUS)).
  Proof.
    intros until y31. intros WC WN WSZ CP EC WR K. unfold U_UW_RA_M1, U_UW_RA_M2, U_MEMCPY_UW, uw_cells in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    zstep. brf. zstep. rewrite (swrap32_small (copy - (wsize - wnext))) by lia.
    zstep. zstep. rewrite (Z.mod_small (copy - (wsize - wnext)) 4294967296) by lia.
    zstep. brf. zstep. zstep. zstep. zstep.
    rewrite (nullx_ok1 e (copy - (wsize - wnext))) by lia. brv.
    zstep. zstep. zstep. exact K.
  Qed.
End UpdWinU.
