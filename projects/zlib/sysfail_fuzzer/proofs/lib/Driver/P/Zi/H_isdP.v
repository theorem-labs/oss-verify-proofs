(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zi Require H_isdU.         
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require Import H_updwinP.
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



Definition P_ISD : Z := AddrPS.f_inflateSetDictionary.
Definition P_ISD_RA_A1 : Z := (addr! (AddrPS.f_inflateSetDictionary + 0xb8)).    
Definition P_ISD_RA_A2 : Z := (addr! (AddrPS.f_inflateSetDictionary + 0xc4)).    
Definition P_ISD_UW : Z := (addr! (AddrPS.f_inflateSetDictionary + 0xd4)).       
Definition P_ISD_RA_UW : Z := (addr! (AddrPS.f_inflateSetDictionary + 0xe8)).    
Definition P_ISD_EXIT : Z := (addr! (AddrPS.f_inflateSetDictionary + 0x44)).     
Definition P_ADLER32 : Z := AddrPS.f_adler32.



Definition isd_cells14 (strm mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z) : list cell :=
  [C8 (Z_to_bv 64 strm); C4 (Z_to_bv 64 mode); C4 (Z_to_bv 64 last); C4 (Z_to_bv 64 wrap); C4 (Z_to_bv 64 reqwrap);
   C4 (Z_to_bv 64 havedict); C4 (Z_to_bv 64 flags); C4 (Z_to_bv 64 dmax); CB 4 pad; C8 (Z_to_bv 64 check)].

 
Lemma mode_off14 : forall x, 16212 - 2^31 <= x < 16212 + 2^31 -> bv_swrap 32 (x + 18446744073709535404) = x - 16212.
Proof.
  intros x Hx. replace (x + 18446744073709535404) with ((x - 16212) + 4294967296 * 4294967296) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (x - 16212 + 4294967296 * 4294967296 + 2147483648) with ((x - 16212 + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

Section IsdP.
  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).
  Hypothesis LO : lo + 48 <= sp.
  Hypothesis SPH : sp <= 2^47.
  Hypothesis PV : 0 < pv /\ pv mod 8 = 0 /\ pv + 256 <= 2^64.
  Hypothesis SS : 0 < S /\ S mod 8 = 0 /\ S + 7176 <= 2^47.
  Hypothesis PVA : pv + 112 <= lo \/ sp <= pv.
  Hypothesis SA : S + 7176 <= lo.

  Definition isd_frameP (m : word -> option byte) (junk : list byte) (x1 x8 x9 x18 x19 : word) : Prop :=
    rw_cells psegsS m (sp + -48) [CB 8 junk; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

   
  Definition isd_preP (m : word -> option byte) (za zf mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z) : Prop :=
    stk psegsS m lo sp /\ mem_inv psegsS m
    /\ rw_cells psegsS m (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsS m (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsS m (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsS m S (isd_cells14 pv mode last wrap reqwrap havedict flags dmax pad check)
    /\ 0 < za < 2^64 /\ 0 < zf < 2^64 /\ 16180 <= mode <= 16211 /\ -2^31 <= wrap < 2^31
    /\ 0 <= last < 2^32 /\ 0 <= havedict < 2^32 /\ 0 <= flags < 2^32 /\ 0 <= dmax < 2^32 /\ 0 <= check < 2^64.

   
  Definition isd_postP (m m' : word -> option byte) (junk : list byte) (x1 x8 x9 x18 x19 : word)
      (za zf mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z) : Prop :=
    munch [(sp - 48, sp)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (sp + -48)
    /\ isd_frameP m' junk x1 x8 x9 x18 x19
    /\ rw_cells psegsS m' (pv + 56) [C8 (Z_to_bv 64 S)] /\ rw_cells psegsS m' (pv + 64) [C8 (Z_to_bv 64 za)]
    /\ rw_cells psegsS m' (pv + 72) [C8 (Z_to_bv 64 zf)]
    /\ rw_cells psegsS m' S (isd_cells14 pv mode last wrap reqwrap havedict flags dmax pad check).

  Ltac isd_prologueP m ST :=
    unfold P_ISD, isd_frameP, isd_cells14 in *;
    destruct PV as (PV0 & PV8 & PVH); destruct SS as (S0 & S8 & SH); pose proof PVA as PVA'; pose proof SA as SA';
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption);
    let MU := fresh "MU" in let WM := fresh "WM" in
    pose proof (munch_refl [(sp - 48, sp)] m) as MU; pose proof (wmono_refl psegsS m) as WM;
    zstep; carve_frame 48%nat ST; do 5 zstep;
    zstep; zstep; zstep; brf;       
    zstep; zstep; brf;              
    zstep; zstep; brf;              
    zstep; zstep; brf;              
    zstep; zstep; brt.              

  Ltac isd_finP K :=
    lazymatch goal with H : rw_cells psegsS _ (sp + -48) _ |- _ =>
      eapply K; unfold isd_postP, isd_frameP;
      repeat match goal with |- _ /\ _ => split end;
      first [exact H| assumption | match goal with |- ?G => idtac "LEFT" G end]
    end.

   
  Lemma isd_enter_seP : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z) (za zf mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP m za zf mode last wrap reqwrap havedict flags dmax pad check -> 0 < dp < 2^64 -> 0 <= len < 2^64 ->
    wrap <> 0 -> mode <> H_isdU.ISD_DICT ->
    (forall (m' : word -> option byte) (junk : list byte) (z13 z14 z15 : word),
       isd_postP m m' junk x1 x8 x9 x18 x19 za zf mode last wrap reqwrap havedict flags dmax pad check ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 dp) (Z_to_bv 64 len)
                  z13 z14 z15 x16 x17 x18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ISD_EXIT) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR) DPR LNR WNZ MND K.
    unfold P_ISD_EXIT, H_isdU.ISD_DICT in *.
    isd_prologueP m ST.
    zstep. brf.              
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off14 mode) by lia. brf.
    zstep. rewrite (sx32_small wrap) by lia. zstep. brf.
    zstep. zstep. zstep. brt.             
    isd_finP K.
  Qed.

  

  Lemma isd_enter_nullP : forall (Q : machine_state -> Prop) (m : word -> option byte) (len : Z) (za zf mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP m za zf mode last wrap reqwrap havedict flags dmax pad check -> 0 <= len < 2^64 ->
    (forall (m' : word -> option byte) (junk : list byte) (z13 z14 z15 : word),
       isd_postP m m' junk x1 x8 x9 x18 x19 za zf mode last wrap reqwrap havedict flags dmax pad check ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 (Z_to_bv 64 (-2)) (Z_to_bv 64 0) (Z_to_bv 64 len)
                  z13 z14 z15 x16 x17 x18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ISD_EXIT) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 0) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR) LNR K.
    unfold P_ISD_EXIT in *.
    isd_prologueP m ST.
    zstep. brt.              
    isd_finP K.
  Qed.

   
  Lemma isd_enter_dictP : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z) (za zf mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP m za zf mode last wrap reqwrap havedict flags dmax pad check -> 0 < dp < 2^64 -> 0 <= len < 2^64 ->
    mode = H_isdU.ISD_DICT ->
    (forall (m' : word -> option byte) (junk : list byte) (z13 z14 z15 : word),
       isd_postP m m' junk x1 x8 x9 x18 x19 za zf mode last wrap reqwrap havedict flags dmax pad check ->
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_ISD_RA_A1) (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                  (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0) z13 z14 z15 x16 x17 (Z_to_bv 64 len) (Z_to_bv 64 S)
                  x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ADLER32) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR) DPR LNR MD K.
    unfold P_ISD_RA_A1, P_ADLER32, H_isdU.ISD_DICT in *. subst mode.
    isd_prologueP m ST.
    zstep. brf.              
    zstep. try rewrite (sx32_small 16190) by lia. zstep. zstep. zstep. zstep. zstep. first [brv | brf].
    zstep. rewrite (sx32_small wrap) by lia. zstep.
    destruct (Z.eq_dec wrap 0) as [W0|WNZ].
    - subst wrap. first [brv | brt]. zstep. zstep. zstep. first [brv | brf].
      do 6 zstep. isd_finP K.
    - brf. zstep. zstep. zstep. first [brv | brf]. zstep.    
      do 6 zstep. isd_finP K.
  Qed.

   
  Lemma isd_enter_rawP : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z) (za zf mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    isd_preP m za zf mode last wrap reqwrap havedict flags dmax pad check -> 0 < dp < 2^64 -> 0 <= len < 2^64 ->
    wrap = 0 -> mode <> H_isdU.ISD_DICT ->
    (forall (m' : word -> option byte) (junk : list byte) (z10 z13 z14 z15 : word),
       isd_postP m m' junk x1 x8 x9 x18 x19 za zf mode last wrap reqwrap havedict flags dmax pad check ->
       evt psegsS Q
         (MS (mkR x1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 (Z_to_bv 64 pv) x9 z10 (Z_to_bv 64 dp) (Z_to_bv 64 len)
                  z13 z14 z15 x16 x17 x18 (Z_to_bv 64 S) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (Z_to_bv 64 P_ISD_UW) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 pv) (Z_to_bv 64 dp) (Z_to_bv 64 len) x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 P_ISD) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until x31. intros (ST & MI & ZS & ZA & ZF & HC & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR) DPR LNR W0 MND K.
    unfold P_ISD_UW, H_isdU.ISD_DICT in *. subst wrap.
    isd_prologueP m ST.
    zstep. brf.              
    zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep. zstep. zstep.
    rewrite (mode_off14 mode) by lia. brf.
    zstep. zstep. first [brv | brt]. zstep. zstep. zstep. brt.
    isd_finP K.
  Qed.

   
  Lemma isd_ad1P : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z)
      (y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
               (Z_to_bv 64 1) (Z_to_bv 64 dp) (Z_to_bv 64 len) y13 y14 y15 y16 y17 (Z_to_bv 64 len) (Z_to_bv 64 S)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_ADLER32) fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_ISD_RA_A1) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
               (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 len) (Z_to_bv 64 S)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_ISD_RA_A1) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros K. unfold P_ISD_RA_A1, P_ISD_RA_A2, P_ADLER32 in *.
    zstep. zstep. zstep. exact K.
  Qed.

  

  Lemma isd_ad2_badP : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len v pv' mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegsS m S (isd_cells14 pv' mode last wrap reqwrap havedict flags dmax pad check) ->
    0 <= v < 2^64 -> 0 <= check < 2^64 -> v <> check ->
    (forall z13 : word,
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                  (Z_to_bv 64 (-3)) (Z_to_bv 64 dp) (Z_to_bv 64 len) z13 y14 y15 y16 y17 (Z_to_bv 64 len) (Z_to_bv 64 S)
                  y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_ISD_EXIT) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
               (Z_to_bv 64 v) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 len) (Z_to_bv 64 S)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_ISD_RA_A2) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros HC VR CR NE K. unfold P_ISD_RA_A2, P_ISD_EXIT, isd_cells14 in *.
    destruct SS as (S0 & S8 & SH).
    zstep. zstep. zstep. zstep. brt. zstep. zstep. apply K.
  Qed.

  Lemma isd_ad2_okP : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len pv' mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegsS m S (isd_cells14 pv' mode last wrap reqwrap havedict flags dmax pad check) -> 0 <= check < 2^64 ->
    (forall z13 : word,
       evt psegsS Q
         (MS (mkR (Z_to_bv 64 P_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
                  (Z_to_bv 64 check) (Z_to_bv 64 dp) (Z_to_bv 64 len) z13 y14 y15 y16 y17 (Z_to_bv 64 len) (Z_to_bv 64 S)
                  y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_ISD_UW) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_ISD_RA_A2) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) (Z_to_bv 64 dp)
               (Z_to_bv 64 check) y11 y12 y13 y14 y15 y16 y17 (Z_to_bv 64 len) (Z_to_bv 64 S)
               y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_ISD_RA_A2) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros HC CR K. unfold P_ISD_RA_A2, P_ISD_UW, isd_cells14 in *.
    destruct SS as (S0 & S8 & SH).
    zstep. zstep. zstep. zstep. brf. apply K.
  Qed.

   
  Lemma isd_uwP : forall (Q : machine_state -> Prop) (m : word -> option byte) (dp len : Z)
      (y1 y3 y4 y5 y6 y7 y9 y10 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    0 < dp -> 0 <= len < 2^32 -> dp + len < 2^64 ->
    evt psegsS Q
      (MS (mkR (Z_to_bv 64 P_ISD_RA_UW) (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) y9
               (Z_to_bv 64 pv) (Z_to_bv 64 (dp + len)) (Z_to_bv 64 len) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_UW) fc None m (seg_rom psegsS)) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 (Z_to_bv 64 pv) y9 y10 (Z_to_bv 64 dp) (Z_to_bv 64 len) y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (Z_to_bv 64 P_ISD_UW) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros DP LN NO K. unfold P_ISD_UW, P_ISD_RA_UW, P_UW in *.
    zstep. zstep. rewrite (Z.mod_small len 4294967296) by lia. zstep. zstep. zstep.
    first [exact K | replace (len + dp) with (dp + len) by lia; exact K].
  Qed.

   
  Lemma isd_uw_failP : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv' mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegsS m S (isd_cells14 pv' mode last wrap reqwrap havedict flags dmax pad check) ->
    (forall m' : word -> option byte,
       munch [(S + 8, S + 12)] m m' -> wmono psegsS m m' ->
       rw_cells psegsS m' S (isd_cells14 pv' H_isdU.ISD_MEM last wrap reqwrap havedict flags dmax pad check) ->
       evt psegsS Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 (-4)) y11 y12 y13 y14 y15 y16 y17
                  y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_ISD_EXIT) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 1) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_ISD_RA_UW)) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros HC K. unfold P_ISD_RA_UW, P_ISD_EXIT, H_isdU.ISD_MEM, isd_cells14 in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 8, S + 12)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. brv. zstep. zstep. zstep. zstep. zstep. eapply K; assumption.
  Qed.

   
  Lemma isd_uw_okP : forall (Q : machine_state -> Prop) (m : word -> option byte) (pv' mode last wrap reqwrap havedict flags dmax : Z) (pad : list byte) (check : Z)
      (y1 y3 y4 y5 y6 y7 y8 y9 y11 y12 y13 y14 y15 y16 y17 y18 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    rw_cells psegsS m S (isd_cells14 pv' mode last wrap reqwrap havedict flags dmax pad check) ->
    (forall m' : word -> option byte,
       munch [(S + 24, S + 28)] m m' -> wmono psegsS m m' ->
       rw_cells psegsS m' S (isd_cells14 pv' mode last wrap reqwrap 1 flags dmax pad check) ->
       evt psegsS Q
         (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) (Z_to_bv 64 1) y12 y13 y14 y15 y16 y17
                  y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
             F (Z_to_bv 64 P_ISD_EXIT) fc None m' (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) y3 y4 y5 y6 y7 y8 y9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17
               y18 (Z_to_bv 64 S) y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
          F (ret_pc (Z_to_bv 64 P_ISD_RA_UW)) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y31. intros HC K. unfold P_ISD_RA_UW, P_ISD_EXIT, isd_cells14 in *.
    rewrite ret_pc_even by (cbn; lia).
    destruct SS as (S0 & S8 & SH).
    pose proof (munch_refl [(S + 24, S + 28)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    zstep. brv. zstep. zstep. zstep. eapply K; assumption.    
  Qed.

   
  Lemma isd_exitP : forall (Q : machine_state -> Prop) (m : word -> option byte) (junk : list byte)
      (x1 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (y1 y8 y9 y18 y19 : word),
    stk psegsS m lo (sp + -48) -> mem_inv psegsS m -> isd_frameP m junk x1 x8 x9 x18 x19 ->
    (stk psegsS m lo sp ->
     Q (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsS))) ->
    evt psegsS Q
      (MS (mkR y1 (Z_to_bv 64 (sp + -48)) x3 x4 x5 x6 x7 y8 y9 x10 x11 x12 x13 x14 x15 x16 x17
               y18 y19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (Z_to_bv 64 P_ISD_EXIT) fc None m (seg_rom psegsS)).
  Proof using LO SPH PV SS PVA SA.
    intros until y19. intros ST MI FR K. unfold P_ISD_EXIT, isd_frameP in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    do 6 zstep. release_frame FR ST sp. zstep.
    apply evt_done. apply K. exact ST.
  Qed.
End IsdP.
