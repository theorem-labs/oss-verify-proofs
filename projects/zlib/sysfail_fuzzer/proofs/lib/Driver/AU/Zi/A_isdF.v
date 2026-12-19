(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Checksum Require NullCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Adler Require Combined.
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hclearA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_iendFS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_rkKitAS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.cks Require CkModel CkMathCrc CkMathAdler.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAShadow. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require CkAIface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AU21e.CkA Require AdlA_closed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
Local Notation wz z := (Z_to_bv 64 z).
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

Definition A_ISD : Z := AddrAUS.f_inflateSetDictionary.                               
Definition A_ISD_RA_A1 : Z := (addr! (AddrAUS.f_inflateSetDictionary + 0x1ac)).      
Definition A_ISD_RA_A2 : Z := (addr! (AddrAUS.f_inflateSetDictionary + 0x1c0)).      
Definition A_ISD_RA_UW : Z := (addr! (AddrAUS.f_inflateSetDictionary + 0x204)).      
Definition ISD_DICT : Z := 16190.     
Definition ISD_MEM : Z := 16210.      



Definition isd_cellsA (strm mode last wrap havedict flags dmax check rqw : Z) (ipad : list byte) : list cell :=
  [C8 (wz strm); C4 (wz mode); C4 (wz last); C4 (wz wrap); C4 (wz rqw); C4 (wz havedict); C4 (wz flags); C4 (wz dmax);
   CB 4 ipad; C8 (wz check)].

 
Definition isdA_frame (sp : Z) (m : mem) (junk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word) : Prop :=
  rw_cells psegsAUS m (sp - 80) [CB 8 junk; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].



Definition isdA_geo (sp lo pv S : Z) : Prop :=
  lo + 256 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ HIGHMEM_LO <= sp - 256
  /\ 0 < pv /\ pv mod 8 = 0 /\ amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv) /\ AddrAUS.img_hi <= pv
  /\ 0 < S /\ S mod 8 = 0 /\ amem_rng S 7176 /\ (S + 7176 <= lo \/ sp <= S) /\ AddrAUS.img_hi <= S
  /\ (pv + 112 <= S \/ S + 7176 <= pv) /\ AddrAUS.img_hi <= lo.

 
Definition isdA_fp (RNG : footprint) (sp pv S : Z) : Prop :=
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) /\ rng RNG (sp - 256) 256
  /\ rng RNG pv 112 /\ rng RNG (shadow_of pv) 14 /\ rng RNG S 7176 /\ rng RNG (shadow_of S) 897.

 
Definition isdA_pre (m : mem) (lo sp pv S zah zfh mode last wrap hd fl dm ck rqw : Z) (ipad : list byte) : Prop :=
  stk psegsAUS m lo sp /\ mem_inv psegsAUS m /\ rt_cellsA m
  /\ rw_cells psegsAUS m (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)]
  /\ rw_cells psegsAUS m S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad)
  /\ shz0 psegsAUS m pv 112 /\ shz0 psegsAUS m S 7176
  /\ 0 < zah < 2 ^ 64 /\ 0 < zfh < 2 ^ 64 /\ 16180 <= mode <= 16211 /\ 0 <= wrap < 2 ^ 32
  /\ 0 <= last < 2 ^ 32 /\ 0 <= hd < 2 ^ 32 /\ 0 <= fl < 2 ^ 32 /\ 0 <= dm < 2 ^ 32 /\ 0 <= ck < 2 ^ 64.

 
Definition isdA_post (m m' : mem) (lo sp pv S zah zfh mode last wrap hd fl dm ck rqw : Z) (ipad : list byte) (junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word) : Prop :=
  munch [(sp - 256, sp)] m m' /\ wmono psegsAUS m m' /\ mem_inv psegsAUS m' /\ rt_cellsA m' /\ stk psegsAUS m' lo (sp - 80)
  /\ isdA_frame sp m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23
  /\ rw_cells psegsAUS m' (pv + 56) [C8 (wz S); C8 (wz zah); C8 (wz zfh)]
  /\ rw_cells psegsAUS m' S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad)
  /\ shz0 psegsAUS m' pv 112 /\ shz0 psegsAUS m' S 7176.

Lemma sxb_zero8 : sxb (Z_to_bv 8 0) = Z_to_bv 64 0.
Proof. vm_compute. reflexivity. Qed.

 
Lemma isd_mode_chk2 : forall mode, 16180 <= mode <= 16211 ->
  bv_swrap 32 (bv_unsigned (sx32 (Z_to_bv 64 mode)) + 18446744073709535404) = mode - 16212.
Proof.
  intros mode H. unfold sx32. rewrite (unsigned_lit mode) by lia. rewrite Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32)%Z with (2^32)%Z. change (2 ^ 32 `div` 2)%Z with (2^31)%Z. change (2 ^ Z.of_N 64)%Z with (2^64)%Z.
  ZBridge.mlia.
Qed.

Section Walk.
Context {rc : runConstT}.

Definition A_ISD_BODY : Z := (addr! (AddrAUS.f_inflateSetDictionary + 0x130)).        

 
Lemma isdA_checks : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (dp len zah zfh mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  isdA_geo sp lo pv S -> isdA_fp RNG sp pv S -> isdA_pre m lo sp pv S zah zfh mode last wrap hd fl dm ck rqw ipad ->
  0 < dp < 2 ^ 64 ->
  (forall (m' : mem) (junk : list byte) (y14 y15 y16 y17 : word),
     isdA_post m m' lo sp pv S zah zfh mode last wrap hd fl dm ck rqw ipad junk x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
     evtF psegsAUS RNG Q
       (MS (mkR x1 (wz (sp - 80)) x3 x4 x5 x6 x7 x8 x9 (wz (-2)) (wz dp) (wz len) (wz pv) y14 y15 y16 y17
                x18 (wz SHB) (wz S) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz A_ISD_BODY) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz dp) (wz len) x13 x14 x15 x16 x17
             x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz A_ISD) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m dp len zah zfh mode last wrap hd fl dm ck rqw ipad
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP PRE DPR K.
  unfold A_ISD, A_ISD_BODY in *.
  destruct PRE as (ST & MI & RT & ZC & HC & SZP & SZS & ZAR & ZFR & MR & WR & LR & HR & FLR & DMR & CKR).
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _ & _ & _ & (LAY & _)).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV, LAY.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof SZP as SZP0. pose proof SZS as SZS0.
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  change (7176 / 8) with 897 in RSS.
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (SPS : 0 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVPB : 2147450880 <= Z.shiftr pv 3 + 2147450880 /\ Z.shiftr pv 3 + 2147450880 + 14 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold isd_cellsA in HC.
  pose proof (munch_refl [(sp - 80, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  hide SZP0. hide SZS0.
   
  pose proof (land7_mod8 pv ltac:(lia) PV8) as PV7. pose proof (land7_mod8 S ltac:(lia) S8) as S7.
   
  zstep. carve_frame 80%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
  zstep. zstep. zstep.
  brF_f_by K0 lia. clear K0.
   
  zstep. zstep. brF_f KTa. clear KTa.
   
  zstep. zstep. zstep. zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8.
  zstep. zstep. if_false. zstep. zstep. brF_f_by K1 lia. clear K1.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9.
  zstep. zstep. if_false. zstep. zstep. brF_f_by K2 lia. clear K2.
   
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7.
  zstep. zstep. if_false. zstep. zstep. brF_f_by K3 lia. clear K3.
   
  zstep. zstep. brF_f KTb. clear KTb.
   
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. brF_t_by K4 lia. clear K4.
  

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?sxb_zero8.
  zstep. if_false.
  zstep. brF_f_by KD lia. clear KD.
  zstep. zstep. zstep. zstep. rewrite (isd_mode_chk2 mode) by lia.
  zstep. zstep. brF_f_by K5 ltac:(Z.div_mod_to_equations; lia). clear K5.
   
  zstep. zstep. if_false. zstep.
   
  zstep. brF_f KTc. clear KTc. zstep. zstep. brF_f KTd. clear KTd.
   
  replace (wz (sp + -80)) with (wz (sp - 80)) by (f_equal; lia).
  eapply K. unfold isdA_post, isdA_frame.
  split. { eapply munch_weaken; [| eassumption]. unfold sub_fp. intros ? Hx. cbn [outside] in Hx |- *.
           destruct Hx as [Hx _]. split; [lia| exact I]. }
  split; [eassumption|]. split; [eassumption|].
  split. { eapply A_hclearA.rt_cellsA_munch; [exact RT| eassumption| eassumption|]. intros ? ?. cbn [outside].
           split; [lia| exact I]. }
  split; [replace (sp - 80) with (sp + -80) by lia; eassumption|].
  split; [replace (sp - 80) with (sp + -80) by lia; eassumption|].
  split; [eassumption|]. split; [unfold isd_cellsA; eassumption|].
  split.
  - unfold shz0; rewrite (nshz_al pv 112) by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (112 / 8)) with 14%nat. unfold shadow_of, SHB. unfold id in ESVP. rewrite <- ESVP. eassumption.
  - unfold shz0; rewrite (nshz_al S 7176) by (Z.div_mod_to_equations; lia).
    change (Z.to_nat (7176 / 8)) with 897%nat. unfold shadow_of, SHB. unfold id in ESVS. rewrite <- ESVS. eassumption.
Qed.

 
Definition isdA_bpre (m : mem) (lo sp pv S : Z) (junk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word)
    (mode last wrap hd fl dm ck rqw : Z) (ipad : list byte) : Prop :=
  stk psegsAUS m lo (sp - 80) /\ mem_inv psegsAUS m /\ rt_cellsA m
  /\ isdA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23
  /\ rw_cells psegsAUS m S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad) /\ shz0 psegsAUS m S 7176
  /\ 16180 <= mode <= 16211 /\ 0 <= wrap < 2 ^ 31
  /\ 0 <= last < 2 ^ 32 /\ 0 <= hd < 2 ^ 32 /\ 0 <= fl < 2 ^ 32 /\ 0 <= dm < 2 ^ 32 /\ 0 <= ck < 2 ^ 64.

 
Lemma isdA_body_se : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (junk : list byte) (dp len mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
       y21 y22 y23 : word),
  isdA_geo sp lo pv S -> isdA_fp RNG sp pv S ->
  isdA_bpre m lo sp pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad ->
  wrap <> 0 -> mode <> ISD_DICT ->
  (forall (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 : word),
     stk psegsAUS m lo sp ->
     Q (MS (mkR x1 (wz sp) x3 x4 t0 t1 t2 x8 x9 (wz (-2)) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR y1 (wz (sp - 80)) x3 x4 x5 x6 x7 y8 y9 (wz (-2)) (wz dp) (wz len) (wz pv) y14 y15 y16 y17
             y18 (wz SHB) (wz S) y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz A_ISD_BODY) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m junk dp len mode last wrap hd fl dm ck rqw ipad
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
    y21 y22 y23 GEO FP BP WNZ MND K.
  unfold A_ISD_BODY, ISD_DICT, isdA_frame in *.
  destruct BP as (ST & MI & RT & FR & HC & SZS & MR & WR & LR & HR & FLR & DMR & CKR). unfold isdA_frame in FR.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZS. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS |- *. change (7176 / 8) with 897 in RSS.
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold isd_cellsA in HC.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?sxb_zero8.
  zstep. if_false. zstep. rewrite (sx32_small wrap) by lia. zstep. zstep. brF_f_by K0 lia. clear K0.
   
  zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?sxb_zero8.
  zstep. if_false. zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep.
  first [brF_t_by K1 lia| brF_f_by K1 lia]. clear K1.
   
  replace (sp - 80) with (sp + -80) in * by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  apply evtF_done. apply K.
  match goal with H : stk psegsAUS m lo ?x |- _ => replace sp with x by lia; exact H end.
Qed.

 
Lemma isdA_body_raw : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (junk : list byte) (dp len mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
       y21 y22 y23 : word),
  isdA_geo sp lo pv S -> isdA_fp RNG sp pv S ->
  isdA_bpre m lo sp pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad ->
  0 < dp -> 0 <= len < 2 ^ 32 -> dp + len < 2 ^ 64 -> wrap = 0 -> mode <> ISD_DICT ->
  (forall (z14 z15 z16 z17 : word),
     evtF psegsAUS RNG Q
       (MS (mkR (wz A_ISD_RA_UW) (wz (sp - 80)) x3 x4 x5 x6 x7 (wz (S + 8)) y9 (wz pv) (wz (dp + len)) (wz len)
                (wz pv) z14 z15 z16 z17 y18 (wz SHB) (wz S) (wz (Z.shiftr (S + 8) 3 + SHB)) y22 y23
                x24 x25 x26 x27 x28 x29 x30 x31)
           F (wz A_UW) fc None m (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR y1 (wz (sp - 80)) x3 x4 x5 x6 x7 y8 y9 (wz (-2)) (wz dp) (wz len) (wz pv) y14 y15 y16 y17
             y18 (wz SHB) (wz S) y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz A_ISD_BODY) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m junk dp len mode last wrap hd fl dm ck rqw ipad
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
    y21 y22 y23 GEO FP BP DP0 LNR DPL W0 MND K.
  unfold A_ISD_BODY, A_ISD_RA_UW, A_UW, ISD_DICT, isdA_frame in *. subst wrap.
  destruct BP as (ST & MI & RT & FR & HC & SZS & MR & WR & LR & HR & FLR & DMR & CKR). unfold isdA_frame in FR.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZS. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS, K |- *. change (7176 / 8) with 897 in RSS.
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (E8 : Z.shiftr (S + 8) 3 + 2147450880 = Z.shiftr S 3 + 2147450880 + 1)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  rewrite E8 in K.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold isd_cellsA in HC.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?sxb_zero8.
  zstep. if_false. zstep. rewrite ?(sx32_small 0) by lia. zstep. zstep. first [brF_t_by K0 lia| idtac].
   
  zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?sxb_zero8.
  zstep. if_false. zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep.
  first [brF_t_by K1 lia| brF_f_by K1 lia]. clear K1.
   
  zstep. zstep. rewrite ?(Z.mod_small len (2 ^ 32)) by lia. rewrite ?(Z.mod_small len 4294967296) by lia.
   
  zstep. zstep.
  rewrite (lxor_ones64 dp) by lia. unfold bv_ltu. rewrite ?unsigned_lit by lia.
  brF_f KTo. clear KTo.
  zstep. zstep. zstep.
  apply K.
Qed.

 
Definition isdA_tpre (m : mem) (lo sp pv S : Z) (junk : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 : word)
    (mode last wrap hd fl dm ck rqw : Z) (ipad : list byte) : Prop :=
  stk psegsAUS m lo (sp - 80) /\ mem_inv psegsAUS m /\ isdA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23
  /\ rw_cells psegsAUS m S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad) /\ shz0 psegsAUS m S 7176
  /\ 0 <= mode < 2 ^ 32 /\ 0 <= wrap < 2 ^ 32
  /\ 0 <= last < 2 ^ 32 /\ 0 <= hd < 2 ^ 32 /\ 0 <= fl < 2 ^ 32 /\ 0 <= dm < 2 ^ 32 /\ 0 <= ck < 2 ^ 64.

 
Lemma isdA_uw_ok : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (junk : list byte) (mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17
       y18 y22 y23 : word),
  isdA_geo sp lo pv S -> isdA_fp RNG sp pv S ->
  isdA_tpre m lo sp pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad ->
  (forall (m' : mem) (a1 a2 : word),
     munch [(S + 24, S + 28)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
     rw_cells psegsAUS m' S (isd_cellsA pv mode last wrap 1 fl dm ck rqw ipad) -> shz0 psegsAUS m' S 7176 ->
     Q (MS (mkR x1 (wz sp) y3 y4 y5 y6 y7 x8 x9 (wz 0) a1 a2 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR (wz A_ISD_RA_UW) (wz (sp - 80)) y3 y4 y5 y6 y7 (wz (S + 8)) y9 (wz 0) y11 y12 y13 y14 y15 y16 y17
             y18 (wz SHB) (wz S) (wz (Z.shiftr (S + 8) 3 + SHB)) y22 y23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc (wz A_ISD_RA_UW)) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m junk mode last wrap hd fl dm ck rqw ipad
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17
    y18 y22 y23 GEO FP TP K.
  unfold A_ISD_RA_UW in *.
  rewrite (ret_pc_even (addr! (AddrAUS.f_inflateSetDictionary + 0x204))) by (cbn; lia).
  destruct TP as (ST & MI & FR & HC & SZS & MR & WR & LR & HR & FLR & DMR & CKR). unfold isdA_frame in FR.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof SZS as SZS0.
  unfold shz0 in SZS. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS |- *. change (7176 / 8) with 897 in RSS.
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold isd_cellsA in HC.
  pose proof (munch_refl [(S + 24, S + 28)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  hide PVM. hide SM. hide PVA. hide SPV. hide SZS0.
   
  zstep. first [brF_t_by K0 lia| idtac].
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 24) 3. sh_rd SZS 3. zstep. rewrite ?sxb_zero8.
  zstep. if_false. zstep. zstep. zstep. zstep.
   
  replace (sp - 80) with (sp + -80) in * by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mm _) =>
    assert (SZS1 : shz0 psegsAUS mm S 7176);
    [ unhide SZS0; unhide SM; unfold shz0 in SZS0 |- *; eapply bytes_at_transport; [exact SZS0| exact MU|];
      rewrite repeat_length, (nshz_al S 7176) by (Z.div_mod_to_equations; lia); cbn [disjoint_from];
      unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      split; [Z.div_mod_to_equations; lia| exact I] |] end.
  eapply K; [exact MU| exact WM| eassumption| | unfold isd_cellsA; eassumption| exact SZS1].
  match goal with H : stk psegsAUS _ lo ?x |- _ => replace sp with x by lia; exact H end.
Qed.

 
Lemma isdA_uw_fail : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop)
    (m : mem) (junk : list byte) (mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17
       y18 y22 y23 : word),
  isdA_geo sp lo pv S -> isdA_fp RNG sp pv S ->
  isdA_tpre m lo sp pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad ->
  (forall (m' : mem),
     munch [(S + 8, S + 12)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
     rw_cells psegsAUS m' S (isd_cellsA pv ISD_MEM last wrap hd fl dm ck rqw ipad) -> shz0 psegsAUS m' S 7176 ->
     Q (MS (mkR x1 (wz sp) y3 y4 y5 y6 y7 x8 x9 (wz (-4)) y11 y12 y13 y14 y15 y16 y17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR (wz A_ISD_RA_UW) (wz (sp - 80)) y3 y4 y5 y6 y7 (wz (S + 8)) y9 (wz 1) y11 y12 y13 y14 y15 y16 y17
             y18 (wz SHB) (wz S) (wz (Z.shiftr (S + 8) 3 + SHB)) y22 y23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc (wz A_ISD_RA_UW)) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m junk mode last wrap hd fl dm ck rqw ipad
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y3 y4 y5 y6 y7 y9 y11 y12 y13 y14 y15 y16 y17
    y18 y22 y23 GEO FP TP K.
  unfold A_ISD_RA_UW, ISD_MEM in *.
  rewrite (ret_pc_even (addr! (AddrAUS.f_inflateSetDictionary + 0x204))) by (cbn; lia).
  destruct TP as (ST & MI & FR & HC & SZS & MR & WR & LR & HR & FLR & DMR & CKR). unfold isdA_frame in FR.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof SZS as SZS0.
  unfold shz0 in SZS. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS |- *. change (7176 / 8) with 897 in RSS.
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (E8 : Z.shiftr (S + 8) 3 + 2147450880 = Z.shiftr S 3 + 2147450880 + 1)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  rewrite E8.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold isd_cellsA in HC.
  pose proof (munch_refl [(S + 8, S + 12)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  hide PVM. hide SM. hide PVA. hide SPV. hide SZS0.
   
  zstep. first [brF_f_by K0 lia| idtac].
  sh_rd SZS 1. zstep. rewrite ?sxb_zero8. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
   
  replace (sp - 80) with (sp + -80) in * by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mm _) =>
    assert (SZS1 : shz0 psegsAUS mm S 7176);
    [ unhide SZS0; unhide SM; unfold shz0 in SZS0 |- *; eapply bytes_at_transport; [exact SZS0| exact MU|];
      rewrite repeat_length, (nshz_al S 7176) by (Z.div_mod_to_equations; lia); cbn [disjoint_from];
      unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
      split; [Z.div_mod_to_equations; lia| exact I] |] end.
  eapply K; [exact MU| exact WM| eassumption| | unfold isd_cellsA; eassumption| exact SZS1].
  match goal with H : stk psegsAUS _ lo ?x |- _ => replace sp with x by lia; exact H end.
Qed.

 
Lemma ck_buf_atI : forall RNG (m m' : mem) A bs W lo,
  CkAShadow.ck_buf RNG m A bs -> munch W m m' -> CkAShadow.wabove W lo -> disjoint_from W A (Z.of_nat (length bs)) ->
  A + Z.of_nat (length bs) <= 2 ^ 47 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo ->
  CkAShadow.ck_buf RNG m' A bs.
Proof.
  intros RNG m m' A bs W lo (B & FB & U & R & SR) MU HW HD HA HK.
  split; [| split; [exact FB| split; [| split; [exact R| exact SR]]]].
  - eapply bytes_at_transport; [exact B| exact MU|]. rewrite CkAShadow.zb_length. exact HD.
  - eapply (CkAShadow.unpoisoned_mu W lo m m'); [exact U| exact MU| exact HW| right; lia| exact HK].
Qed.



Local Ltac ck_postI segs m USP :=
  let ms' := fresh "ms'" in let PO := fresh "POST" in
  intros ms' PO;
  destruct_exs PO;
  let E := fresh "E" in let MUc := fresh "MUc" in let WMc := fresh "WMc" in let MIc := fresh "MI" in
  destruct PO as [E [MUc [WMc PO]]];
  first [ destruct PO as [MIc PO] | rename PO into MIc ];
  subst ms';
  rewrite ?USP in MUc, PO;
  unfold CkAIface.CK_ADLER32Z_STACK in MUc;
  change AImg.asegs with psegsAUS in WMc, MIc, PO;
  lazymatch type of MUc with
  | munch _ m ?m' =>
      transport_after_call segs m m' MUc WMc;
      clear MUc WMc;
      try match goal with H : mem_inv segs m |- _ => clear H end;
      try clear m
  end;
  try (lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (ret_pc (Z_to_bv 64 ?n)) _ _ _ _) =>
      replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; apply ret_pc_even; [ lia | reflexivity ])
  end).

Local Ltac ckpI USP :=
  first [ assumption | (rewrite USP; assumption) | reflexivity
        | (rewrite USP; unfold CkAIface.CK_ADLER32Z_STACK; lia)
        | (left; lia) | (rewrite Z.mod_small; lia) | lia | (rewrite USP; lia) ].

Local Ltac ccallI SPEC LO USP :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) => eapply evtF_cut; [ eapply SPEC with (lo := LO) | ck_postI segs m USP ]
  end.

 
Lemma adler32_isdA : forall (RNG : footprint) (adler A v : Z) (bs : list Z)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
  mem_inv psegsAUS m ->
  stk psegsAUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - CkAIface.CK_ADLER32Z_STACK ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo ->
  rw_cells psegsAUS m (addr! (AddrAUS.sec_got_lo + 0x60)) [C8 (wz AddrAUS.d___asan_shadow_memory_dynamic_address)] ->
  rw_cells psegsAUS m AddrAUS.d___asan_shadow_memory_dynamic_address [C8 (wz 0x7fff8000)] ->
  a0 = Z_to_bv 64 adler -> 0 <= adler < 2^64 ->
  a1 = Z_to_bv 64 A -> 1 <= A ->
  (A + Z.of_nat (length bs) <= lo \/ (bv_unsigned sp <= A /\ A + Z.of_nat (length bs) <= 2^47)) ->
  a2 = Z_to_bv 64 v -> 0 <= v < 2^64 -> v mod 2^32 = Z.of_nat (length bs) ->
  CkAShadow.ck_buf RNG m A bs ->
  rng RNG AddrAUS.img_lo (addr! (AddrAUS.img_hi - AddrAUS.img_lo)) -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF psegsAUS RNG (CkAIface.ck_postA CkAIface.CK_ADLER32Z_STACK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc
                    (CkModel.adler32_z_model adler bs) lo m)
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           FR (Z_to_bv 64 CkAImg.ACK_ADLER32) fc None m (seg_rom psegsAUS)).
Proof. intros. eapply Contracts.Adler.Combined.adler32_A; eassumption. Qed.

Definition A_ISD_D548 : Z := (addr! (AddrAUS.f_inflateSetDictionary + 0x170)).        



Lemma isdA_dict548 : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z)
    (Q : machine_state -> Prop) (m : mem) (junk : list byte) (dp : Z) (dc : list Z) (last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y9 y14 y15 y16 y17 y18
       y21 y22 y23 : word),
  isdA_geo sp lo pv S -> isdA_fp RNG sp pv S ->
  isdA_bpre m lo sp pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 ISD_DICT last wrap hd fl dm ck rqw ipad ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo -> rng RNG lo (sp - lo) ->
  1 <= dp -> Z.of_nat (length dc) < 2 ^ 31 -> dp + Z.of_nat (length dc) <= 2 ^ 47 ->
  (dp + Z.of_nat (length dc) <= lo \/ sp <= dp) -> CkAShadow.ck_buf RNG m dp dc ->
  (CkModel.adler32_z_model 1 dc <> ck ->
   forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(sp - 256, sp - 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
     rw_cells psegsAUS m' S (isd_cellsA pv ISD_DICT last wrap hd fl dm ck rqw ipad) -> shz0 psegsAUS m' S 7176 ->
     Q (MS (mkR x1 (wz sp) x3 x4 t0 t1 t2 x8 x9 (wz (-3)) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
  (CkModel.adler32_z_model 1 dc = ck ->
   forall (m' : mem) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(sp - 256, sp - 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' ->
     stk psegsAUS m' lo (sp - 80) -> isdA_frame sp m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
     rw_cells psegsAUS m' S (isd_cellsA pv ISD_DICT last wrap hd fl dm ck rqw ipad) -> shz0 psegsAUS m' S 7176 ->
     CkAShadow.ck_buf RNG m' dp dc ->
     evtF psegsAUS RNG Q
       (MS (mkR (wz A_ISD_RA_UW) (wz (sp - 80)) x3 x4 t0 t1 t2 (wz (S + 8)) (wz (Z.of_nat (length dc)))
                (wz pv) (wz (dp + Z.of_nat (length dc))) (wz (Z.of_nat (length dc))) (wz pv) a4 a5 a6 a7
                (wz (Z.of_nat (length dc))) (wz SHB) (wz S) (wz (Z.shiftr (S + 8) 3 + SHB)) (wz pv) (wz dp)
                x24 x25 x26 x27 t3 t4 t5 t6)
           F (wz A_UW) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR y1 (wz (sp - 80)) x3 x4 x5 x6 x7 (wz (S + 8)) y9 (wz (-2)) (wz dp) (wz (Z.of_nat (length dc))) (wz pv)
             y14 y15 y16 y17 y18 (wz SHB) (wz S) y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz A_ISD_D548) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m junk dp dc last wrap hd fl dm ck rqw ipad
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y9 y14 y15 y16 y17 y18
    y21 y22 y23 GEO FP BP LOK RSL DP1 LNR DPH DPA CB KBAD KUW.
  unfold A_ISD_D548, A_ISD_RA_UW, A_UW, ISD_DICT in *.
  destruct BP as (ST & MI & RT & FR & HC & SZS & MR & WR & LR & HR & FLR & DMR & CKR). unfold isdA_frame in FR.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM. unfold SHB in SHV.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  pose proof LOK as LOK'. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH in LOK'.
  pose proof (CkMathAdler.adler32_z_model_range 1 dc ltac:(destruct CB as (_ & FB & _); exact FB)) as RA.
  pose proof SZS as SZS0.
  unfold shz0 in SZS. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS, KUW |- *. change (7176 / 8) with 897 in RSS.
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  assert (E8 : Z.shiftr (S + 8) 3 + 2147450880 = Z.shiftr S 3 + 2147450880 + 1)
    by (rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  rewrite E8 in KUW.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold isd_cellsA in HC.
  assert (USP : bv_unsigned (wz (sp - 80)) = sp - 80) by (rewrite MState.unsigned_lit by lia; reflexivity).
  assert (RSL' : rng RNG lo (sp - 80 - lo)) by (eapply rng_sub; [exact RSL| lia| lia]).
  pose proof (munch_refl [(sp - 256, sp - 80)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  hide PVA. hide SPV.
   
  zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?sxb_zero8.
  zstep. if_false. zstep. rewrite ?(sx32_small 16190) by lia. zstep. zstep. zstep.
  first [brF_f_by K1 lia| idtac]. try clear K1.
   
  zstep.
  zstep.
  zstep.
  zstep.
  zstep.
  zstep.
  zstep.
   
  ccallI (Contracts.Checksum.NullCombined.adler32_null RNG) lo USP; [ckpI USP .. |]. rename POST into ST. rename MI0 into MI.
   
  zstep.
  zstep.
  zstep.
  zstep.
  zstep.
  pose proof (ck_buf_atI RNG m _ dp dc _ lo CB MU
    ltac:(cbn [CkAShadow.wabove]; repeat split; lia) ltac:(cbn [disjoint_from]; repeat split; try exact I; lia)
    DPH LOK) as CB1.
   
  ccallI (adler32_isdA RNG 1 dp (Z.of_nat (length dc)) dc) lo USP; [ckpI USP .. |].
  rename POST into ST. rename MI0 into MI. clear CB1.
  

  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 40) 5. sh_rd SZS 5. zstep. zstep. if_false.
  zstep. zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (CkModel.adler32_z_model 1 dc) ck) as [EQ|NE].
  - brF_f_by K2 lia. clear K2.
     
    zstep. zstep. rewrite ?(Z.mod_small (Z.of_nat (length dc)) (2 ^ 32)) by lia.
    rewrite ?(Z.mod_small (Z.of_nat (length dc)) 4294967296) by lia.
     
    zstep. zstep.
    rewrite (lxor_ones64 dp) by lia. unfold bv_ltu. rewrite ?unsigned_lit by lia.
    brF_f KTo. clear KTo.
    zstep. zstep. zstep.
    eapply KUW; [exact EQ| exact MU| exact WM| exact MI| | exact ST| exact FR| exact HC| | ].
    + eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|]. intros ? ?. cbn [outside].
      split; [lia| exact I].
    + unfold shz0 in SZS0 |- *. eapply bytes_at_transport; [exact SZS0| exact MU|].
      rewrite repeat_length, (nshz_al S 7176) by (Z.div_mod_to_equations; lia). cbn [disjoint_from].
      unfold shadow_of, SHB. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      split; [Z.div_mod_to_equations; lia| exact I].
    + eapply (ck_buf_atI RNG m _ dp dc _ lo); [exact CB| exact MU| cbn [CkAShadow.wabove]; repeat split; lia
        | cbn [disjoint_from]; repeat split; try exact I; lia| exact DPH| exact LOK].
  - brF_t_by K2 lia. clear K2.
     
    zstep. zstep. replace (sp - 80) with (sp + -80) in * by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
    apply evtF_done.
    lazymatch goal with |- Q (MS _ _ _ _ _ ?mm _) =>
      assert (SZS1 : shz0 psegsAUS mm S 7176);
      [ unfold shz0 in SZS0 |- *; eapply bytes_at_transport; [exact SZS0| exact MU|];
        rewrite repeat_length, (nshz_al S 7176) by (Z.div_mod_to_equations; lia); cbn [disjoint_from];
        unfold shadow_of, SHB; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        split; [Z.div_mod_to_equations; lia| exact I] |] end.
    eapply KBAD; [exact NE| exact MU| exact WM| eassumption| | unfold isd_cellsA; eassumption| exact SZS1].
    match goal with H : stk psegsAUS _ lo ?x |- _ => replace sp with x by lia; exact H end.
Qed.



Lemma isdA_body_dict : forall (RNG : footprint) (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z)
    (Q : machine_state -> Prop) (m : mem) (junk : list byte) (dp : Z) (dc : list Z) (mode last wrap hd fl dm ck rqw : Z) (ipad : list byte)
    (x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
       y21 y22 y23 : word),
  isdA_geo sp lo pv S -> isdA_fp RNG sp pv S ->
  isdA_bpre m lo sp pv S junk x1 x8 x9 x18 x19 x20 x21 x22 x23 mode last wrap hd fl dm ck rqw ipad ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.KHIGH <= lo -> rng RNG lo (sp - lo) ->
  1 <= dp -> Z.of_nat (length dc) < 2 ^ 31 -> dp + Z.of_nat (length dc) <= 2 ^ 47 ->
  (dp + Z.of_nat (length dc) <= lo \/ sp <= dp) -> CkAShadow.ck_buf RNG m dp dc ->
  mode = ISD_DICT ->
  (CkModel.adler32_z_model 1 dc <> ck ->
   forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(sp - 256, sp - 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo sp ->
     rw_cells psegsAUS m' S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad) -> shz0 psegsAUS m' S 7176 ->
     Q (MS (mkR x1 (wz sp) x3 x4 t0 t1 t2 x8 x9 (wz (-3)) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
  (CkModel.adler32_z_model 1 dc = ck ->
   forall (m' : mem) (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     munch [(sp - 256, sp - 80)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rt_cellsA m' ->
     stk psegsAUS m' lo (sp - 80) -> isdA_frame sp m' junk x1 x8 x9 x18 x19 x20 x21 x22 x23 ->
     rw_cells psegsAUS m' S (isd_cellsA pv mode last wrap hd fl dm ck rqw ipad) -> shz0 psegsAUS m' S 7176 ->
     CkAShadow.ck_buf RNG m' dp dc ->
     evtF psegsAUS RNG Q
       (MS (mkR (wz A_ISD_RA_UW) (wz (sp - 80)) x3 x4 t0 t1 t2 (wz (S + 8)) (wz (Z.of_nat (length dc)))
                (wz pv) (wz (dp + Z.of_nat (length dc))) (wz (Z.of_nat (length dc))) (wz pv) a4 a5 a6 a7
                (wz (Z.of_nat (length dc))) (wz SHB) (wz S) (wz (Z.shiftr (S + 8) 3 + SHB)) (wz pv) (wz dp)
                x24 x25 x26 x27 t3 t4 t5 t6)
           F (wz A_UW) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR y1 (wz (sp - 80)) x3 x4 x5 x6 x7 y8 y9 (wz (-2)) (wz dp) (wz (Z.of_nat (length dc))) (wz pv)
             y14 y15 y16 y17 y18 (wz SHB) (wz S) y21 y22 y23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (wz A_ISD_BODY) fc None m (seg_rom psegsAUS)).
Proof.
  intros RNG F fc sp lo pv S Q m junk dp dc mode last wrap hd fl dm ck rqw ipad
    x1 x3 x4 x5 x6 x7 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 y1 y8 y9 y14 y15 y16 y17 y18
    y21 y22 y23 GEO FP BP LOK RSL DP1 LNR DPH DPA CB MD KBAD KUW. subst mode.
  pose proof BP as BP0. pose proof GEO as GEO0. pose proof FP as FP0.
  destruct BP0 as (ST & MI & RT & FR & HC & SZS & MR & WR & LR & HR & FLR & DMR & CKR).
  destruct GEO0 as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & S0 & S8 & SM & SST & SI & SPV & LI).
  destruct FP0 as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_ISD_BODY in |- *. unfold ISD_DICT in HC.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  unfold shz0 in SZS. rewrite (nshz_al S 7176) in SZS by (Z.div_mod_to_equations; lia).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS.
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS |- *. change (7176 / 8) with 897 in RSS.
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (SSS : 0 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= sp - 256)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in SZS, SSS, RSS.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold isd_cellsA in HC.
  hide PVM. hide SM. hide PVA. hide SST. hide SPV.
   
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 16) 2. sh_rd SZS 2. zstep. rewrite ?sxb_zero8.
  zstep. if_false. zstep. rewrite (sx32_small wrap) by lia. zstep. zstep.
  destruct (Z.eq_dec wrap 0) as [W0|WNZ].
  - brF_t_by K0 lia. clear K0.
    eapply isdA_dict548; [exact GEO| exact FP| exact BP| exact LOK| exact RSL| exact DP1| exact LNR| exact DPH
      | exact DPA| exact CB| exact KBAD| exact KUW].
  - brF_f_by K0 lia. clear K0.
     
    zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. rewrite ?sxb_zero8.
    zstep. if_false. zstep. rewrite ?(sx32_small 16190) by lia. zstep. zstep. zstep.
    first [brF_f_by K1 lia| idtac]. try clear K1.
    eapply isdA_dict548; [exact GEO| exact FP| exact BP| exact LOK| exact RSL| exact DP1| exact LNR| exact DPH
      | exact DPA| exact CB| exact KBAD| exact KUW].
Qed.

 
End Walk.
