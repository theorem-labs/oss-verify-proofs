(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require A_u16.                            
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require Import A_updwinFS.

 
 
Local Ltac sh_at E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        replace (P + off) with (P + 56 + 8 * k) by lia; rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinFS.shr3_off by (Z.div_mod_to_equations; lia); lia).
 
Local Ltac sh_rd H k := A_u16.shz_rd H k.
 
Local Ltac sh_atS E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; rewrite E'; clear E';
        rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        match goal with H8 : P mod 8 = 0 |- _ => clear - H8 end; Z.div_mod_to_equations; lia).

Section Walk.
Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

Lemma auwA_enterW_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.auwA_enterW.
Proof.
  unfold auwA_enterW.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS WC SZP SZS WR EB CB K.
   
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_UW, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAUS.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
   
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  zstep. carve_frame 112%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_f KU0. clear KU0.
   
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. sh_at ESVP SVP pv 56 0. rewrite Z.add_0_r. sh_rd SZP 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_false.
   
  zstep. zstep. brF_f KU1. clear KU1. zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU2. clear KU2.
   
  zstep. zstep. zstep. sh_atS ESVS SVS S 88 3. sh_rd SZS 3.
  zstep. zstep. if_false.
   
  zstep.
   
  zstep. brF_t K2. clear K2.
   
  assert (SZP1 : shz0 psegsAUS m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  assert (SZS1 : shz0 psegsAUS m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  pose proof (rt_cellsA_munch _ _ m m0 RT MU ltac:(lia)) as RT1.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact (conj WC WCw) | exact SZP1 | exact SZS1].
Qed.

Lemma auwA_enter0_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.auwA_enter0.
Proof.
  unfold auwA_enter0.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext opq zah
    x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO FP ST MI RT ZS ZA ZO WC SZP SZS WB OP ZAR ZAE EB CB K.
   
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in GOT, SHV.
  unfold A_UW, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAUS.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZP, SZS. rewrite (nshz_al (pv + 56) 32) in SZP by (Z.div_mod_to_equations; lia).
  rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  change (Z.to_nat (32 / 8)) with 4%nat in SZP.
  unfold shadow_of in SZP, SZS, RPVS, RSS. unfold SHB in SZP, SZS, RPVS, RSS, SHV.
  assert (SPS : 0 <= Z.shiftr (pv + 56) 3 + 2147450880 /\ Z.shiftr (pv + 56) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  set (SVP := Z.shiftr (pv + 56) 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr (pv + 56) 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
   
  pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
  zstep. carve_frame 112%nat ST. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
   
  zstep. zstep. zstep. rewrite (land7_mod8 pv) by lia. brF_f KU0. clear KU0.
   
  zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. sh_at ESVP SVP pv 56 0. rewrite Z.add_0_r. sh_rd SZP 0. rewrite Z.add_0_r in RD.
  zstep. zstep. if_false.
   
  zstep. zstep. brF_f KU1. clear KU1. zstep. zstep. rewrite (land7_mod8 S) by lia. brF_f KU2. clear KU2.
   
  zstep. zstep. zstep. sh_atS ESVS SVS S 88 3. sh_rd SZS 3.
  zstep. zstep. if_false.
   
  zstep.
   
  zstep. if_false.
   
  zstep. zstep. zstep.
  sh_atS ESVS SVS S 68 0. rewrite Z.add_0_r. sh_rd SZS 0. match goal with H : ov_read_bytes _ _ (wa (SVS + 0)) _ = _ |- _ => rewrite Z.add_0_r in H end.
  zstep. replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
  zstep. if_false.
   
  zstep. rewrite ?(sx32_small wbits) by lia. zstep. zstep. brF_f KU3. clear KU3.
   
  zstep. zstep. zstep. sh_at ESVP SVP pv 80 3. sh_rd SZP 3. zstep. zstep. if_false.
   
  zstep. zstep. zstep. sh_at ESVP SVP pv 64 1. sh_rd SZP 1. zstep. zstep. if_false.
   
  zstep. zstep. zstep. zstep.
  rewrite ?(unsigned_lit wbits) by lia. rewrite ?(shl1_swrap wbits) by lia.
  zstep. zstep.
  rewrite ret_pc_even by lia.
   
  assert (SZP1 : shz0 psegsAUS m0 (pv + 56) 32)
    by (unfold shz0; rewrite (nshz_al (pv + 56) 32) by (Z.div_mod_to_equations; lia); change (Z.to_nat (32 / 8)) with 4%nat;
        unfold shadow_of, SHB; unfold id in ESVP; rewrite <- ESVP; exact SZP).
  assert (SZS1 : shz0 psegsAUS m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  pose proof (rt_cellsA_munch _ _ m m0 RT MU ltac:(lia)) as RT1.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR | exact ZS | exact ZA | exact ZO | exact (conj WC WCw)
            | exact SZP1 | exact SZS1].
Qed.

Lemma auwA_za0_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.auwA_za0.
Proof.
  unfold auwA_za0.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI FR WC SZS K.
   
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_RA_ZA, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAUS.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSS : 0 <= Z.shiftr (S + 68) 3 + 2147450880 /\ Z.shiftr (S + 68) 3 + 2147450880 + 4 <= sp - 4208)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold shadow_of, SHB. sh_atS ESVS SVS S 88 3.
  pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
  sh_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. if_true. zstep.
   
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR ST sp. zstep.
  apply evtF_done.
  assert (SZS1 : shz0 psegsAUS m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
  eapply K; [exact MU | exact WM | exact MI | exact ST | exact (conj WC WCw) | exact SZS1].
Qed.

Lemma auwA_zaW_ok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.A_updwinStmtS.auwA_zaW.
Proof.
  unfold auwA_zaW.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    y1 y3 y4 y5 y6 y7 y8 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP WR WC SZS K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_RA_ZA, A_UW_WIN, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]).
  unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SS0 : 0 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  unfold shadow_of, SHB. sh_atS ESVS SVS S 88 3.
  pose proof (munch_refl [(S + 88, S + 96)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
   
  sh_rd SZS 3. zstep. zstep. if_false.
  zstep. zstep. brF_f K1. clear K1.
  assert (SZS1 : shz0 psegsAUS m0 (S + 68) 28)
    by (unfold shz0; rewrite (nshz_S68 S) by (first [exact S8 | lia]);
        unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS).
  replace (SVS + 3) with (shadow_of (S + 88))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        clear - S8 S0; Z.div_mod_to_equations; lia).
  eapply K; [exact MU | exact WM | exact (conj WC WCw) | exact SZS1].
Qed.

End Walk.
