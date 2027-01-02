(*         (ASan arm 12's DCOPY, layer A): the piece A_dcStmt.adcA_enter of deflateCopy's walks.
   zlib 1.4 (                 ;                   holds the code read): the prologue (a 208-byte frame), dest <> NULL,
   deflateStateCheck on the source, the spills of dest and source, on to the SOURCE's zalloc for the state. No memcpy
   in this piece (1.3.1 copied the z_stream here). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require A_hclearA.   (* rt_cellsA_munch *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require A_diStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dkitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Zd Require Import A_dcCells. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require Import A_dcKitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3, text-local (    ): lia := lia_fast below *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_back E X B a k :=
  replace (X + k) with (Z.shiftr a 3 + 2147450880)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac sx0 := replace (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0) by (vm_compute; reflexivity).
Local Ltac hide H := let T := type of H in change (id T) in H.

Section Walk.
Context {rc : runConstT}.

Lemma adcA_enter_ok : adcA_enter.
Proof.
  unfold adcA_enter.
  intros RNG F fc sp lo pv pd S Q m za zf opq z0 z1 c
    x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
    GEO SGEO FP RS RSS ST MI RT ZS SZP SC CST CSO SZS ZA ZA2 ZF ZO K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PPD & LI).
  destruct SGEO as (S0 & S8 & SM & SA & SI & SPV & SPD).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS & WPV & WPD).
  pose proof RT as RT0. destruct RT0 as ((GOT & SHV) & _).
  unfold ShadowA.A_SHGOT, ShadowA.A_SHVAR in GOT, SHV.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Segs6a.s6a_segs with psegs in GOT, SHV.
  unfold A_DC, A_DC_RA_S, DC_SIZE, adcA_frame in *.
  unfold AM_STK, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *.
  unfold HIGHMEM_LO in SPL. unfold amem_rng, HIGHMEM_LO, SHB in PVM, PDM, SM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (PVR : 0 < pv /\ pv + 112 <= 2 ^ 47) by (clear - PV0 PVM; lia).
  assert (SR : 0 < S /\ S + 5968 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (RSTK' : rng RNG (sp - 208) 208) by (eapply rng_sub; [exact RSTK| lia| lia]).
  (* the cells field by field *)
  apply zs_cellsA_split in ZS. destruct ZS as (_ & ZST & ZZA & ZZF & ZOP & _).
  pose proof (dc_cells_hd m S c SC) as (SC0 & SC8). rewrite CST in SC0.
  clear SC.
  (* the shadow reads *)
  unfold shz0 in SZP, SZS. rewrite (nshz_al pv 112) in SZP by (clear - PV8 PV0; Z.div_mod_to_equations; lia).
  rewrite (nshz_al S 16) in SZS by (clear - S8 S0; Z.div_mod_to_equations; lia).
  change (Z.to_nat (112 / 8)) with 14%nat in SZP. change (Z.to_nat (16 / 8)) with 2%nat in SZS.
  unfold shadow_of in SZP, SZS, RPVS, RSS, K |- *.
  unfold SHB in SZP, SZS, RPVS, RSS, K, SHV |- *.
  set (SVP := Z.shiftr pv 3 + 2147450880) in *.
  assert (ESVP : id (SVP = Z.shiftr pv 3 + 2147450880)) by reflexivity. clearbody SVP.
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  assert (SPB : 2147450880 <= SVP /\ SVP + 14 <= 17594333495296)
    by (unfold id in ESVP; rewrite ESVP; clear - PVR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (SSB : 2147450880 <= SVS /\ SVS + 2 <= 17594333495296)
    by (unfold id in ESVS; rewrite ESVS; clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8;
        Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN2 : Z.of_nat (length (repeat (Z_to_bv 8 0) 2)) = 2) by (rewrite repeat_length; reflexivity).
  pose proof (munch_refl [(sp - 208, sp)] m) as MU.
  pose proof (wmono_refl psegs m) as WM.
  (*           speed edit: every lia of the steps below (and the store's footprint) split on all six separations; only
     PVA / SA (pv's and S's cells off the frame, carried across the stores) stay visible *)
  hide PDA. hide PPD. hide SPV. hide SPD.
  (* addi sp,-208 ; the frame as 26 slots ; the 13 saves ; mv s4,a0 ; li a0,-2 ; beqz s4 *)
  zstep. carve_frame 208%nat ST. apply adc_frame_split in FR. unfold adc_slots in FR.
  (* the 13 saves one sentence each (          speed edit; was `do 13 zstep`) *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. brF_f K0. clear K0.
  (* auipc a2 ; ld a2,GOT ; ld s1 = SHB ; beqz a1 *)
  zstep. zstep. zstep. zstep. brF_f K1. clear K1.
  (* add s11,a1,64 ; srl s9 ; add s9,s9,s1 ; lbu shadow(pv + 64) ; bnez ; ld a2 = zalloc ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 64) 8. sh_rd SZP 8. zstep. zstep. if_false.
  zstep. zstep. brF_f K2. clear K2.
  (* add s2,a1,72 ; srl s6 ; add s6 ; lbu shadow(pv + 72) ; bnez ; ld a2 = zfree ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 72) 9. sh_rd SZP 9. zstep. zstep. if_false.
  zstep. zstep. brF_f K3. clear K3.
  (* add a2,a1,56 ; srl a4 ; add a4 ; lbu shadow(pv + 56) ; bnez ; ld a3 = S ; beqz *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 56) 7. sh_rd SZP 7. zstep. zstep. if_false.
  zstep. zstep. brF_f K4. clear K4.
  (* srl a5,a3,3 ; add a5 ; lbu shadow(S) ; bnez ; ld a5 = S->strm ; beq a5,a1 (taken) *)
  zstep. zstep. replace (Z.shiftr S 3 + 2147450880) with (SVS + 0) by (unfold id in ESVS; rewrite ESVS; lia).
  sh_rd SZS 0. zstep. zstep. if_false. zstep. zstep. if_true.
  (* + 0x114: add a3,a3,8 ; srl a5 ; add a5 ; lb shadow(S + 8) ; bnez ; lw a3 = status *)
  zstep. zstep. zstep. sh_atx ESVS SVS S (S + 8) 1. sh_rd SZS 1. zstep. sx0. zstep. if_false.
  assert (STR : -2^31 <= c_st c < 2^31) by (unfold adc_status_ok in CSO; cbn in CSO; lia).
  zstep. rewrite (Stdio_pure.sx32_small (c_st c)) by lia.
  (* TAIL: from + 0x14c (the status accepted) *)
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a5' a6' : word,
      evtF psegs RNG Q
        (MS (mkR x1 (Z_to_bv 64 (sp + -208)) x3 x4 x5 x6 x7 x8 (Z_to_bv 64 2147450880) (Z_to_bv 64 (-2)) (Z_to_bv 64 pv)
                 (Z_to_bv 64 (pv + 56)) (Z_to_bv 64 (c_st c)) (Z_to_bv 64 (SVP + 7)) a5' a6' x17
                 (Z_to_bv 64 (pv + 72)) x19 (Z_to_bv 64 pd) x21 (Z_to_bv 64 (SVP + 9)) x23 x24
                 (Z_to_bv 64 (SVP + 8)) x26 (Z_to_bv 64 (pv + 64)) x28 x29 x30 x31)
            F (Z_to_bv 64 (AddrA.f_deflateCopy + 0x14c)) fc None M0 (seg_rom psegs)))
  end.
  2: { unfold adc_status_ok in CSO. cbn [In] in CSO.
       destruct CSO as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; rewrite <- E in *.
       (* 42: out of the bitmask's range ; li a5,42 ; beq (taken) *)
       1: { zstep. zstep. zstep. if_true. zstep. zstep. if_true. apply TAIL. }
       (* 666: out of range, not 42, is 666 ; j *)
       7: { zstep. zstep. zstep. if_true. zstep. zstep. if_false. zstep. zstep. if_false. zstep. apply TAIL. }
       (* 57 .. 113: the rodata bitmask has the bit set *)
       all: zstep; zstep; zstep; if_false; zstep; zstep; zstep; zstep; zstep; if_false; apply TAIL. }
  intros a5' a6'.
  (* lbu a0,0(a4) = shadow(pv + 56) ; bnez ; lbu a0,0(s9) = shadow(pv + 64) ; bnez ; sd s4,96(sp) *)
  sh_rd SZP 7. zstep. zstep. if_false. sh_rd SZP 8. zstep. zstep. if_false. zstep.
  (* add s3,a1,80 ; srl s4,s3,3 ; add s4,s4,s1 ; lbu shadow(pv + 80) ; bnez ; sd a1,80(sp) *)
  zstep. zstep. zstep. sh_atx ESVP SVP pv (pv + 80) 10. sh_rd SZP 10. zstep. zstep. if_false. zstep.
  (* ld a3,64(a1) = zalloc ; ld s7,0(a2) = S ; ld a0,0(s3) = opaque ; lui a1,1 ; addw s5,a1,1872 ; li a1,1 ; mv a2,s5 ;
     jalr a3 *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. rewrite ret_pc_even by lia.
  sh_back ESVP SVP pv (pv + 80) 10. sh_back ESVP SVP pv (pv + 72) 9. sh_back ESVP SVP pv (pv + 64) 8.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (RT1 : rt_cellsA mm)
      by (eapply A_hclearA.rt_cellsA_munch; [exact RT| exact MU| exact WM|];
          intros xx Hxx; unfold A_hclearA.A_rt_pages in Hxx; cbn [outside]; repeat split; try exact I; lia)
  end.
  eapply K; [exact MU | exact WM | exact MI | exact RT1 | exact ST | exact FR].
Qed.

End Walk.
