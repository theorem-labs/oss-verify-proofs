(*                      (           's              e1, Sp kits under       ) (api r2         , ASAN+UBSAN pin                     , lps         ):                                  ,                
   11-15 ASan+UBSan text D17b/Both/D6A/AsanCalleeF6a.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpX -> DU/Tr2/PSpX). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* reloc14 ff02b31898bb2a312af19d1399e0fc59 *)
(* mmap-port (A-RT, ASan line,           ): the proofs of D6A/CalleeF6a's footprint-form contracts. Each is its evt
   walk at the caller's footprint (no AFPALL bridge, no register-form bridge): D6A/AMemsetW for __asan_memset. The
   premises turn into the walk's as in D6A/AsanMemset6a (whose helper lemmas are reused); the memory's growth comes
   from the footprint run itself (ExecF.mstepsF_msteps, IK/MstepsGrows). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState CellBridge PropExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeI6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AMemsetW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AMemcpyW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemcpy6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AStrlenW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AIStrlenW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanStrlen6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import LiaFast.   (*                 step 3 (           ), LAST import; Section FXG has Context only *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                         step 1 *)

Module AI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.
Module MG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.MstepsGrows.
Module AW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AMemsetW.
Module AE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.
Module XF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemset6a.
Module RE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21.RegsEqv0.
Module CW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AMemcpyW.
Module MC6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemcpy6a.
Module SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AIStrlenW.
Module ST6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanStrlen6a.

Lemma ms_eqv0_self : forall ms, RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply RE.regs_eqv0_refl|]. repeat split. Qed.

Section FXG.
Context {rc : runConstT}.

Theorem asan_memset_run6aF_ok : asan_memset_run6aF.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst c n
    H0 Hn Hdn Hc MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEP A0 A1 A2 RIMG RSTK RD RWIN.
  destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & _ & RM4) & (LG1 & LG2)).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (BD : bv_unsigned a0 = dst) by (subst a0; apply MState.unsigned_lit; lia).
  assert (BC : bv_unsigned a1 = c) by (subst a1; apply MState.unsigned_lit; lia).
  assert (BN : bv_unsigned a2 = n) by (subst a2; apply MState.unsigned_lit; lia).
  assert (STK : Frame.stk AI.asegs mem (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia. apply MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
  destruct (MS6.am_rwc_of_mapped mem dst n MAPD H0 Hn ltac:(lia)) as (junk & DST).
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as FG1.
  pose proof (MS6.am_cell_ro_C1 mem _ _ RM2 ltac:(lia) ltac:(lia) ltac:(lia)) as FG2.
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM4 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with AI.asegs in *.
  replace (Z_to_bv 64 A6A_ASAN_MEMSET) with (Z_to_bv 64 AddrAU.f___asan_memset) by (apply bv_eq; reflexivity).
  (* the walk at the caller's footprint *)
  assert (K : XF.evtF AI.asegs RNG
      (AW.amemset_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc a0 a1 a2 (bv_unsigned sp - 4096) mem)
      (MState.MS (Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAU.f___asan_memset) fc None mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs))).
  { destruct (Z.eq_dec n 0) as [N0 | NP].
    - eapply AW.amemset0_spec; rewrite ?BD, ?BN;
        first [ exact MI | exact STK | exact FG1 | exact FG2 | exact REAL | exact DST | exact N0 | exact RIMG | exact RD
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | unfold SH.KHIGH; lia | lia ].
    - destruct (SHZW ltac:(lia)) as (SHZ & AMR & NSZ & WIN).
      destruct (MS6.am_win mem dst n H0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia) WIN) as (R2W & WR2).
      pose proof (RWIN ltac:(lia)) as RW. unfold win_shad_rng in RW.
      eapply (AW.amemset_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ junk
                (64 * (dst / 64)) (64 * ((dst + n + 63) / 64))); rewrite ?BD, ?BN;
        first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact FG1 | exact FG2 | exact REAL
              | exact DST | exact R2W | exact WR2 | exact RIMG | exact RD | exact RW
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMR]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMR; lia | exact SHZ]
              | unfold SH.KHIGH; lia | lia ]. }
  destruct K as (ms2 & RUN & Q).
  (* the memory grows along the run (through        's register-form bridge, onto Part D's msteps) *)
  destruct (RE.mstepsF_eqv0 AI.asegs RNG _ _ RUN _ (ms_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold AW.amemset_post in Q.
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW').
  cbn [ms_mem MState.MS] in GROW.
  unfold asan_memsetF_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [subst a0; reflexivity|].
  rewrite BD, BN in *. rewrite BC in RW'.
  split.
  { (* filled *)
    intros x Hx. destruct RW' as [[_ (_ & _ & BA)] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
    specialize (BA (Z.to_nat (bv_unsigned x - dst))). rewrite repeat_length in BA.
    specialize (BA ltac:(lia)). rewrite nth_error_repeat in BA by lia.
    replace (dst + Z.of_nat (Z.to_nat (bv_unsigned x - dst))) with (bv_unsigned x) in BA by lia.
    rewrite MState.Z_to_bv_bv_unsigned in BA.
    assert (Hm : m' x <> None) by (apply GROW, MAPD; exact Hx).
    unfold Mem.mrd in BA. destruct (m' x) as [b|]; [|contradiction]. rewrite BA. reflexivity. }
  split.
  { (* only the range and the stack window change *)
    intros x Hx. apply MUB. cbn [Frame.outside]. unfold stk_out, AM_STK in Hx. cbn [in_franges] in Hx.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { (* the stack window's shadow stays zero *)
    unfold stk_shz0, shz0 in SZ0 |- *. unfold AM_STK.
    apply (Frame.munch_weaken _ ([(bv_unsigned sp - 2224, bv_unsigned sp)] ++ (if Z.eq_dec n 0 then [] else [(dst, dst + n)]))) in MUB.
    2:{ unfold Frame.sub_fp. intros y Hy. destruct (Z.eq_dec n 0); cbn [app Frame.outside] in Hy |- *; intuition lia. }
    eapply Arr.u8ro_transport; [exact SZ0 | exact MUB |].
    rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    destruct (Z.eq_dec n 0) as [N0 | NP]; cbn [app Frame.disjoint_from].
    - split; [|exact I]. Z.div_mod_to_equations; lia.
    - destruct (SHZW ltac:(lia)) as (_ & AMR & _). unfold amem_rng, SHB, HIGHMEM_LO in AMR.
      split; [Z.div_mod_to_equations; lia|]. split; [|exact I]. Z.div_mod_to_equations; lia. }
  split; [exact GROW|].
  exact MI'.
Qed.

Theorem asan_memcpy_run6aF_ok : asan_memcpy_run6aF.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    dst src n bs Hrd H0 Hdn Hs0 Hsn Hdisj MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEPD SEPS A0 A1 A2 RIMG RSTK RS RD RWIN.
  destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & RM3 & _) & (LG1 & LG2)).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (BD : bv_unsigned a0 = dst) by (subst a0; apply MState.unsigned_lit; lia).
  assert (BS : bv_unsigned a1 = src) by (subst a1; apply MState.unsigned_lit; lia).
  assert (BN : bv_unsigned a2 = Z.of_nat n) by (subst a2; apply MState.unsigned_lit; lia).
  assert (STK : Frame.stk AI.asegs mem (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia. apply MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
  destruct (MS6.am_rwc_of_mapped mem dst (Z.of_nat n) MAPD H0 ltac:(lia) ltac:(lia)) as (junk & DST).
  assert (SRC : Mem.bytes_at AI.asegs mem src bs).
  { apply CBr.ov_bytes_at; [lia | rewrite Hlen; lia |].
    rewrite Hlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.ov_rdn. exact Hrd. }
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as FG1.
  pose proof (MS6.am_cell_ro_C1 mem _ _ RM2 ltac:(lia) ltac:(lia) ltac:(lia)) as FG2.
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM3 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with AI.asegs in *.
  replace (Z_to_bv 64 A6A_ASAN_MEMCPY) with (Z_to_bv 64 AddrAU.f___asan_memcpy) by (apply bv_eq; reflexivity).
  (* the walk at the caller's footprint *)
  assert (K : XF.evtF AI.asegs RNG
      (CW.amemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc a0 a1 a2 bs (bv_unsigned sp - 4096) mem)
      (MState.MS (Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs))).
  { destruct (Nat.eq_dec n 0) as [N0 | NP].
    - eapply (CW.amemcpy0_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs junk);
        rewrite ?BD, ?BS, ?BN;
        first [ exact MI | exact STK | exact FG1 | exact FG2 | exact REAL | exact SRC | exact DST | exact RIMG
              | exact RS | exact RD
              | rewrite Nat2Z.id; exact Hlen | subst n; reflexivity
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | unfold SH.KHIGH; lia | lia ].
    - destruct (SHZW ltac:(lia)) as (SHZS & SHZD & (AMS & NSZ & WINS) & (AMD & _ & WIND)).
      destruct (MS6.am_win mem src (Z.of_nat n) Hs0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia) WINS)
        as (R1W & WR1).
      destruct (MS6.am_win mem dst (Z.of_nat n) H0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia) WIND)
        as (R2W & WR2).
      destruct (RWIN ltac:(lia)) as (RW1 & RW2). unfold win_shad_rng in RW1, RW2.
      (*                 the 11-15 single sentence (3.7 s u) split into one sentence per alternative class, same tactics in
         the same order per goal; lia runs under LiaFast (last import) *)
      eapply (CW.amemcpy_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs junk
                (64 * (src / 64)) (64 * ((src + Z.of_nat n + 63) / 64))
                (64 * (dst / 64)) (64 * ((dst + Z.of_nat n + 63) / 64))).
      all: rewrite ?BD, ?BS, ?BN.
      all: try first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact FG1 | exact FG2 | exact REAL
                     | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
                     | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2 ].
      all: try (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK).
      all: try first [ apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD] ].
      all: try first [ apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
                     | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD] ].
      all: first [ unfold SH.KHIGH; lia | lia ]. }
  destruct K as (ms2 & RUN & Q).
  destruct (RE.mstepsF_eqv0 AI.asegs RNG _ _ RUN _ (ms_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold CW.amemcpy_post in Q.
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW' & _).
  cbn [ms_mem MState.MS] in GROW.
  unfold asan_memcpyF_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [subst a0; reflexivity|].
  rewrite BD, BN in *.
  split.
  { (* dst holds bs; outside it and the stack window nothing changed *)
    intros x Hx. unfold stk_out, AM_STK in Hx. cbn [in_franges] in Hx.
    destruct (Z_le_gt_dec dst (bv_unsigned x)) as [L1|L1];
      [destruct (Z_lt_ge_dec (bv_unsigned x) (dst + Z.of_nat n)) as [L2|L2]|].
    - set (i := Z.to_nat (bv_unsigned x - dst)).
      assert (XE : x = zw (dst + Z.of_nat i)).
      { subst i. rewrite Z2Nat.id by lia. replace (dst + (bv_unsigned x - dst)) with (bv_unsigned x) by lia.
        symmetry. apply MState.Z_to_bv_bv_unsigned. }
      rewrite XE. rewrite MC6.am_wbytes_at by lia.
      destruct RW' as [[_ (_ & _ & BA)] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      specialize (BA i ltac:(lia)).
      assert (Hm : m' (zw (dst + Z.of_nat i)) <> None) by (apply GROW, MAPD; rewrite u_zw_small by lia; lia).
      unfold Mem.mrd in BA. change (Mem.wa (dst + Z.of_nat i)) with (zw (dst + Z.of_nat i)) in BA.
      destruct (m' (zw (dst + Z.of_nat i))); [exact BA | contradiction].
    - rewrite wbytes_inside by lia. apply MUB. cbn [Frame.outside]. repeat split; try exact I; intro; apply Hx; lia.
    - rewrite wbytes_inside by lia. apply MUB. cbn [Frame.outside]. repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { (* the stack window's shadow stays zero *)
    unfold stk_shz0, shz0 in SZ0 |- *. unfold AM_STK.
    apply (Frame.munch_weaken _ ([(bv_unsigned sp - 2240, bv_unsigned sp)] ++ (if Nat.eq_dec n 0 then [] else [(dst, dst + Z.of_nat n)]))) in MUB.
    2:{ unfold Frame.sub_fp. intros y Hy. destruct (Nat.eq_dec n 0); cbn [app Frame.outside] in Hy |- *; intuition lia. }
    eapply Arr.u8ro_transport; [exact SZ0 | exact MUB |].
    rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    destruct (Nat.eq_dec n 0) as [N0 | NP]; cbn [app Frame.disjoint_from].
    - split; [|exact I]. Z.div_mod_to_equations; lia.
    - destruct (SHZW ltac:(lia)) as (_ & _ & _ & (AMD & _)). unfold amem_rng, SHB, HIGHMEM_LO in AMD.
      split; [Z.div_mod_to_equations; lia|]. split; [|exact I]. Z.div_mod_to_equations; lia. }
  split; [exact GROW|].
  exact MI'.
Qed.

Theorem strlen_run6aF_ok : strlen_run6aF.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    s str slack Hrd NONUL PAD Hs0 Hs1 SHZ WIN RTC RRS MI SPLO SPHI SZ0 MAPS SEP A0 RIMG RSTK RS RW.
  destruct RTC as ((_ & SB2) & _ & _ & _ & (LG1 & LG2)).
  destruct RRS as (RS1 & RS2 & INI).
  destruct WIN as (AMR & NSZ & WIN).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO. unfold amem_rng, SHB, HIGHMEM_LO in AMR. unfold win_shad_rng in RW.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen. rewrite length_app in Hlen. cbn [length] in Hlen.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (BD : bv_unsigned a0 = s) by (subst a0; apply MState.unsigned_lit; lia).
  assert (STK : Frame.stk AI.asegs mem (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia. apply MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
  assert (STR : Mem.bytes_at AI.asegs mem s (str ++ Z_to_bv 8 0 :: slack)).
  { apply CBr.ov_bytes_at; [lia | rewrite length_app; cbn [length]; lia |].
    rewrite length_app. cbn [length]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.ov_rdn. exact Hrd. }
  change s6a_segs with AI.asegs in *.
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RS1 ltac:(lia) ltac:(lia)) as REALS.
  pose proof (MS6.am_cell_ro_C1 mem _ _ RS2 ltac:(lia) ltac:(lia) ltac:(lia)) as FLG.
  pose proof (ST6.am_ro_word mem AddrAU.a_strlen_1 AStrlenW.CMAGIC MI ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(lia)) as RO1.
  pose proof (ST6.am_ro_word mem AddrAU.a_strlen_2 AStrlenW.HIGHS MI ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(lia)) as RO2.
  destruct (MS6.am_win mem s (Z.of_nat (length str) + 1) Hs0 ltac:(lia) ltac:(lia) WIN) as (R2W & WR2).
  replace (Z_to_bv 64 A6A_STRLEN_TR) with (Z_to_bv 64 AddrAU.f___interceptor_trampoline_strlen) by (apply bv_eq; reflexivity).
  (* the walk at the caller's footprint *)
  assert (K : XF.evtF AI.asegs RNG
      (SW.aistrlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc (Z.of_nat (length str)) (bv_unsigned sp - 4096) mem)
      (MState.MS (Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAU.f___interceptor_trampoline_strlen) fc None mem (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs))).
  { eapply (SW.aistrlen_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ str slack
              (64 * (s / 64)) (64 * ((s + (Z.of_nat (length str) + 1) + 63) / 64)));
      rewrite ?BD;
      first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact INI | exact REALS | exact FLG
            | exact STR | exact NONUL | exact PAD | exact RO1 | exact RO2 | exact R2W | exact WR2 | exact RIMG
            | exact RW
            | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
            | (replace (Z.of_nat (length str) + 1 + Z.of_nat (length slack)) with
                 (Z.of_nat (length str) + 1 + Z.of_nat (length slack)) by lia; exact RS)
            | apply MS6.am_app_blk; [lia | unfold amem_rng, SHB, HIGHMEM_LO; lia]
            | apply MS6.am_unpoisoned_of_shz; [lia | lia | lia | exact SHZ]
            | unfold SH.KHIGH; lia | lia ]. }
  destruct K as (ms2 & RUN & Q).
  destruct (RE.mstepsF_eqv0 AI.asegs RNG _ _ RUN _ (ms_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold SW.aistrlen_post in Q.
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST').
  cbn [ms_mem MState.MS] in GROW.
  unfold strlenF_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [reflexivity|].
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold stk_out, AM_STK in Hx. cbn [in_franges] in Hx.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { unfold stk_shz0, shz0 in SZ0 |- *. unfold AM_STK.
    eapply Arr.u8ro_transport; [exact SZ0 | exact MUB |].
    rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    cbn [Frame.disjoint_from]. split; [|exact I]. Z.div_mod_to_equations; lia. }
  split; [exact GROW|].
  exact MI'.
Qed.

End FXG.
