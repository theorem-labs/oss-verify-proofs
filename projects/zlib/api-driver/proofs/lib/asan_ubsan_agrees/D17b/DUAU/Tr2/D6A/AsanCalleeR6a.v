(*                        (api r2         , ASAN+UBSAN pin         , lps         ),              D17b/DUAU/Tr2/D6A/AsanCalleeR6a, ported
   from the 11-15 ASan+UBSan text D17b/Both/D6A/AsanCalleeR6a.v (            unreplayed edition, md5                                 ) by                    
   module paths (                       path rule) and 4 image addresses relabelled to D17b/DUAU/AddrAU symbol +
   offset (the walked runtime functions are BYTECMP-equal to the 11-15 build). *)
(* reloc14 30f1dae5175370e834e4740b98f44370 *)
(* mmap-port (A-RT, ASan line,           ;           's fit issue       ): the proofs of D6A/CalleeR6a's
   asan_memset_run6aR / asan_memcpy_run6aR. Each is D6A/AsanCalleeF6a's proof with the destination cells taken from
   the premise (no `mapped`), and the destination stated as the walk's own rw_cells in the post. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AMemsetW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AMemcpyW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AsanMemcpy6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module AI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.
Module SH := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.
Module CBr := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.CellBridge.
Module MG := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK.MstepsGrows.
Module AW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AMemsetW.
Module XF := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.
Module MS6 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AsanMemset6a.
Module RE := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21.RegsEqv0.
Module CW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AMemcpyW.

Lemma msr_eqv0_self : forall ms, RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply RE.regs_eqv0_refl|]. repeat split. Qed.

Section FXG.
Context {rc : runConstT}.

Theorem asan_memset_run6aR_ok : asan_memset_run6aR.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem dst c n
    junk H0 Hn Hdn Hc DST SHZW RTC MI SPLO SPHI SZ0 MAPS SEP A0 A1 A2 RIMG RSTK RD RWIN.
  destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & _ & RM4) & (LG1 & LG2)).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (BD : bv_unsigned a0 = dst) by (subst a0; apply MState.unsigned_lit; lia).
  assert (BC : bv_unsigned a1 = c) by (subst a1; apply MState.unsigned_lit; lia).
  assert (BN : bv_unsigned a2 = n) by (subst a2; apply MState.unsigned_lit; lia).
  assert (STK : Frame.stk AI.asegs mem (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia. apply MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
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
  destruct (RE.mstepsF_eqv0 AI.asegs RNG _ _ RUN _ (msr_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold AW.amemset_post in Q.
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW').
  cbn [ms_mem MState.MS] in GROW.
  unfold asan_memsetR_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [subst a0; reflexivity|].
  rewrite BD, BN in *. rewrite BC in RW'.
  split; [exact RW'|].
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

Theorem asan_memcpy_run6aR_ok : asan_memcpy_run6aR.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    dst src n bs junk Hrd H0 Hdn Hs0 Hsn Hdisj DST0 SHZW RTC MI SPLO SPHI SZ0 MAPS SEPD SEPS A0 A1 A2 RIMG RSTK RS RD RWIN.
  destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & RM3 & _) & (LG1 & LG2)).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (BD : bv_unsigned a0 = dst) by (subst a0; apply MState.unsigned_lit; lia).
  assert (BS : bv_unsigned a1 = src) by (subst a1; apply MState.unsigned_lit; lia).
  assert (BN : bv_unsigned a2 = Z.of_nat n) by (subst a2; apply MState.unsigned_lit; lia).
  assert (STK : Frame.stk AI.asegs mem (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia. apply MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
  assert (DST : Step.rw_cells AI.asegs mem dst [CB (Z.to_nat (Z.of_nat n)) junk]) by (rewrite Nat2Z.id; exact DST0).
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
      (*      speed split (           ): the 11-15 single sentence `eapply ..; rewrite ..; first [..]` as the eapply and
         staged passes over its goals in the same order: the exact premises, then the structured ones, then lia *)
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
  destruct (RE.mstepsF_eqv0 AI.asegs RNG _ _ RUN _ (msr_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold CW.amemcpy_post in Q.
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW' & _).
  cbn [ms_mem MState.MS] in GROW.
  unfold asan_memcpyR_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [subst a0; reflexivity|].
  rewrite BD, BN in *. rewrite Hlen.
  split; [rewrite Nat2Z.id in RW'; exact RW'|].
  split.
  { (* only the range and the stack window change *)
    intros x Hx. apply MUB. cbn [Frame.outside]. unfold stk_out, AM_STK in Hx. cbn [in_franges] in Hx.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { (* the stack window's shadow stays zero *)
    unfold stk_shz0, shz0 in SZ0 |- *. unfold AM_STK.
    apply (Frame.munch_weaken _ ([(bv_unsigned sp - 2240, bv_unsigned sp)] ++ (if Nat.eq_dec n 0 then [] else [(dst, dst + Z.of_nat n)]))) in MUB.
    2:{ unfold Frame.sub_fp. intros y Hy. destruct (Nat.eq_dec n 0); cbn [app Frame.outside] in Hy |- *.
        - intuition lia.
        - intuition lia. }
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

End FXG.
