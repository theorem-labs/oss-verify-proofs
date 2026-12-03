(*                     (                             ;              v3, for A_A00 via D6A.AsanCalleeF6a): r2 ASan twin of the
   11-15 D6A/AsanMemcpy6a, module OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AsanMemcpy6a. Text =            relabel/e7
   edition (replay count 0), no hand edit (no image constant: the bridge of D6A.AMemcpyW to Callee6a's asan_memcpy_run6a). *)
(* reloc14 ce21e326a48cdbf425970432387f784b *)
(* mmap-port (A-RT, ASan line,           ): Callee6a r3's asan_memcpy_run6a (the instrumented code's __asan_memcpy),
   bridged once from the evt walks D6A/AMemcpyW (amemcpy_spec for n > 0, amemcpy0_spec for n = 0) through        's
   AUB21/RegsEqv0, with D6A/AsanMemset6a's conversions (cells, the mapped range, shz, the window). The walk's post
   (dst holds src's bytes, the rest unchanged outside the stack window) is Callee6a's agree_out against
   wbytes mem dst bs. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Step Mem Frame Arr MState CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AImg RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a RtCellsA Callee6a AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require AMemcpyW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Module CW := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.AMemcpyW.

(* one byte of a write run *)
Lemma am_wbytes_at : forall bs m (a : Z) (i : nat), 0 <= a -> a + Z.of_nat (length bs) <= 2 ^ 64 ->
  (i < length bs)%nat -> wbytes m (zw a) bs (zw (a + Z.of_nat i)) = nth_error bs i.
Proof.
  induction bs as [|b r IH]; intros m a i Ha Hl Hi; cbn [length] in *; [lia|].
  cbn [wbytes]. change (zw a) with (Mem.wa a). rewrite Mem.wa_succ. change (Mem.wa (a + 1)) with (zw (a + 1)).
  destruct i as [|j].
  - cbn [nth_error]. rewrite Z.add_0_r. rewrite wbytes_inside by (try lia; rewrite u_zw_small by lia; lia).
    replace (bv_eqb (zw a) (Mem.wa a)) with true by (symmetry; apply bv_eqb_refl). reflexivity.
  - cbn [nth_error]. replace (a + Z.of_nat (S j)) with (a + 1 + Z.of_nat j) by lia. apply IH; lia.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : runConstT}.

Theorem asan_memcpy_run6a_ok : asan_memcpy_run6a.
Proof.
  intros mem regs dst src n bs ra sp Hrd H0 Hdn Hs0 Hsn Hdisj MAPD SHZW RTC MI SPLO SPHI SZ0 MAPS SEPD SEPS Hra
    R1 R2 R10 R11 R12.
  destruct RTC as ((_ & SB2) & _ & _ & (RM1 & RM2 & RM3 & _) & (LG1 & LG2)).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  assert (BD : bv_unsigned (reg_get regs 10) = dst) by (rewrite R10; change (zw dst) with (Mem.wa dst); apply Mem.wa_unsigned; lia).
  assert (BS : bv_unsigned (reg_get regs 11) = src) by (rewrite R11; change (zw src) with (Mem.wa src); apply Mem.wa_unsigned; lia).
  assert (BN : bv_unsigned (reg_get regs 12) = Z.of_nat n) by (rewrite R12; change (zw (Z.of_nat n)) with (Mem.wa (Z.of_nat n)); apply Mem.wa_unsigned; lia).
  assert (STK : Frame.stk AI.asegs mem (sp - 4096) sp).
  { replace sp with (sp - 4096 + 4096) at 2 by lia. apply am_mapped_stk; [exact MAPS | lia | lia]. }
  destruct (am_rwc_of_mapped mem dst (Z.of_nat n) MAPD H0 ltac:(lia) ltac:(lia)) as (junk & DST).
  assert (SRC : Mem.bytes_at AI.asegs mem src bs).
  { apply CBr.ov_bytes_at; [lia | rewrite Hlen; lia |].
    rewrite Hlen, OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.ov_rdn. exact Hrd. }
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as FG1.
  pose proof (am_cell_ro_C1 mem _ _ RM2 ltac:(lia) ltac:(lia) ltac:(lia)) as FG2.
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM3 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with AI.asegs in *.
  (* the evt run, on the full footprint *)
  assert (K : ExecF.evtF AI.asegs AFPALL
      (CW.amemcpy_post (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
         (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
         (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
         (@fp_regs fx) (@fp_csr fx) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12) bs (sp - 4096) mem)
      (MState.MS (Frame.mkR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
               (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
               (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
               (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
               (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
               (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31))
          (@fp_regs fx) (Z_to_bv 64 AddrA.f___asan_memcpy) (@fp_csr fx) None mem
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom AI.asegs))).
  { destruct (Nat.eq_dec n 0) as [N0 | NP].
    - eapply (CW.amemcpy0_spec AFPALL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs junk);
        rewrite ?BSP, ?BD, ?BS, ?BN;
        first [ exact MI | exact STK | exact FG1 | exact FG2 | exact REAL | exact SRC | exact DST
              | rewrite Nat2Z.id; exact Hlen | subst n; reflexivity
              | apply am_rng_all; lia | unfold SH.KHIGH; lia | lia ].
    - destruct (SHZW ltac:(lia)) as (SHZS & SHZD & (AMS & NSZ & WINS) & (AMD & _ & WIND)).
      destruct (am_win mem src (Z.of_nat n) Hs0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia) WINS)
        as (R1W & WR1).
      destruct (am_win mem dst (Z.of_nat n) H0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia) WIND)
        as (R2W & WR2).
      eapply (CW.amemcpy_spec AFPALL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs junk
                (64 * (src / 64)) (64 * ((src + Z.of_nat n + 63) / 64))
                (64 * (dst / 64)) (64 * ((dst + Z.of_nat n + 63) / 64))).
        all: rewrite ?BSP, ?BD, ?BS, ?BN.
        all: try first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact FG1 | exact FG2 | exact REAL
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2 ].
        all: try (apply am_app_blk; [lia | exact AMS]).
        all: try (apply am_app_blk; [lia | exact AMD]).
        all: try (apply am_unpoisoned_of_shz; [| | | exact SHZS]; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia]).
        all: try (apply am_unpoisoned_of_shz; [| | | exact SHZD]; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia]).
        all: try (only 12: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 11: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 10: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 9: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 8: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 7: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 6: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 5: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 4: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 3: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 2: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: try (only 1: (first [(apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; unfold amem_rng, SHB, HIGHMEM_LO in AMS, AMD; clear - Hs0 H0 AMS AMD NSZ; Z.div_mod_to_equations; lia) | (apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia)])).
        all: first [ unfold SH.KHIGH; lia | lia ]. }
  (* the Part D start state is equivalent to the kit's *)
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 AddrA.f___asan_memcpy) mem
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom AI.asegs)) as E0.
  destruct (RE.evtF_eqv0 AI.asegs _ _ _ _ K E0) as (ms1 & ms2 & Q & RUN & E1).
  unfold CW.amemcpy_post in Q.
  destruct Q as (t0 & t1 & t2 & a1' & a2' & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MUB & WM & MI' & ST' & RW' & _).
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite am_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
  assert (RUN' : msteps s6a_segs (mkst regs (zw A6A_ASAN_MEMCPY) mem s6a_rom) (mkst (ms_regs ms2) ra m' s6a_rom)).
  { replace (zw A6A_ASAN_MEMCPY) with (Z_to_bv 64 AddrA.f___asan_memcpy) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.PropExec.seg_rom AI.asegs).
    change s6a_segs with AI.asegs. rewrite <- EQ. exact RUN. }
  pose proof (MG.msteps_mem_grows _ _ _ RUN') as GROW. cbn [ms_mem mkst] in GROW.
  exists (ms_regs ms2), m'.
  split; [exact RUN'|].
  split; [rewrite <- (ER 10%bv eq_refl), <- R10; reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !am_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  rewrite BD, BN, BSP in *.
  split.
  { (* dst holds bs; outside it and the stack window nothing changed *)
    intros x Hx. unfold stk_out in Hx. cbn [in_franges] in Hx.
    destruct (Z_le_gt_dec dst (bv_unsigned x)) as [L1|L1];
      [destruct (Z_lt_ge_dec (bv_unsigned x) (dst + Z.of_nat n)) as [L2|L2]|].
    - set (i := Z.to_nat (bv_unsigned x - dst)).
      assert (XE : x = zw (dst + Z.of_nat i)).
      { subst i. rewrite Z2Nat.id by lia. replace (dst + (bv_unsigned x - dst)) with (bv_unsigned x) by lia.
        symmetry. apply MState.Z_to_bv_bv_unsigned. }
      rewrite XE. rewrite am_wbytes_at by lia.
      destruct RW' as [[_ (_ & _ & BA)] _]. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
      specialize (BA i ltac:(lia)).
      assert (Hm : m' (zw (dst + Z.of_nat i)) <> None) by (apply GROW, MAPD; rewrite u_zw_small by lia; lia).
      unfold Mem.mrd in BA. change (Mem.wa (dst + Z.of_nat i)) with (zw (dst + Z.of_nat i)) in BA.
      destruct (m' (zw (dst + Z.of_nat i))); [exact BA | contradiction].
    - rewrite wbytes_inside by lia. apply MUB. cbn [Frame.outside]. repeat split; try exact I; intro; apply Hx; lia.
    - rewrite wbytes_inside by lia. apply MUB. cbn [Frame.outside]. repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { (* the stack window's shadow stays zero *)
    unfold stk_shz0, shz0 in SZ0 |- *.
    apply (Frame.munch_weaken _ ([(sp - 2240, sp)] ++ (if Nat.eq_dec n 0 then [] else [(dst, dst + Z.of_nat n)]))) in MUB.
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

End FXG.
