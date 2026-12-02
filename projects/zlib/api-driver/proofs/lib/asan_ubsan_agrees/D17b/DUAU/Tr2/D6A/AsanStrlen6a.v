(*                      (           's              e1, Sp kits under       ) (api r2         , ASAN+UBSAN pin                     , lps         ):                                 ,                
   11-15 ASan+UBSan text D17b/Both/D6A/AsanStrlen6a.v (            unreplayed edition, md5                                 ) by                    e1: module paths
   only (D17b/Both -> D17b/DUAU/Tr2, AddrA -> AddrAU, DAImg -> DAUImg, DU/Sp/USpX -> DU/Tr2/PSpX). Image values: see
   the RETARGET notes below this header (none yet = the 11-15 values). *)
(* reloc14 5ef25be6d5ade888cefbca3a18cede61 *)
(* mmap-port (A-RT part 3, ASan line,           ): CalleeI6a.strlen_run6a, bridged once from the evt walk
   D6A/AIStrlenW (aistrlen_spec) through        's AUB21/RegsEqv0, with D6A/AsanMemset6a's conversions; the rodata
   constants of musl's zero-byte test come from the image (Lib.Image.ro_cells_image). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Step Mem Frame Arr MState CellBridge Image.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require RtCells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeI6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import AsanMemset6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AStrlenW. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require AIStrlenW.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                         step 1 *)

Module SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.AIStrlenW.

(* an image word of the read-only data as a one-cell ro_cells fact *)
Lemma am_ro_word : forall m (A v : Z), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv AI.asegs m ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image.ro_bytes_b AI.asegs A (Mem.le8 (Z_to_bv 64 v)) = true ->
  0 <= A -> A + 8 <= 2 ^ 64 -> Step.ro_cells AI.asegs m A [Cells.C8 (Z_to_bv 64 v)].
Proof.
  intros m A v MI H HA HB.
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Image.ro_cells_image AI.asegs m A (Mem.le8 (Z_to_bv 64 v)) MI H HA
                ltac:(rewrite Mem.length_le8; lia)) as R.
  destruct R as [_ BA]. split; [cbn; tauto|]. cbn [cells_bytes cbytes] in BA |- *. exact BA.
Qed.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.
Context {rc : runConstT}.

Theorem strlen_run6a_ok : strlen_run6a.
Proof.
  intros mem regs s str slack ra sp Hrd NONUL PAD Hs0 Hs1 SHZ WIN RTC RRS MI SPLO SPHI SZ0 MAPS SEP Hra R1 R2 R10.
  destruct RTC as ((_ & SB2) & _ & _ & _ & (LG1 & LG2)).
  destruct RRS as (RS1 & RS2 & INI).
  destruct WIN as (AMR & NSZ & WIN).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO. unfold amem_rng, SHB, HIGHMEM_LO in AMR.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen. rewrite length_app in Hlen. cbn [length] in Hlen.
  assert (BSP : bv_unsigned (reg_get regs 2) = sp) by (rewrite R2; change (zw sp) with (Mem.wa sp); apply Mem.wa_unsigned; lia).
  assert (BD : bv_unsigned (reg_get regs 10) = s) by (rewrite R10; change (zw s) with (Mem.wa s); apply Mem.wa_unsigned; lia).
  assert (STK : Frame.stk AI.asegs mem (sp - 4096) sp).
  { replace sp with (sp - 4096 + 4096) at 2 by lia. apply am_mapped_stk; [exact MAPS | lia | lia]. }
  assert (STR : Mem.bytes_at AI.asegs mem s (str ++ Z_to_bv 8 0 :: slack)).
  { apply CBr.ov_bytes_at; [lia | rewrite length_app; cbn [length]; lia |].
    rewrite length_app. cbn [length]. rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.ov_rdn. exact Hrd. }
  change s6a_segs with AI.asegs in *.
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RS1 ltac:(lia) ltac:(lia)) as REALS.
  pose proof (am_cell_ro_C1 mem _ _ RS2 ltac:(lia) ltac:(lia) ltac:(lia)) as FLG.
  pose proof (am_ro_word mem AddrAU.a_strlen_1 AStrlenW.CMAGIC MI ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(lia)) as RO1.
  pose proof (am_ro_word mem AddrAU.a_strlen_2 AStrlenW.HIGHS MI ltac:(vm_compute; reflexivity) ltac:(lia) ltac:(lia)) as RO2.
  destruct (am_win mem s (Z.of_nat (length str) + 1) Hs0 ltac:(lia) ltac:(lia) WIN) as (R2W & WR2).
  (* the evt run, on the full footprint *)
  assert (K : ExecF.evtF AI.asegs AFPALL
      (SW.aistrlen_post (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 8)
         (reg_get regs 9) (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
         (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
         (@fp_regs fx) (@fp_csr fx) (Z.of_nat (length str)) (sp - 4096) mem)
      (MState.MS (Frame.mkR (reg_get regs 1) (reg_get regs 2) (reg_get regs 3) (reg_get regs 4) (reg_get regs 5) (reg_get regs 6)
               (reg_get regs 7) (reg_get regs 8) (reg_get regs 9) (reg_get regs 10) (reg_get regs 11) (reg_get regs 12)
               (reg_get regs 13) (reg_get regs 14) (reg_get regs 15) (reg_get regs 16) (reg_get regs 17)
               (reg_get regs 18) (reg_get regs 19) (reg_get regs 20) (reg_get regs 21) (reg_get regs 22)
               (reg_get regs 23) (reg_get regs 24) (reg_get regs 25) (reg_get regs 26) (reg_get regs 27)
               (reg_get regs 28) (reg_get regs 29) (reg_get regs 30) (reg_get regs 31))
          (@fp_regs fx) (Z_to_bv 64 AddrAU.f___interceptor_trampoline_strlen) (@fp_csr fx) None mem
          (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs))).
  { eapply (SW.aistrlen_spec AFPALL _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ str slack
              (64 * (s / 64)) (64 * ((s + (Z.of_nat (length str) + 1) + 63) / 64)));
      rewrite ?BSP, ?BD;
      first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact INI | exact REALS | exact FLG
            | exact STR | exact NONUL | exact PAD | exact RO1 | exact RO2 | exact R2W | exact WR2
            | apply am_app_blk; [lia | unfold amem_rng, SHB, HIGHMEM_LO; lia]
            | apply am_unpoisoned_of_shz; [lia | lia | lia | exact SHZ]
            | apply am_rng_all; unfold AE.shad, AE.ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia
            | unfold SH.KHIGH; lia | lia ]. }
  (* the Part D start state is equivalent to the kit's *)
  pose proof (RE.mkst_eqv0_MS fx regs (Z_to_bv 64 AddrAU.f___interceptor_trampoline_strlen) mem
                (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs)) as E0.
  destruct (RE.evtF_eqv0 AI.asegs _ _ _ _ K E0) as (ms1 & ms2 & Q & RUN & E1).
  unfold SW.aistrlen_post in Q.
  destruct Q as (t0 & t1 & t2 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & m' & -> & MUB & WM & MI' & ST').
  pose proof (RE.eqv0_MS_mkst fx _ _ _ _ ms2 E1) as EQ.
  destruct E1 as (ER & _).
  rewrite am_ret_pc_of_ret_ok in EQ by (rewrite R1; exact Hra). rewrite R1 in EQ.
  assert (RUN' : msteps s6a_segs (mkst regs (zw A6A_STRLEN_TR) mem s6a_rom) (mkst (ms_regs ms2) ra m' s6a_rom)).
  { replace (zw A6A_STRLEN_TR) with (Z_to_bv 64 AddrAU.f___interceptor_trampoline_strlen) by (apply bv_eq; reflexivity).
    change s6a_rom with (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom AI.asegs).
    change s6a_segs with AI.asegs. rewrite <- EQ. exact RUN. }
  pose proof (MG.msteps_mem_grows _ _ _ RUN') as GROW. cbn [ms_mem mkst] in GROW.
  exists (ms_regs ms2), m'.
  split; [exact RUN'|].
  split; [rewrite <- (ER 10%bv eq_refl); reflexivity|].
  split; [rewrite <- (ER 2%bv eq_refl); exact R2|].
  split.
  { intros r Hr. pose proof (RE.reg_enum0 r) as HI. unfold RE.all_regs0 in HI. cbn [In] in HI.
    repeat (destruct HI as [<- | HI];
      [ first [ (vm_compute in Hr; discriminate Hr)
              | reflexivity
              | (rewrite !am_getr_nz0 by reflexivity; match goal with |- reg_get _ ?K = _ => rewrite <- (ER K eq_refl) end; reflexivity) ] |]).
    destruct HI. }
  rewrite BSP in *.
  split.
  { intros x Hx. apply MUB. cbn [Frame.outside]. unfold stk_out in Hx. cbn [in_franges] in Hx.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  { unfold stk_shz0, shz0 in SZ0 |- *.
    eapply Arr.u8ro_transport; [exact SZ0 | exact MUB |].
    rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    cbn [Frame.disjoint_from]. split; [|exact I]. Z.div_mod_to_equations; lia. }
  split; [exact GROW|].
  exact MI'.
Qed.

End FXG.
