(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require GzipMemcpyInterceptorAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompStaticOutputAU.
 
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem Frame Arr MState CellBridge PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require RtCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeI6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import CalleeF6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AMemsetW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanMemset6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AMemcpyW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanMemcpy6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AStrlenW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AIStrlenW. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanStrlen6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import LiaFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.
Module SH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.
Module CBr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.
Module MG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK.MstepsGrows.
Module AW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AMemsetW.
Module AE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.
Module XF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module MS6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.
Module RE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21.RegsEqv0.
Module CW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A.GzipMemcpyInterceptorAU.
Module MC6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemcpy6a.
Module SW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AIStrlenW.
Module ST6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanStrlen6a.

Lemma ms_eqv0_self : forall ms, RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply RE.regs_eqv0_refl|]. repeat split. Qed.

Section FXG.
Context {rc : runConstT}.

Definition asan_memcpyF_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (FR : bvmap 5 word) (fc : bv 32)
    (mem : word -> option byte) (dst : Z) (bs : list byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (mem' : word -> option byte),
    ms' = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) a1 a2 a3 a4 a5 a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            FR (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.ret_pc ra) fc None mem'
            (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs)
    /\ agree_out (stk_out (bv_unsigned sp) AM_STK) (wbytes mem (zw dst) bs) mem'
    /\ stk_shz0 s6a_segs mem' (bv_unsigned sp) AM_STK
    /\ (forall x, mem x <> None -> mem' x <> None)
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem'.

Definition asan_memcpy_run6aF : Prop :=
  forall (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (FR : bvmap 5 word) (fc : bv 32) (mem : word -> option byte) (dst src : Z) (n : nat) (bs : list byte),
    rdn s6a_segs mem (zw src) n = Some bs ->
    0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
    (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
    GzipDecompStaticOutputAU.backed mem dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> shz s6a_segs mem src (Z.of_nat n) /\ shz s6a_segs mem dst (Z.of_nat n)
                       /\ asan_win mem src (Z.of_nat n) /\ asan_win mem dst (Z.of_nat n)) ->
    rt_cellsA mem -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.mem_inv s6a_segs mem ->
    HIGHMEM_LO <= bv_unsigned sp - AM_STK -> bv_unsigned sp <= 2 ^ 47 ->
    stk_shz0 s6a_segs mem (bv_unsigned sp) AM_STK -> mapped mem (bv_unsigned sp - AM_STK) AM_STK ->
    (dst + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= dst) ->
    (src + Z.of_nat n <= bv_unsigned sp - AM_STK \/ bv_unsigned sp <= src) ->
    a0 = Z_to_bv 64 dst -> a1 = Z_to_bv 64 src -> a2 = Z_to_bv 64 (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG AddrAUS.img_lo (addr! (AddrAUS.img_hi - AddrAUS.img_lo)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG (bv_unsigned sp - AM_STK) AM_STK ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG src (Z.of_nat n) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng RNG dst (Z.of_nat n) ->
    (0 < Z.of_nat n -> win_shad_rng RNG src (Z.of_nat n) /\ win_shad_rng RNG dst (Z.of_nat n)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs RNG
      (asan_memcpyF_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc mem dst bs)
      (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.MS
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
            s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         FR (Z_to_bv 64 A6A_ASAN_MEMCPY) fc None mem
         (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs)).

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
  assert (destination : exists junk, Step.rw_cells AI.asegs mem dst [CB (Z.to_nat (Z.of_nat n)) junk]).
  { destruct MAPD as [mapped|fixed].
    - exact (MS6.am_rwc_of_mapped mem dst (Z.of_nat n) mapped H0 ltac:(lia) ltac:(lia)).
    - rewrite Nat2Z.id; exact (GzipDecompStaticOutputAU.bytes mem dst n fixed). }
  destruct destination as (junk & DST).
  assert (SRC : Mem.bytes_at AI.asegs mem src bs).
  { apply CBr.ov_bytes_at; [lia | rewrite Hlen; lia |].
    rewrite Hlen, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.ov_rdn. exact Hrd. }
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM1 ltac:(lia) ltac:(lia)) as FG1.
  pose proof (MS6.am_cell_ro_C1 mem _ _ RM2 ltac:(lia) ltac:(lia) ltac:(lia)) as FG2.
  pose proof (CBr.cell_ro_cells_C8 AI.asegs mem _ _ RM3 ltac:(lia) ltac:(lia)) as REAL.
  change s6a_segs with AI.asegs in *.
  replace (Z_to_bv 64 A6A_ASAN_MEMCPY) with (Z_to_bv 64 AddrAUS.f___asan_memcpy) by (apply bv_eq; reflexivity).

  assert (K : XF.evtF AI.asegs RNG
      (CW.amemcpy_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc a0 a1 a2 bs (bv_unsigned sp - 4096) mem)
      (MState.MS (Frame.mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAUS.f___asan_memcpy) fc None mem (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.PropExec.seg_rom AI.asegs))).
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
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW' & _ & stores).
  cbn [ms_mem MState.MS] in GROW.
  unfold asan_memcpyF_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [subst a0; reflexivity|].
  rewrite BD, BN in *.
  split.
  {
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
      assert (Hm : m' (zw (dst + Z.of_nat i)) <> None) by (apply stores; rewrite u_zw_small by lia; lia).
      unfold Mem.mrd in BA. change (Mem.wa (dst + Z.of_nat i)) with (zw (dst + Z.of_nat i)) in BA.
      destruct (m' (zw (dst + Z.of_nat i))); [exact BA | contradiction].
    - rewrite wbytes_inside by lia. apply MUB. cbn [Frame.outside]. repeat split; try exact I; intro; apply Hx; lia.
    - rewrite wbytes_inside by lia. apply MUB. cbn [Frame.outside]. repeat split; try exact I; intro; apply Hx; lia. }
  split.
  {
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

End FXG.
