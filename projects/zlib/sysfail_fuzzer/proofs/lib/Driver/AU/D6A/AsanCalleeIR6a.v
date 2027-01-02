(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import RtCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require I_memcpy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem Cells Step Frame Arr MState CellBridge PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require MstepsGrows.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21 Require RegsEqv0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA LayoutA ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import Segs6a RtCellsA Callee6a CalleeF6a CalleeIF6a CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require AsanMemset6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Module CBr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.CellBridge.
Module MG := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK.MstepsGrows.
Module RE := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AUB21.RegsEqv0.
Module MS6 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.AsanMemset6a.
Module IM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.I_memcpy.

Lemma imr_eqv0_self : forall ms, RE.ms_eqv0 ms ms.
Proof. intros ms. split; [apply RE.regs_eqv0_refl|]. repeat split. Qed.

Section CANSEC1. Context {rc : runConstT}.

Theorem imemcpy_run6aR_ok : imemcpy_run6aR.
Proof.
  intros RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc mem
    dst src n bs junk Hrd H0 Hdn Hs0 Hsn NPOS Hdisj DST0 SHZW RTC SLOTS MI SPLO SPHI SZ0 MAPS SEPD SEPS A0 A1 A2 RIMG RSTK RS RD RWIN.
  destruct RTC as ((_ & SB2) & _ & _ & _ & (LG1 & LG2)).
  destruct SLOTS as (RIC & INI & REALM).
  unfold AM_STK in *. unfold HIGHMEM_LO in SPLO.
  pose proof (rdn_length _ _ _ _ _ Hrd) as Hlen.
  pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in SPR.
  assert (BD : bv_unsigned a0 = dst) by (subst a0; apply MState.unsigned_lit; lia).
  assert (BS : bv_unsigned a1 = src) by (subst a1; apply MState.unsigned_lit; lia).
  assert (BN : bv_unsigned a2 = Z.of_nat n) by (subst a2; apply MState.unsigned_lit; lia).
  assert (STK : Frame.stk asegs mem (bv_unsigned sp - 4096) (bv_unsigned sp)).
  { replace (bv_unsigned sp) with (bv_unsigned sp - 4096 + 4096) at 2 by lia. apply MS6.am_mapped_stk; [exact MAPS | lia | lia]. }
  assert (DST : Step.rw_cells asegs mem dst [CB (Z.to_nat (Z.of_nat n)) junk]) by (rewrite Nat2Z.id; exact DST0).
  assert (SRC : Mem.bytes_at asegs mem src bs).
  { apply CBr.ov_bytes_at; [lia | rewrite Hlen; lia |].
    rewrite Hlen, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.ov_rdn. exact Hrd. }
  change s6a_segs with asegs in *.

  eapply evtF_cut with
    (P := fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                             FR (Z_to_bv 64 AddrAUS.f____interceptor_memcpy) fc None mem (seg_rom asegs)).
  { zstep. apply evtF_done. reflexivity. }
  intros ms' ->.

  assert (K : evtF asegs RNG
      (IM.memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc a0 a1 a2 bs (bv_unsigned sp - 4096) mem)
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          FR (Z_to_bv 64 AddrAUS.f____interceptor_memcpy) fc None mem (seg_rom asegs))).
  { destruct (Nat.eq_dec n 0) as [N0 | NP].
    - exfalso. subst n. cbn in NPOS. lia.
    - destruct (SHZW ltac:(lia)) as (SHZS & SHZD & (AMS & NSZ & WINS) & (AMD & _ & WIND)).
      destruct (MS6.am_win mem src (Z.of_nat n) Hs0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia) WINS)
        as (R1W & WR1).
      destruct (MS6.am_win mem dst (Z.of_nat n) H0 ltac:(lia) ltac:(unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia) WIND)
        as (R2W & WR2).
      destruct (RWIN ltac:(lia)) as (RW1 & RW2). unfold win_shad_rng in RW1, RW2.
      eapply (IM.memcpy_i_spec RNG _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ bs junk
                (64 * (src / 64)) (64 * ((src + Z.of_nat n + 63) / 64))
                (64 * (dst / 64)) (64 * ((dst + Z.of_nat n + 63) / 64)));
        rewrite ?BD, ?BS, ?BN.

      28-31: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      24-27: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      23: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      22: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      21: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].

      20: first [ (apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD])
              | exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      16-19: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      12-15: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      8-11: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      4-7: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ].
      1-3: first [ exact MI | exact STK | exact LG1 | exact SB2 | exact LG2 | exact RIC | exact INI | exact REALM
              | exact SRC | exact DST | rewrite Nat2Z.id; exact Hlen | exact R1W | exact R2W | exact WR1 | exact WR2
              | exact RIMG | exact RS | exact RD | exact RW1 | exact RW2
              | (replace (bv_unsigned sp - (bv_unsigned sp - 4096)) with 4096 by lia; exact RSTK)
              | apply MS6.am_app_blk; [lia | exact AMS] | apply MS6.am_app_blk; [lia | exact AMD]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMS; lia | exact SHZS]
              | apply MS6.am_unpoisoned_of_shz; [lia | lia | unfold amem_rng, SHB, HIGHMEM_LO in AMD; lia | exact SHZD]
              | unfold KHIGH; lia | lia ]. }
  destruct K as (ms2 & RUN & Q).

  destruct (RE.mstepsF_eqv0 asegs RNG _ _ RUN _ (imr_eqv0_self _)) as (ms2' & R2 & E2).
  pose proof (MG.msteps_mem_grows _ _ _ R2) as GROW.
  destruct E2 as (_ & _ & _ & _ & _ & _ & EM & _). rewrite <- EM in GROW.
  exists ms2. split; [exact RUN|].
  unfold IM.memcpy_i_post in Q.
  destruct Q as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MUB & WM & MI' & ST' & RW' & _).
  cbn [ms_mem MS] in GROW.
  unfold asan_memcpyR_post. exists t0', t1', t2', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
  split; [subst a0; reflexivity|].
  rewrite BD, BN in *. rewrite Hlen.
  split; [rewrite Nat2Z.id in RW'; exact RW'|].
  split.
  {
    intros x Hx. apply MUB. cbn [Frame.outside]. unfold stk_out, AM_STK in Hx. cbn [MemRel.in_franges] in Hx.
    repeat split; try exact I; intro; apply Hx; lia. }
  split.
  {
    unfold stk_shz0, shz0 in SZ0 |- *. unfold AM_STK.
    apply (Frame.munch_weaken _ [(bv_unsigned sp - 2240, bv_unsigned sp); (dst, dst + Z.of_nat n)]) in MUB.
    2:{ unfold Frame.sub_fp. intros y Hy. cbn [Frame.outside] in Hy |- *. intuition lia. }
    eapply Arr.u8ro_transport; [exact SZ0 | exact MUB |].
    rewrite repeat_length. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
    rewrite Z2Nat.id by (Z.div_mod_to_equations; lia).
    cbn [Frame.disjoint_from].
    destruct (SHZW ltac:(lia)) as (_ & _ & _ & (AMD & _)). unfold amem_rng, SHB, HIGHMEM_LO in AMD.
    split; [Z.div_mod_to_equations; lia|]. split; [|exact I]. Z.div_mod_to_equations; lia. }
  split; [exact GROW|].
  exact MI'.
Qed.

End CANSEC1.
