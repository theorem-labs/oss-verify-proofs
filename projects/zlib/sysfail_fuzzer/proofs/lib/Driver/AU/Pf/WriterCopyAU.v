(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ShadowWrA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Segs6a RtCellsA Callee6a CalleeF6a CalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel MemFill.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation AM_STK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.AM_STK.
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.
#[local] Abbreviation asan_win := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win.
#[local] Abbreviation win_shad_rng := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeF6a.win_shad_rng.

Lemma mcpA_drop_shadow : forall (a1 b1 a2 b2 P len : Z) (m m' : mem),
  shz0 psegsAUS m P len -> shz0 psegsAUS m' P len -> AddrAUS.img_hi <= shadow_of P ->
  munch [(a1, b1); (a2, b2); (shadow_of P, shadow_of P + Z.of_nat (nshz P len))] m m' ->
  munch [(a1, b1); (a2, b2)] m m'.
Proof.
  intros a1 b1 a2 b2 P len m m' Z0 Z1 HI MU x Hx.
  cbn [outside] in Hx. destruct Hx as (O1 & O2 & _).
  destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of P)) as [L | L].
  { apply MU. cbn [outside]. split; [exact O1 |]. split; [exact O2 |]. split; [lia | exact I]. }
  destruct (Z_lt_le_dec (bv_unsigned x) (shadow_of P + Z.of_nat (nshz P len))) as [L2 | L2].
  2: { apply MU. cbn [outside]. split; [exact O1 |]. split; [exact O2 |]. split; [lia | exact I]. }

  unfold shz0, u8ro in Z0, Z1.
  destruct Z0 as (_ & _ & R0). destruct Z1 as (_ & _ & R1).
  pose proof (bv_unsigned_in_range _ x) as XR. unfold bv_modulus in XR.
  set (i := Z.to_nat (bv_unsigned x - shadow_of P)).
  assert (IE : Z.of_nat i = bv_unsigned x - shadow_of P) by (unfold i; rewrite Z2Nat.id; lia).
  assert (HL : (i < nshz P len)%nat) by lia.
  assert (Hi : (i < length (repeat (Z_to_bv 8 0) (nshz P len)))%nat) by (rewrite repeat_length; exact HL).
  assert (EX : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa (shadow_of P + Z.of_nat i) = x).
  { apply bv_eq. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa_unsigned by lia. lia. }
  pose proof (R0 i Hi) as E0. pose proof (R1 i Hi) as E1.
  rewrite EX in E0, E1.
  rewrite (nth_error_repeat (Z_to_bv 8 0) HL) in E0, E1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.ref_mrd_overlay m x ltac:(lia)) as OV0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.ref_mrd_overlay m' x ltac:(lia)) as OV1.
  change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs in E0, E1.
  rewrite OV0 in E0. rewrite OV1 in E1.
  rewrite E0, E1. reflexivity.
Qed.

Section Calls.
Context {rc : runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.CalleeR6a.asan_memcpy_run6aR.

Lemma amcA : forall RNG (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra spw gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (spc dst src : Z) (n : nat) (bs junk : list byte),
  spw = Z_to_bv 64 spc -> 0 <= spc < 2 ^ 64 ->
  rdn psegsAUS m (Z_to_bv 64 src) n = Some bs ->
  0 <= dst -> dst + Z.of_nat n < 2 ^ 64 -> 0 <= src -> src + Z.of_nat n < 2 ^ 64 ->
  (dst + Z.of_nat n <= src \/ src + Z.of_nat n <= dst) ->
  rw_cells psegsAUS m dst [CB n junk] ->
  (0 < Z.of_nat n -> shz psegsAUS m src (Z.of_nat n) /\ shz psegsAUS m dst (Z.of_nat n)
                     /\ asan_win m src (Z.of_nat n) /\ asan_win m dst (Z.of_nat n)) ->
  rt_cellsA m -> mem_inv psegsAUS m ->
  HIGHMEM_LO <= spc - AM_STK -> spc <= 2 ^ 47 -> stk_shz0 psegsAUS m spc AM_STK ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1.MemRel.mapped m (spc - AM_STK) AM_STK ->
  (dst + Z.of_nat n <= spc - AM_STK \/ spc <= dst) ->
  (src + Z.of_nat n <= spc - AM_STK \/ spc <= src) ->
  rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (spc - AM_STK) AM_STK ->
  rng RNG src (Z.of_nat n) -> rng RNG dst (Z.of_nat n) ->
  (0 < Z.of_nat n -> win_shad_rng RNG src (Z.of_nat n) /\ win_shad_rng RNG dst (Z.of_nat n)) ->
  (forall (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
     rw_cells psegsAUS m' dst [CB (length bs) bs] ->
     munch [(dst, dst + Z.of_nat (length bs)); (spc - AM_STK, spc);
            (shadow_of (spc - AM_STK), shadow_of (spc - AM_STK) + Z.of_nat (nshz (spc - AM_STK) AM_STK))] m m' ->
     wmono psegsAUS m m' -> stk_shz0 psegsAUS m' spc AM_STK -> mem_inv psegsAUS m' ->
     evtF psegsAUS RNG Q (MS (mkR ra spw gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 dst) a1' a2' a3' a4' a5' a6' a7'
                               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                           F (ret_pc ra) fc None m' (seg_rom psegsAUS))) ->
  evtF psegsAUS RNG Q
    (MS (mkR ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 (Z.of_nat n)) a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.A6A_ASAN_MEMCPY) fc None m
        (seg_rom psegsAUS)).
Proof.
  intros until junk.
  intros ESP SPR RD D0 DH S0 SH SEP DST SHZ RT MI SPL SPH SZ0 MAP SEPD SEPS RIMG RSTK RS RDD RWIN K.
  assert (BSP : bv_unsigned spw = spc) by (subst spw; apply unsigned_lit; lia).
  eapply evtF_cut.
  { change (seg_rom psegsAUS) with (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs).
    change psegsAUS with OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs at 1.
    eapply (MCR RNG ra spw gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 dst) (Z_to_bv 64 src) (Z_to_bv 64 (Z.of_nat n))
              a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m dst src n bs junk);
      rewrite ?BSP;
      change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *;
      first [ exact RD | exact DST | exact RT | exact MI | exact SZ0 | exact MAP | exact RIMG | exact RSTK
            | exact RS | exact RDD | exact RWIN | exact SHZ | exact SEP | exact SEPD | exact SEPS | exact SPL
            | exact SPH | reflexivity | lia ]. }
  intros ms' (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & E & DC & AG
              & SZ & GR & MI').
  subst ms'. rewrite BSP in AG, SZ.
  change OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs with psegsAUS in *.
  change (seg_rom OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AImg.asegs) with (seg_rom psegsAUS).
  eapply K; [exact DC | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.agree_munch3 _ _ _ _ _ _ AG)
            | exact (wmono_grow psegsAUS m m' GR) | exact SZ | exact MI'].
Qed.

End Calls.
