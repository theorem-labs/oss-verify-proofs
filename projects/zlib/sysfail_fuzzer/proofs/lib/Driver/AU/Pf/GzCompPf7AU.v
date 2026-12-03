(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate GzCompPf7AU to the zlib scripted driver library from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/U/Z_ukit.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompErrAU GzCompPf4AU GzCompPf5AU
  GzCompPf6AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_1496 : Z := (addr! (AddrAUS.f_gz_comp + 1496)).   
Definition GZC_1572 : Z := (addr! (AddrAUS.f_gz_comp + 1572)).   

 
Lemma ovf_xor : forall a b, 0 < a -> 0 < b -> Z.lxor (Z.b2z (0 <? a)) (Z.b2z (b <? 1)) = 1.
Proof.
  intros a b Ha Hb. destruct (Z.ltb_spec 0 a) as [_ | H]; [| lia]. destruct (Z.ltb_spec b 1) as [H | _]; [lia |].
  reflexivity.
Qed.

Section GzCompPf7AU.
  Context {rc : runConstT}.

  

  Lemma gzc_p388AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p wr avail nin sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 < avail < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 136) [C8 (wz nin)] -> 0 < nin -> nin + 2 ^ 31 < 2 ^ 64 ->
    (wr = -1 \/ 0 <= wr <= avail) ->
    (wr = -1 -> forall y11 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz wr) y11 a2 a3 a4 a5 a6 a7 s2
          (wz (p + 144)) s4 s5 s6 s7 s8 s9 (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6 F GZC_1496 fc m)) ->
    (0 <= wr <= avail -> forall m' : mem,
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz (avail - wr))] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz (nin + wr))] ->
       (wr = avail -> forall y10 y11 y12 : word, evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) y10 y11 y12 a3 a4 a5 a6 a7 s2
             (wz (p + 144)) s4 s5 s6 s7 s8 s9 (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6
             F GZC_1804 fc m')) /\
       (wr <> avail -> forall y10 y11 y12 : word, evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) y10 y11 y12 a3 a4 a5 a6 a7 s2
             (wz (p + 144)) s4 s5 s6 s7 s8 s9 (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6
             F GZC_312 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz wr) a1 a2 a3 a4 a5 a6 a7 s2
         (wz (p + 144)) s4 s5 s6 s7 s8 s9 (wz (shadow_of p + 17)) (wz (2 ^ 31 - 1)) t3 t4 t5 t6 F GZC_388 fc m).
  Proof.
    intros RNG Q p wr avail nin sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AVR CNI NI0 NIH WRR KE K.
    unfold gzc_any, GZC_388, GZC_312, GZC_1496, GZC_1804 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in KE, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    destruct WRR as [WN | WP].
    -  
      subst wr. zstep. zstep. if_true. exact (KE eq_refl _).
    -  
      zstep. replace (wr + 0) with wr by lia. rewrite (SysStep.swrap32_small wr) by lia. zstep.
      brF_f B0. clear B0.
       
      shz_rd SZ 18. zstep. zstep. if_false. zstep. rewrite (sx32_small avail) by lia. zstep.
      rewrite (SysStep.swrap32_small (avail - wr)) by lia. zstep.
       
      shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep. rewrite ?(land_mask31 wr) by lia. zstep. zstep.
      brF_f B0. clear B0.
       
      zstep. zstep. zstep. zstep. rewrite (ovf_xor nin (wr + nin)) by lia. if_false.
       
      shz_rd SZ 17. zstep. zstep. if_false. zstep.
       
      shz_rd SZ 18. zstep. zstep. if_false. zstep. rewrite (sx32_small (avail - wr)) by lia. zstep.
      replace (wr + nin) with (nin + wr) in * by lia.
      lazymatch type of MU with munch _ _ ?m' =>
        destruct (K WP m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CNI) as (KD & KL)
      end.
      destruct (Z.eq_dec wr avail) as [E | NE].
      +  
        brF_f B0. clear B0. zstep. exact (KD E _ _ _).
      + brF_t B0. clear B0. exact (KL NE _ _ _).
  Qed.

  

  Lemma gzc_p1148AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p wr xn nout sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 136) 8 ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (sp - 136) [C8 (wz (2 ^ 31 - 1))] ->
    rw_cells psegsAUS m (p + 8) [C8 (wz xn)] -> 0 < xn -> xn + 2 ^ 31 < 2 ^ 64 ->
    rw_cells psegsAUS m (p + 160) [C8 (wz nout)] -> 0 <= nout < 2 ^ 64 ->
    (wr = -1 \/ 0 <= wr < 2 ^ 31) ->
    (wr = -1 -> forall y11 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 (wz wr) y11 a2 a3 a4 a5 a6 a7 (wz (2 ^ 31)) s3 s4 s5 s6
          (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6 F GZC_1572 fc m)) ->
    (0 <= wr < 2 ^ 31 -> forall m' : mem,
       munch [(p + 8, p + 16)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 8) [C8 (wz (xn + wr))] ->
       rw_cells psegsAUS m' (p + 160) [C8 (wz nout)] ->
       (xn + wr < nout -> forall y10 y11 y12 : word, evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 y10 y11 y12 a3 a4 a5 a6 a7 (wz (2 ^ 31)) s3 (wz nout)
             (wz (xn + wr)) s6 (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6
             F GZC_1060 fc m')) /\
       (nout <= xn + wr -> forall y10 y11 y12 : word, evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 y10 y11 y12 a3 a4 a5 a6 a7 (wz (2 ^ 31)) s3 (wz nout)
             (wz (xn + wr)) s6 (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6
             F GZC_1272 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 (wz wr) a1 a2 a3 a4 a5 a6 a7 (wz (2 ^ 31)) s3 s4 s5 s6
         (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6 F GZC_1148 fc m).
  Proof.
    intros RNG Q p wr xn nout sp m F fc ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6
      RIMG RSL MI P0 (AL & SZ & RV) (FP & FPS) C136 CXN XN0 XNH CNO NOR WRR KE K.
    unfold gzc_any, GZC_1148, GZC_1060, GZC_1272, GZC_1572 in *.
    pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in KE, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 136) with (sp + -136) in * by lia.
    destruct WRR as [WN | WP].
    -  
      subst wr. zstep. zstep. if_true. exact (KE eq_refl _).
    -  
      zstep. rewrite ?(land_bit31 wr) by lia. zstep. if_false.
       
      shz_rd SZ 1. zstep. zstep. if_false. zstep. zstep. zstep. rewrite ?(land_mask31 wr) by lia. zstep. zstep.
      brF_f B0. clear B0.
       
      zstep. zstep. zstep. zstep. rewrite (ovf_xor xn (wr + xn)) by lia. if_false.
       
      shz_rd SZ 1. zstep. zstep. if_false. zstep.
       
      shz_rd SZ 20. zstep. zstep. if_false. zstep. zstep.
      replace (wr + xn) with (xn + wr) in * by lia.
      lazymatch type of MU with munch _ _ ?m' =>
        destruct (K WP m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CXN CNO) as (KL & KD)
      end.
      destruct (Z_lt_dec (xn + wr) nout) as [LT | GE].
      + brF_t B0. clear B0. exact (KL LT _ _ _).
      +  
        brF_f B0. clear B0. zstep. exact (KD ltac:(lia) _ _ _).
  Qed.

End GzCompPf7AU.
