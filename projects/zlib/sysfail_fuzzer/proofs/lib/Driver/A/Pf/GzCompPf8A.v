(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A GzCompPf3A GzCompPf6A GzCompPf7A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_364 : Z := (addr! (AddrAS.f_gz_comp + 364)).     
Definition GZC_1080 : Z := (addr! (AddrAS.f_gz_comp + 1080)).   
Definition GZC_1396 : Z := (addr! (AddrAS.f_gz_comp + 1396)).   
Definition GZC_1472 : Z := (addr! (AddrAS.f_gz_comp + 1472)).   

 
#[local] Abbreviation P31 := (ltac:(let v := eval vm_compute in (2 ^ 31) in exact v)) (only parsing).
#[local] Abbreviation M31 := (ltac:(let v := eval vm_compute in (2 ^ 31 - 1) in exact v)) (only parsing).
Lemma land_bit31 : forall w, 0 <= w < 2 ^ 31 -> Z.land w P31 = 0.
Proof.
  intros w H. let v := eval vm_compute in (2 ^ 31) in change v with (2 ^ 31).
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0, Z.pow2_bits_eqb by lia.
  destruct (Z.eqb_spec 31 k) as [<- | NE]; [| apply andb_false_r].
  rewrite andb_true_r. destruct (Z.eq_dec w 0) as [-> | W0]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply Z.log2_lt_pow2; lia.
Qed.
Lemma land_mask31 : forall w, 0 <= w < 2 ^ 31 -> Z.land w M31 = w.
Proof.
  intros w H. let v := eval vm_compute in (2 ^ 31 - 1) in change v with (Z.ones 31).
  rewrite Z.land_ones by lia. apply Z.mod_small. lia.
Qed.

Section GzCompPf8A.
  Context {rc : runConstT}.

  

  Lemma gzc_p364A : forall (RNG : footprint) (Q : machine_state -> Prop) (p wr avail nin sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 < avail < 2 ^ 31 ->
    rw_cells psegsAS m (p + 136) [C8 (wz nin)] ->
    (wr = -1 \/ 0 <= wr <= avail) ->
    (wr = -1 -> forall y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz wr) y11 a2 a3 a4 a5 a6 a7 s2
          (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_1396 fc m)) ->
    (0 <= wr <= avail -> forall m' : mem,
       munch [(p + 136, p + 144); (p + 144, p + 148)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 144) [C4 (wz (avail - wr))] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz (nin + wr))] ->
       (wr = avail -> evtF psegsAS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (nin + wr)) (wz wr) (wz avail)
             (wz nin) a4 a5 a6 a7 s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17))
             t3 t4 t5 t6 F GZC_1708 fc m')) /\
       (wr <> avail -> evtF psegsAS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (nin + wr)) (wz wr) (wz avail)
             (wz nin) a4 a5 a6 a7 s2 (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17))
             t3 t4 t5 t6 F GZC_288 fc m'))) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz wr) a1 a2 a3 a4 a5 a6 a7 s2
         (wz (p + 144)) s4 s5 s6 s7 (wz (2 ^ 31 - 1)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_364 fc m).
  Proof.
    intros RNG Q p wr avail nin sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s4 s5 s6 s7 s9 s10 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AVR CNI WRR KE K.
    unfold gzc_any, GZC_364, GZC_288, GZC_1396, GZC_1708 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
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
       
      shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep. rewrite ?(land_mask31 wr) by lia. zstep. zstep. zstep.
      lazymatch type of MU with munch _ _ ?m' =>
        destruct (K WP m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CNI) as (KD & KL)
      end.
      destruct (Z.eq_dec wr avail) as [E | NE].
      +  
        brF_f B0. clear B0. zstep. exact (KD E).
      + brF_t B0. clear B0. exact (KL NE).
  Qed.

  

  Lemma gzc_p1080A : forall (RNG : footprint) (Q : machine_state -> Prop) (p wr xn nout sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 8) [C8 (wz xn)] -> 0 <= xn -> xn + 2 ^ 31 < 2 ^ 64 ->
    rw_cells psegsAS m (p + 160) [C8 (wz nout)] -> 0 <= nout < 2 ^ 64 ->
    (wr = -1 \/ 0 <= wr < 2 ^ 31) ->
    (wr = -1 -> forall y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 (wz wr) y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3
          (wz (2 ^ 31)) s5 s6 (wz (p + 160)) (wz (2 ^ 31 - 1)) (wz (p + 8)) s10 s11 t3 t4 t5 t6 F GZC_1472 fc m)) ->
    (0 <= wr < 2 ^ 31 -> forall m' : mem,
       munch [(p + 8, p + 16)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 8) [C8 (wz (xn + wr))] ->
       rw_cells psegsAS m' (p + 160) [C8 (wz nout)] ->
       (xn + wr < nout -> forall y10 y11 : word, evtF psegsAS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3
             (wz (2 ^ 31)) (wz (xn + wr)) (wz nout) (wz (p + 160)) (wz (2 ^ 31 - 1)) (wz (p + 8)) s10 s11 t3 t4 t5 t6
             F GZC_1000 fc m')) /\
       (nout <= xn + wr -> forall y10 y11 : word, evtF psegsAS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3
             (wz (2 ^ 31)) (wz (xn + wr)) (wz nout) (wz (p + 160)) (wz (2 ^ 31 - 1)) (wz (p + 8)) s10 s11 t3 t4 t5 t6
             F GZC_1168 fc m'))) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 (wz wr) a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3
         (wz (2 ^ 31)) s5 s6 (wz (p + 160)) (wz (2 ^ 31 - 1)) (wz (p + 8)) s10 s11 t3 t4 t5 t6 F GZC_1080 fc m).
  Proof.
    intros RNG Q p wr xn nout sp m F fc ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CXN XN0 XNH CNO NOR WRR KE K.
    unfold gzc_any, GZC_1080, GZC_1000, GZC_1168, GZC_1472 in *.
    pose proof (munch_refl [(p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in KE, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    destruct WRR as [WN | WP].
    -  
      subst wr. zstep. zstep. if_true. exact (KE eq_refl _).
    -  
      zstep. rewrite ?(land_bit31 wr) by lia. zstep. if_false.
       
      shz_rd SZ 1. zstep. zstep. if_false. zstep. zstep. rewrite ?(land_mask31 wr) by lia. zstep. zstep.
       
      shz_rd SZ 20. zstep. zstep. if_false. zstep. zstep.
      lazymatch type of MU with munch _ _ ?m' =>
        destruct (K WP m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CXN CNO) as (KL & KD)
      end.
      destruct (Z_lt_dec (xn + wr) nout) as [LT | GE].
      + brF_t B0. clear B0. exact (KL LT _ _).
      +  
        brF_f B0. clear B0. zstep. exact (KD ltac:(lia) _ _).
  Qed.

End GzCompPf8A.
