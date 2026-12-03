(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_912 : Z := (addr! (AddrAS.f_gz_comp + 912)).     
Definition GZC_1272 : Z := (addr! (AddrAS.f_gz_comp + 1272)).   
Definition GZC_1296 : Z := (addr! (AddrAS.f_gz_comp + 1296)).   
Definition GZC_1668 : Z := (addr! (AddrAS.f_gz_comp + 1668)).   

Section GzCompPf3A.
  Context {rc : runConstT}.

  

  Lemma gzc_p1272A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    evtF psegsAS RNG Q
      (gzc_any (wz GZC_1296) sp gp tp t0 t1 t2 s0 s1 s1 s10 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz ao)
         (wz (shadow_of p + 21)) s7 s8 s9 s10 (wz (p + 168)) t3 t4 t5 t6 F AddrAS.f_deflate fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz (shadow_of p + 21)) s7 s8 s9 s10
         (wz (p + 168)) t3 t4 t5 t6 F GZC_1272 fc m).
  Proof.
    intros RNG Q p ao sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s7 s8 s9 s10 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CAO AOR K.
    unfold gzc_any, GZC_1272, GZC_1296 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 21. zstep. zstep. if_false. zstep. rewrite (sx32_small ao) by lia. zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzc_p1296A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ret have ao sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (w152 : word)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 136) 8 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 136) [C8 w152] ->
    rw_cells psegsAS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    - 2 ^ 31 <= ret < 2 ^ 31 -> 0 <= have < 2 ^ 31 ->
    (forall m' : mem,
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 136) [C8 (wz ret)] ->
       rw_cells psegsAS m' (p + 168) [C4 (wz ao)] ->
       (ret = -2 -> evtF psegsAS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz (-2)) (wz ret) a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz have)
             (wz (shadow_of p + 21)) s7 s8 s9 s10 (wz (p + 168)) t3 t4 t5 t6 F GZC_1640 fc m')) /\
       (ret <> -2 -> have <> ao -> evtF psegsAS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ao) (wz ret) a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz have)
             (wz (shadow_of p + 21)) s7 s8 s9 s10 (wz (p + 168)) t3 t4 t5 t6 F GZC_912 fc m')) /\
       (ret <> -2 -> have = ao -> evtF psegsAS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ao) (wz ret) a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz have)
             (wz (shadow_of p + 21)) s7 s8 s9 s10 (wz (p + 168)) t3 t4 t5 t6 F GZC_1668 fc m'))) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ret) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz have) (wz (shadow_of p + 21)) s7
         s8 s9 s10 (wz (p + 168)) t3 t4 t5 t6 F GZC_1296 fc m).
  Proof.
    intros RNG Q p ret have ao sp m F fc w152 ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s7 s8 s9 s10
      t3 t4 t5 t6 RIMG RSL MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP C152 CAO AOR RTR HVR K.
    unfold gzc_any, GZC_1296, GZC_912, GZC_1640, GZC_1668 in *.
    pose proof (munch_refl [(sp - 288, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 136) with (sp + -136) in * by lia.
     
    zstep. zstep. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) C152 CAO) as (KE & KL & KD)
    end.
    destruct (Z.eq_dec ret (-2)) as [E | NE].
    - brF_t B0. clear B0. subst ret. exact (KE eq_refl).
    -  
      brF_f B0. clear B0. shz_rd SZ 21. zstep. zstep. if_false. zstep. rewrite (sx32_small ao) by lia. zstep.
      destruct (Z.eq_dec have ao) as [EH | NH].
      +  
        brF_f B0. clear B0. zstep. exact (KD NE EH).
      + brF_t B0. clear B0. exact (KL NE NH).
  Qed.

  

  Lemma gzc_p1668A : forall (RNG : footprint) (Q : machine_state -> Prop) (p flush sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (r0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 248) 8 -> rng RNG (sp - 216) 8 ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 248) [C8 (wz (p + 104))] ->
    rw_cells psegsAS m (sp - 216) [C8 (wz (shadow_of p + 13))] ->
    rw_cells psegsAS m (p + 104) [C4 r0] ->
    0 <= flush <= 5 ->
    (flush <> 4 -> forall y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz (p + 104)) y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz flush) s11
          t3 t4 t5 t6 F GZC_1708 fc m)) ->
    (flush = 4 -> forall (m' : mem) (y12 : word),
       munch [(p + 104, p + 108)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 104) [C4 (wz 1)] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz (p + 104)) (wz 1) y12 a3 a4 a5 a6 a7 s2 s3 s4 (wz 0) s6 s7 s8 s9
            (wz flush) s11 t3 t4 t5 t6 F GZC_1712 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz flush) s11
         t3 t4 t5 t6 F GZC_1668 fc m).
  Proof.
    intros RNG Q p flush sp m F fc r0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11
      t3 t4 t5 t6 RIMG RS40 RS72 MI P0 (AL & SZ & RV) (FP & FPS) SEP C40 C72 CR FLR K0 K1.
    unfold gzc_any, GZC_1668, GZC_1708, GZC_1712 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in C72, K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 248) with (sp + -248) in * by lia.
    replace (sp - 216) with (sp + -216) in * by lia.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec flush 4) as [F4 | F4].
    -  
      brF_f B0. clear B0. zstep. shz_rd SZ 13. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
      eapply (K1 F4); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR].
    - brF_t B0. clear B0. exact (K0 F4 _).
  Qed.

End GzCompPf3A.
