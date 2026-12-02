(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_984 : Z := (addr! (AddrAUS.f_gz_comp + 984)).     
Definition GZC_1376 : Z := (addr! (AddrAUS.f_gz_comp + 1376)).   
Definition GZC_1400 : Z := (addr! (AddrAUS.f_gz_comp + 1400)).   
Definition GZC_1548 : Z := (addr! (AddrAUS.f_gz_comp + 1548)).   
Definition GZC_1568 : Z := (addr! (AddrAUS.f_gz_comp + 1568)).   
Definition GZC_1712 : Z := (addr! (AddrAUS.f_gz_comp + 1712)).   
Definition GZC_1732 : Z := (addr! (AddrAUS.f_gz_comp + 1732)).   
Definition GZC_1736 : Z := (addr! (AddrAUS.f_gz_comp + 1736)).   
Definition GZC_1756 : Z := (addr! (AddrAUS.f_gz_comp + 1756)).   
Definition GZC_1764 : Z := (addr! (AddrAUS.f_gz_comp + 1764)).   

Section GzCompPf3AU.
  Context {rc : runConstT}.

  

  Lemma gzc_p1376AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    evtF psegsAUS RNG Q
      (gzc_any (wz GZC_1400) sp gp tp t0 t1 t2 s0 s1 s1 s5 a2 a3 a4 a5 a6 a7 s2 s3 (wz ao) s5 s6 s7 s8 s9
         (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F AddrAUS.f_deflate fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz (p + 168))
         (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_1376 fc m).
  Proof.
    intros RNG Q p ao sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CAO AOR K.
    unfold gzc_any, GZC_1376, GZC_1400 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 21. zstep. zstep. if_false. zstep. rewrite (sx32_small ao) by lia. zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzc_p1400AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ret have ao sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (w112 : word)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 160) 8 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 160) [C8 w112] ->
    rw_cells psegsAUS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    - 2 ^ 31 <= ret < 2 ^ 31 -> 0 <= have < 2 ^ 31 ->
    (forall m' : mem,
       munch [(sp - 272, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 160) [C8 (wz ret)] ->
       rw_cells psegsAUS m' (p + 168) [C4 (wz ao)] ->
       (ret = -2 -> evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ret) (wz (-2)) a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9
             (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_1736 fc m')) /\
       (ret <> -2 -> have <> ao -> evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ao) (wz (-2)) a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9
             (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_984 fc m')) /\
       (ret <> -2 -> have = ao -> evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ao) (wz (-2)) a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9
             (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_1764 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ret) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9 (wz (p + 168))
         (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_1400 fc m).
  Proof.
    intros RNG Q p ret have ao sp m F fc w112 ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9
      t3 t4 t5 t6 RIMG RSL MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP C112 CAO AOR RTR HVR K.
    unfold gzc_any, GZC_1400, GZC_984, GZC_1736, GZC_1764 in *.
    pose proof (munch_refl [(sp - 272, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 160) with (sp + -160) in * by lia.
     
    zstep. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) C112 CAO) as (KE & KL & KD)
    end.
    destruct (Z.eq_dec ret (-2)) as [E | NE].
    - brF_t B0. clear B0. exact (KE E).
    -  
      brF_f B0. clear B0. shz_rd SZ 21. zstep. zstep. if_false. zstep. rewrite (sx32_small ao) by lia. zstep.
      destruct (Z.eq_dec have ao) as [EH | NH].
      +  
        brF_f B0. clear B0. zstep. exact (KD NE EH).
      + brF_t B0. clear B0. exact (KL NE NH).
  Qed.

  

  Lemma gzc_p1764AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p flush sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (r0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 240) 8 -> rng RNG (sp - 216) 8 ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 240) [C8 (wz (p + 104))] ->
    rw_cells psegsAUS m (sp - 216) [C8 (wz (shadow_of p + 13))] ->
    rw_cells psegsAUS m (p + 104) [C4 r0] ->
    0 <= flush <= 5 ->
    (flush <> 4 -> forall y11 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz (p + 104)) y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz flush) s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZC_1804 fc m)) ->
    (flush = 4 -> forall (m' : mem) (y12 : word),
       munch [(p + 104, p + 108)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 104) [C4 (wz 1)] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz (p + 104)) (wz 1) y12 a3 a4 a5 a6 a7 s2 s3 s4 (wz 0) s6 s7 s8 s9
            s10 s11 t3 t4 t5 t6 F GZC_1808 fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz flush) s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F GZC_1764 fc m).
  Proof.
    intros RNG Q p flush sp m F fc r0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RS32 RS56 MI P0 (AL & SZ & RV) (FP & FPS) SEP C32 C56 CR FLR K0 K1.
    unfold gzc_any, GZC_1764, GZC_1804, GZC_1808 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in C56, K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 240) with (sp + -240) in * by lia.
    replace (sp - 216) with (sp + -216) in * by lia.
     
    zstep. zstep. zstep.
    destruct (Z.eq_dec flush 4) as [F4 | F4].
    -  
      brF_f B0. clear B0. zstep. shz_rd SZ 13. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
      eapply (K1 F4); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR].
    - brF_t B0. clear B0. exact (K0 F4 _).
  Qed.

  

  Lemma gzc_p1736AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 8 ->
    rw_cells psegsAUS m (sp - 144) [C8 (wz p)] ->
    evtF psegsAUS RNG Q
      (gzc_any (wz GZC_1756) sp gp tp t0 t1 t2 s0 s1 (wz p) (wz (-2)) (wz AddrAUS.d_gzwrite____str__6) a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1736 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSL CP K.
    unfold gzc_any, GZC_1736, GZC_1756 in *.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 144) with (sp + -144) in * by lia.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gzc_p1756AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (-1)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1808 fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1756 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1756, GZC_1808 in *.
     
    zstep. zstep. exact K.
  Qed.

  

  Lemma gzc_p1548AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 8 ->
    rw_cells psegsAUS m (sp - 144) [C8 (wz p)] ->
    evtF psegsAUS RNG Q
      (gzc_any (wz GZC_1568) sp gp tp t0 t1 t2 s0 s1 (wz p) (wz (-1)) a0 a3 a4 a5 a6 a7 s2 s3 s4 (wz (-1)) s6 s7 s8
         s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1548 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSL CP K.
    unfold gzc_any, GZC_1548, GZC_1568 in *.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 144) with (sp + -144) in * by lia.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzc_p1712AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzc_any (wz GZC_1732) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-1)) a0 a3 a4 a5 a6 a7 s2 s3 s4 (wz (-1)) s6 s7 s8
         s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1712 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1712, GZC_1732 in *.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gzc_p1568AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1808 fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1568 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1568, GZC_1808 in *.
    zstep. exact K.
  Qed.

  Lemma gzc_p1732AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1808 fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1732 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1732, GZC_1808 in *.
    zstep. exact K.
  Qed.

End GzCompPf3AU.
