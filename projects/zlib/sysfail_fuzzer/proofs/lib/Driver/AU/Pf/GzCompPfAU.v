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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition GZC_124 : Z := (addr! (AddrAUS.f_gz_comp + 124)).     
Definition GZC_132 : Z := (addr! (AddrAUS.f_gz_comp + 132)).     
Definition GZC_164 : Z := (addr! (AddrAUS.f_gz_comp + 164)).     
Definition GZC_196 : Z := (addr! (AddrAUS.f_gz_comp + 196)).     
Definition GZC_560 : Z := (addr! (AddrAUS.f_gz_comp + 560)).     
Definition GZC_1804 : Z := (addr! (AddrAUS.f_gz_comp + 1804)).   
Definition GZC_1808 : Z := (addr! (AddrAUS.f_gz_comp + 1808)).   

 
Definition gzc_frame (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 168 j; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Definition gzc_frameH (j1 : list byte) (w120 w128 : word) (j2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 120 j1; C8 w120; C8 w128; CB 32 j2;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Definition gzc_any (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 272)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAUS).

 
Definition gzc_ms1 (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 : word) (p : Z)
    (a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem)
    : machine_state :=
  gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz p) s5 (wz SHB) (wz (p + 40))
    (wz (shadow_of p + 5)) s9 s10 s11 t3 t4 t5 t6 F pc fc m.

 
Lemma land7_mod8 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

Section GzCompPfAU.
  Context {rc : runConstT}.

  

  Lemma gzc_headAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p size sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    lo + 272 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    0 < p -> rw_cells psegsAUS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    (size = 0 -> forall (m' : mem) (j1 j2 : list byte),
       munch [(sp - 272, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 272) ->
       rw_cells psegsAUS m' (sp - 272)
         (gzc_frameH j1 x11 (wz p) j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAUS RNG Q
         (gzc_ms1 (wz GZC_124) sp x3 x4 x5 x6 x7 x8 x9 p (wz p) x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x25 x26 x27
            x28 x29 x30 x31 F AddrAUS.f_gz_init fc m')) ->
    (size <> 0 -> forall (m' : mem) (j1 j2 : list byte) (y10 : word),
       munch [(sp - 272, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 272) ->
       rw_cells psegsAUS m' (sp - 272)
         (gzc_frameH j1 x11 (wz p) j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAUS RNG Q
         (gzc_ms1 x1 sp x3 x4 x5 x6 x7 x8 x9 p y10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x21 x25 x26 x27
            x28 x29 x30 x31 F GZC_132 fc m')) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrAUS.f_gz_comp) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p size sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CSZ SZR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzc_ms1, gzc_any, GZC_124, GZC_132, gzc_frameH in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8; lia).
    pose proof (munch_refl [(sp - 272, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    unfold shadow_of in K0, K1.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 272%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    vsh p 40 SV ESV. shz_rd SZ 5.
     
    zstep. zstep. if_false. zstep. rewrite (sx32_small size) by lia. zstep.
    replace (sp + -272) with (sp - 272) in * by lia.
    destruct (Z.eq_dec size 0) as [S0 | S0].
    -  
      brF_f B0. clear B0. zstep. zstep.
      eapply (K0 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_t B0. clear B0.
      eapply (K1 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

   
  Lemma gzc_p124AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAUS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (-1)) s9 s10 s11 t3 t4 t5 t6
          F GZC_1808 fc m)) ->
    (r = 0 -> evtF psegsAUS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (-1)) s9 s10 s11 t3 t4 t5 t6
          F GZC_132 fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
         F GZC_124 fc m).
  Proof.
    intros RNG Q p r sp m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzc_ms1, gzc_any, GZC_124, GZC_132, GZC_1808 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

   
  Lemma gzc_p132AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p direct sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 64) [C4 (wz direct)] -> 0 <= direct < 2 ^ 31 ->
    (direct = 0 -> forall y10 y11 : word, evtF psegsAUS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 (wz (p + 136)) p y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
          F GZC_560 fc m)) ->
    (direct <> 0 -> forall y10 y11 : word, evtF psegsAUS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 (wz (p + 136)) p y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
          F GZC_164 fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
         F GZC_132 fc m).
  Proof.
    intros RNG Q p direct sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CDI DIR K0 K1.
    unfold gzc_ms1, gzc_any, GZC_132, GZC_164, GZC_560 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8. zstep. zstep. if_false.
    zstep. rewrite (sx32_small direct) by lia. zstep. zstep.
    destruct (Z.eq_dec direct 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _ _).
    - brF_f B0. clear B0. exact (K1 NE _ _).
  Qed.

  

  Lemma gzc_p164AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    (avail = 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) s1 p y10 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144)) s5 s9 s10
          s11 t3 t4 t5 t6 F GZC_1804 fc m)) ->
    (avail <> 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzc_ms1 (wz GZC_196) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) s1 p y10 a1 a2 a3 a4 a5 a6 a7 s2
          (wz (p + 144)) s5 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f___errno_location fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
         F GZC_164 fc m).
  Proof.
    intros RNG Q p avail sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CAV AVR K0 K1.
    unfold gzc_ms1, gzc_any, GZC_164, GZC_196, GZC_1804 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
    zstep. rewrite (sx32_small avail) by lia. zstep.
    destruct (Z.eq_dec avail 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _).
    -  
      brF_f B0. clear B0. zstep. exact (K1 NE _).
  Qed.

   
  Lemma gzc_p1804AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1808 fc m) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1804 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1804, GZC_1808 in *.
    zstep. exact K.
  Qed.

   
  Lemma gzc_epiAU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp - 272) -> lo + 272 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAUS m (sp - 272) (gzc_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    (stk psegsAUS m lo sp ->
     evtF psegsAUS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 s5 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1808 fc m).
  Proof.
    intros RNG Q sp lo m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI ST LO SPH FR K.
    unfold gzc_any, GZC_1808, gzc_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 272) with (sp + -272) in * by lia.
     
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzCompPfAU.
