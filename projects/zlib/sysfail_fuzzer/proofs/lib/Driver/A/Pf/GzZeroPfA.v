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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition GZZ_112 : Z := (addr! (AddrAS.f_gz_zero + 112)).    
Definition GZZ_120 : Z := (addr! (AddrAS.f_gz_zero + 120)).    
Definition GZZ_160 : Z := (addr! (AddrAS.f_gz_zero + 160)).    
Definition GZZ_168 : Z := (addr! (AddrAS.f_gz_zero + 168)).    
Definition GZZ_256 : Z := (addr! (AddrAS.f_gz_zero + 256)).    
Definition GZZ_308 : Z := (addr! (AddrAS.f_gz_zero + 308)).    
Definition GZZ_676 : Z := (addr! (AddrAS.f_gz_zero + 676)).    

 
Definition gzz_frame (j : list byte) (sh : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 32 j; C8 (wz sh); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8;
   C8 x1].

 
Definition gzz_frame24 (j : list byte) (w24 : word) (sh : Z) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : list cell :=
  [CB 24 j; C8 w24; C8 (wz sh); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9;
   C8 x8; C8 x1].

 
Definition gzz_ms (ra : word) (sp : Z) (gp tp t0 t1 t2 : word) (p : Z)
    (a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z)
    (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 144)) gp tp t0 t1 t2 (wz (p + 40)) (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
          s11 t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAS).

Section GzZeroPfA.
  Context {rc : runConstT}.

  

  Lemma gzz_headA : forall (RNG : footprint) (Q : machine_state -> Prop) (p size sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 144 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    0 < p -> rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    (size = 0 -> forall (m' : mem) (j : list byte) (y11 : word),
       munch [(sp - 144, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 144) ->
       rw_cells psegsAS m' (sp - 144)
         (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (MS (mkR (wz GZZ_112) (wz (sp - 144)) x3 x4 x5 x6 x7 (wz (p + 40)) (wz p) (wz p) y11 x12
                  x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz AddrAS.f_gz_init) fc None m' (seg_rom psegsAS))) ->
    (size <> 0 -> forall (m' : mem) (j : list byte) (y10 y11 : word),
       munch [(sp - 144, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 144) ->
       rw_cells psegsAS m' (sp - 144)
         (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (MS (mkR x1 (wz (sp - 144)) x3 x4 x5 x6 x7 (wz (p + 40)) (wz p) y10 y11 x12
                  x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 (wz SHB) x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GZZ_120) fc None m' (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz AddrAS.f_gz_zero) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG Q p size sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CSZ SZR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV. unfold HIGHMEM_LO in SPL.
    unfold GZZ_112, GZZ_120, gzz_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 144, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (PH : p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp - 144).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    unfold shadow_of in K0, K1.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 144%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    do 8 zstep.
    vsh p 40 SV ESV. shz_rd SZ 5.
     
    zstep. zstep. if_false. zstep. rewrite (sx32_small size) by lia. zstep.
    replace (sp + -144) with (sp - 144) in * by lia.
    destruct (Z.eq_dec size 0) as [S0 | S0].
    -  
      brF_f B0. clear B0. zstep. zstep.
      eapply (K0 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_t B0. clear B0.
      eapply (K1 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

  

  Lemma gzz_ret_initA : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_676 fc m)) ->
    (r = 0 -> evtF psegsAS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_120 fc m)) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_112 fc m).
  Proof.
    intros RNG Q p r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzz_ms, GZZ_112, GZZ_120, GZZ_676 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

  

  Lemma gzz_p120A : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    gz_blkA m p -> gz_fpA RNG p ->
    (avail <> 0 -> evtF psegsAS RNG Q
       (gzz_ms (wz GZZ_160) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 s4 s5 s6 (wz SHB)
          (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F AddrAS.f_gz_comp fc m)) ->
    (avail = 0 -> forall y10 : word, evtF psegsAS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p y10 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 s4 s5 s6 (wz SHB)
          (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F GZZ_168 fc m)) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_120 fc m).
  Proof.
    intros RNG Q p avail sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 CAV AVR (AL & SZ & RV) (FP & FPS) K1 K0.
    unfold gzz_ms, GZZ_120, GZZ_160, GZZ_168 in *.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (PH : p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    unfold shadow_of in K0, K1.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
    zstep. zstep. if_false. zstep. rewrite (sx32_small avail) by lia. zstep.
    destruct (Z.eq_dec avail 0) as [A0 | A0].
    - brF_t B0. clear B0. eapply (K0 A0).
    - brF_f B0. clear B0. zstep. zstep. zstep. exact (K1 A0).
  Qed.

  

  Lemma gzz_ret_comp1A : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_676 fc m)) ->
    (r = 0 -> evtF psegsAS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_168 fc m)) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_160 fc m).
  Proof.
    intros RNG Q p r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzz_ms, GZZ_160, GZZ_168, GZZ_676 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

  

  Lemma gzz_p168A : forall (RNG : footprint) (Q : machine_state -> Prop) (p size skip inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (sp - 144)
      (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    rw_cells psegsAS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 ->
    rw_cells psegsAS m (p + 48) [C8 (wz inb)] ->
    (forall n, n = Z.min skip size -> evtF psegsAS RNG Q
       (gzz_ms (wz GZZ_256) sp gp tp t0 t1 t2 p (wz inb) (wz 0) (wz n) a3 a4 a5 a6 a7 s2 (wz (p + 48)) (wz (p + 112))
          (wz n) s6 (wz SHB) s8 (wz (shadow_of p + 14)) (wz (shadow_of p + 6)) s11 t3 t4 t5 t6
          F AddrAS.f___asan_memset fc m)) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB) s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_168 fc m).
  Proof.
    intros RNG Q p size skip inb sp m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK P0 (AL & SZ & RV) (FP & FPS) FR CSZ SZR CSK SKR CIN K.
    unfold gzz_ms, GZZ_168, GZZ_256, gzz_frame in *.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (PH : p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    unfold shadow_of in FR, K.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false.
     
    zstep. rewrite (zx32_smallL size) by lia. zstep. zstep. zstep.
    rewrite (bv_lts_small64 skip size) by lia.
    destruct (Z.ltb_spec skip size) as [LT | GE]; cbv iota.
    -  
      zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small skip) by lia.
      exact (K skip ltac:(lia)).
    -  
      zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small size) by lia.
      exact (K size ltac:(lia)).
  Qed.

  

  Lemma gzz_p256A : forall (RNG : footprint) (Q : machine_state -> Prop) (p n inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 144)
      (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 144) [C4 av0] ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 48) [C8 (wz inb)] ->
    0 <= n < 2 ^ 31 ->
    (forall (m' : mem) (j' : list byte),
       munch [(sp - 144, sp); (p, p + 248)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 144)
         (gzz_frame24 j' (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAS m' (p + 144) [C4 (wz n)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAS RNG Q
         (gzz_ms (wz GZZ_308) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4
            (wz n) s6 (wz SHB) (wz (shadow_of p + 18)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6
            F AddrAS.f_gz_comp fc m')) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 (wz n) s6 (wz SHB)
         (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F GZZ_256 fc m).
  Proof.
    intros RNG Q p n inb sp m F fc j av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN NR K.
    unfold gzz_ms, GZZ_256, GZZ_308, gzz_frame, gzz_frame24 in *. unfold HIGHMEM_LO in SPL.
    pose proof (munch_refl [(sp - 144, sp); (p, p + 248)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (PH : p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp - 144).
    { unfold amem_rng, SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SVP : p + 248 <= Z.shiftr p 3 + SHB \/ Z.shiftr p 3 + SHB + 31 <= p).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    unfold shadow_of in FR, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep.
     
    zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | | exact FR | exact CAV | exact CNI | exact CIN].
    split; [exact AL | split; [ | exact RV]].
    unfold shz0, shadow_of. rewrite N31. unfold id in ESV. rewrite <- ESV. exact SZ.
  Qed.

   
  Lemma gzz_epiA : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAS m -> stk psegsAS m lo (sp - 144) -> lo + 144 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAS m (sp - 144)
      [CB 40 j; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    (stk psegsAS m lo sp ->
     evtF psegsAS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 (wz r) (wz r) a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_676 fc m).
  Proof.
    intros RNG Q p r sp lo m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI ST LO SPH FR K.
    unfold gzz_ms, GZZ_676 in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 144) with (sp + -144) in * by lia.
     
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzZeroPfA.
