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

 
Definition GZZ_120 : Z := (addr! (AddrAUS.f_gz_zero + 120)).    
Definition GZZ_128 : Z := (addr! (AddrAUS.f_gz_zero + 128)).    
Definition GZZ_168 : Z := (addr! (AddrAUS.f_gz_zero + 168)).    
Definition GZZ_176 : Z := (addr! (AddrAUS.f_gz_zero + 176)).    
Definition GZZ_264 : Z := (addr! (AddrAUS.f_gz_zero + 264)).    
Definition GZZ_324 : Z := (addr! (AddrAUS.f_gz_zero + 324)).    
Definition GZZ_764 : Z := (addr! (AddrAUS.f_gz_zero + 764)).    

 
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
  MS (mkR ra (wz (sp - 144)) gp tp t0 t1 t2 (wz p) (wz (p + 40)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
          s11 t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAUS).

 
Lemma land7_mod8 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.

Section GzZeroPfAU.
  Context {rc : runConstT}.

  

  Lemma gzz_headAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p size sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    lo + 144 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    0 < p -> rw_cells psegsAUS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    (size = 0 -> forall (m' : mem) (j : list byte),
       munch [(sp - 144, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 144) ->
       rw_cells psegsAUS m' (sp - 144)
         (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAUS RNG Q
         (MS (mkR (wz GZZ_120) (wz (sp - 144)) x3 x4 x5 x6 x7 (wz p) (wz (p + 40)) (wz p) x11 x12
                  x13 x14 x15 x16 x17 x18 x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz AddrAUS.f_gz_init) fc None m' (seg_rom psegsAUS))) ->
    (size <> 0 -> forall (m' : mem) (j : list byte) (y10 : word),
       munch [(sp - 144, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 144) ->
       rw_cells psegsAUS m' (sp - 144)
         (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAUS RNG Q
         (MS (mkR x1 (wz (sp - 144)) x3 x4 x5 x6 x7 (wz p) (wz (p + 40)) y10 x11 x12
                  x13 x14 x15 x16 x17 x18 x19 x20 (wz SHB) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (wz GZZ_128) fc None m' (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrAUS.f_gz_zero) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p size sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CSZ SZR (GOT & SHV) (AL & SZ & RV) (FP & FPS)
      SEP K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold GZZ_120, GZZ_128, gzz_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8; lia).
    pose proof (munch_refl [(sp - 144, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 144) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    unfold shadow_of in K0, K1.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 144%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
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

  

  Lemma gzz_ret_initAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAUS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_764 fc m)) ->
    (r = 0 -> evtF psegsAUS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_128 fc m)) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_120 fc m).
  Proof.
    intros RNG Q p r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzz_ms, GZZ_120, GZZ_128, GZZ_764 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

  

  Lemma gzz_p128AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    gz_blkA m p -> gz_fpA RNG p ->
    (avail <> 0 -> evtF psegsAUS RNG Q
       (gzz_ms (wz GZZ_168) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 s4 (wz SHB) s6 s7
          (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_comp fc m)) ->
    (avail = 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p y10 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 s4 (wz SHB) s6 s7
          (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F GZZ_176 fc m)) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_128 fc m).
  Proof.
    intros RNG Q p avail sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 CAV AVR (AL & SZ & RV) (FP & FPS) K1 K0.
    unfold gzz_ms, GZZ_128, GZZ_168, GZZ_176 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18.
    zstep. zstep. if_false. zstep. rewrite (sx32_small avail) by lia. zstep.
    destruct (Z.eq_dec avail 0) as [A0 | A0].
    - brF_t B0. clear B0. eapply (K0 A0).
    - brF_f B0. clear B0. zstep. zstep. zstep. exact (K1 A0).
  Qed.

  

  Lemma gzz_ret_comp1AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAUS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_764 fc m)) ->
    (r = 0 -> evtF psegsAUS RNG Q
       (gzz_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZZ_176 fc m)) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_168 fc m).
  Proof.
    intros RNG Q p r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzz_ms, GZZ_168, GZZ_176, GZZ_764 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

  

  Lemma gzz_p176AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p size skip inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (sp - 144)
      (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    (forall n, n = Z.min skip size -> evtF psegsAUS RNG Q
       (gzz_ms (wz GZZ_264) sp gp tp t0 t1 t2 p (wz inb) (wz 0) (wz n) a3 a4 a5 a6 a7 s2 (wz (p + 48)) (wz (p + 112))
          (wz SHB) s6 (wz n) s8 (wz (shadow_of p + 6)) (wz (shadow_of p + 14)) s11 t3 t4 t5 t6
          F AddrAUS.f___asan_memset fc m)) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_176 fc m).
  Proof.
    intros RNG Q p size skip inb sp m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK P0 (AL & SZ & RV) (FP & FPS) FR CSZ SZR CSK SKR CIN K.
    unfold gzz_ms, GZZ_176, GZZ_264, gzz_frame in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in FR, K.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
     
    zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false.
     
    zstep. rewrite (zx32_smallL size) by lia. zstep. zstep.
    rewrite (bv_lts_small64 skip size) by lia.
    destruct (Z.ltb_spec skip size) as [LT | GE]; cbv iota.
    -  
      zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small skip) by lia.
      exact (K skip ltac:(lia)).
    -  
      zstep. zstep. zstep. zstep. zstep.
      rewrite (Z.mod_small size) by lia.
      exact (K size ltac:(lia)).
  Qed.

  

  Lemma gzz_p264AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p n inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 144)
      (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 144) [C4 av0] ->
    rw_cells psegsAUS m (p + 136) [C8 ni0] ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    0 <= n < 2 ^ 31 ->
    (forall (m' : mem) (j' : list byte),
       munch [(sp - 144, sp); (p, p + 248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 144)
         (gzz_frame24 j' (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz n)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAUS RNG Q
         (gzz_ms (wz GZZ_324) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4
            (wz SHB) s6 (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 (wz (shadow_of p + 17)) t3 t4 t5 t6
            F AddrAUS.f_gz_comp fc m')) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 (wz SHB) s6 (wz n)
         (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 s11 t3 t4 t5 t6 F GZZ_264 fc m).
  Proof.
    intros RNG Q p n inb sp m F fc j av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN NR K.
    unfold gzz_ms, GZZ_264, GZZ_324, gzz_frame, gzz_frame24 in *.
    pose proof (munch_refl [(sp - 144, sp); (p, p + 248)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 144) P0 RV SPL) as SV1.
    unfold shadow_of in FR, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CAV | exact CNI
              | exact CIN].
  Qed.

   
  Lemma gzz_epiAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp - 144) -> lo + 144 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAUS m (sp - 144)
      [CB 40 j; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] ->
    (stk psegsAUS m lo sp ->
     evtF psegsAUS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 (wz r) (wz r) a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 (wz r) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZZ_764 fc m).
  Proof.
    intros RNG Q p r sp lo m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI ST LO SPH FR K.
    unfold gzz_ms, GZZ_764 in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 144) with (sp + -144) in * by lia.
     
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzZeroPfAU.
