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

 
Definition GZW_124 : Z := (addr! (AddrAS.f_gz_write + 124)).    
Definition GZW_132 : Z := (addr! (AddrAS.f_gz_write + 132)).    
Definition GZW_168 : Z := (addr! (AddrAS.f_gz_write + 168)).    
Definition GZW_176 : Z := (addr! (AddrAS.f_gz_write + 176)).    
Definition GZW_780 : Z := (addr! (AddrAS.f_gz_write + 780)).    
Definition GZW_788 : Z := (addr! (AddrAS.f_gz_write + 788)).    
Definition GZW_972 : Z := (addr! (AddrAS.f_gz_write + 972)).    

 
Definition gzw_frame0 (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 56 j; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Definition gzw_frame (j : list byte) (w48 : word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : list cell :=
  [CB 48 j; C8 w48; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8;
   C8 x1].

 
Definition gzw_any (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 160)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAS).

Section GzWritePfA.
  Context {rc : runConstT}.

  

  Lemma gzw_headA : forall (RNG : footprint) (Q : machine_state -> Prop) (p buf len size sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 160 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 160 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 160) 160 ->
    0 < p -> rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    0 <= len < 2 ^ 31 ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 160 \/ sp <= p) ->
    (len = 0 -> forall (m' : mem) (j : list byte),
       munch [(sp - 160, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 160) ->
       rw_cells psegsAS m' (sp - 160) (gzw_frame0 j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzw_any x1 sp x3 x4 x5 x6 x7 x8 x9 (wz p) (wz buf) (wz len) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
            x25 x26 x27 x28 x29 x30 x31 F GZW_780 fc m')) ->
    (len <> 0 -> size = 0 -> forall (m' : mem) (j : list byte),
       munch [(sp - 160, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 160) ->
       rw_cells psegsAS m' (sp - 160)
         (gzw_frame j (wz (shadow_of p + 5)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzw_any (wz GZW_124) sp x3 x4 x5 x6 x7 x8 (wz p) (wz p) (wz buf) (wz len) x13 x14 x15 x16 x17 (wz (p + 40))
            x19 (wz buf) x21 x22 x23 x24 x25 (wz SHB) (wz len) x28 x29 x30 x31 F AddrAS.f_gz_init fc m')) ->
    (len <> 0 -> size <> 0 -> forall (m' : mem) (j : list byte) (y10 : word),
       munch [(sp - 160, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 160) ->
       rw_cells psegsAS m' (sp - 160)
         (gzw_frame j (wz (shadow_of p + 5)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzw_any x1 sp x3 x4 x5 x6 x7 x8 (wz p) y10 (wz buf) (wz len) x13 x14 x15 x16 x17 (wz (p + 40))
            x19 (wz buf) x21 x22 x23 x24 x25 (wz SHB) (wz len) x28 x29 x30 x31 F GZW_132 fc m')) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz buf) (wz len)
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz AddrAS.f_gz_write) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG Q p buf len size sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CSZ SZR LNR (GOT & SHV) (AL & SZ & RV) (FP & FPS)
      SEP KZ K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzw_any, GZW_124, GZW_132, GZW_780, gzw_frame0, gzw_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 160, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 160) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    unfold shadow_of in K0, K1.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 160%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep.
    destruct (Z.eq_dec len 0) as [L0 | L0].
    - brF_t B0. clear B0.
      replace (sp + -160) with (sp - 160) in * by lia.
      eapply (KZ L0); [exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_f B0. clear B0.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      vsh p 40 SV ESV.
       
      zstep. shz_rd SZ 5. zstep. zstep. if_false. zstep. rewrite (sx32_small size) by lia. zstep.
      replace (sp + -160) with (sp - 160) in * by lia.
      destruct (Z.eq_dec size 0) as [S0 | S0].
      +  
        brF_f B0. clear B0. zstep. zstep.
        eapply (K0 L0 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
      + brF_t B0. clear B0.
        eapply (K1 L0 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

  

  Lemma gzw_p124A : forall (RNG : footprint) (Q : machine_state -> Prop) (r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAS RNG Q
       (gzw_any ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZW_780 fc m)) ->
    (r = 0 -> evtF psegsAS RNG Q
       (gzw_any ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZW_132 fc m)) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZW_124 fc m).
  Proof.
    intros RNG Q r sp m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzw_any, GZW_124, GZW_132, GZW_780 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

  

  Lemma gzw_p132A : forall (RNG : footprint) (Q : machine_state -> Prop) (p skip sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 112) [C8 (wz skip)] -> 0 <= skip < 2 ^ 63 ->
    (skip = 0 -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzw_any ra sp gp tp t0 t1 t2 s0 (wz p) y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11
          t3 t4 t5 t6 F GZW_176 fc m)) ->
    (skip <> 0 -> forall y11 : word, evtF psegsAS RNG Q
       (gzw_any (wz GZW_168) sp gp tp t0 t1 t2 s0 (wz p) (wz p) y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
          (wz SHB) s11 t3 t4 t5 t6 F AddrAS.f_gz_zero fc m)) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 (wz SHB) s11 t3 t4 t5 t6
         F GZW_132 fc m).
  Proof.
    intros RNG Q p skip sp m F fc ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CSK SKR K0 K1.
    unfold gzw_any, GZW_132, GZW_168, GZW_176 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 112 SV ESV. shz_rd SZ 14. zstep. zstep. if_false. zstep. zstep.
    destruct (Z.eq_dec skip 0) as [S0 | S0].
    - brF_t B0. clear B0. exact (K0 S0 _ _).
    -  
      brF_f B0. clear B0. zstep. zstep. exact (K1 S0 _).
  Qed.

  

  Lemma gzw_p168A : forall (RNG : footprint) (Q : machine_state -> Prop) (r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAS RNG Q
       (gzw_any ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZW_780 fc m)) ->
    (r = 0 -> evtF psegsAS RNG Q
       (gzw_any ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZW_176 fc m)) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZW_168 fc m).
  Proof.
    intros RNG Q r sp m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzw_any, GZW_168, GZW_176, GZW_780 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

   
  Lemma gzw_p780A : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz 0) t3 t4 t5 t6
         F GZW_972 fc m) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZW_780 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzw_any, GZW_780, GZW_972 in *.
    zstep. zstep. exact K.
  Qed.

   
  Lemma gzw_p788A : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (put : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 128) 8 ->
    rw_cells psegsAS m (sp - 128) [C8 put] ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 put t3 t4 t5 t6
         F GZW_972 fc m) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZW_788 fc m).
  Proof.
    intros RNG Q sp m F fc put ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSL C32 K.
    unfold gzw_any, GZW_788, GZW_972 in *.
    replace (sp - 160) with (sp + -160) in * by lia. replace (sp - 128) with (sp + -128) in * by lia.
    zstep. zstep. exact K.
  Qed.

   
  Lemma gzw_epiA : forall (RNG : footprint) (Q : machine_state -> Prop) (sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 160) 160 ->
    mem_inv psegsAS m -> stk psegsAS m lo (sp - 160) -> lo + 160 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAS m (sp - 160) (gzw_frame0 j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    (stk psegsAS m lo sp ->
     evtF psegsAS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 s11 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZW_972 fc m).
  Proof.
    intros RNG Q sp lo m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI ST LO SPH FR K.
    unfold gzw_any, GZW_972, gzw_frame0 in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 160) with (sp + -160) in * by lia.
     
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzWritePfA.
