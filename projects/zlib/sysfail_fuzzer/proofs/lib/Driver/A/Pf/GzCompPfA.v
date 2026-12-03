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

 
Definition GZC_112 : Z := (addr! (AddrAS.f_gz_comp + 112)).     
Definition GZC_120 : Z := (addr! (AddrAS.f_gz_comp + 120)).     
Definition GZC_152 : Z := (addr! (AddrAS.f_gz_comp + 152)).     
Definition GZC_192 : Z := (addr! (AddrAS.f_gz_comp + 192)).     
Definition GZC_484 : Z := (addr! (AddrAS.f_gz_comp + 484)).     
Definition GZC_1708 : Z := (addr! (AddrAS.f_gz_comp + 1708)).   
Definition GZC_1712 : Z := (addr! (AddrAS.f_gz_comp + 1712)).   

 
Definition gzc_frame (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 184 j; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Definition gzc_any (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 288)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAS).



Definition gzc_ms1 (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 : word) (p : Z) (fl : word)
    (a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem)
    : machine_state :=
  gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 40)) s5 (wz p) (wz (shadow_of p + 5)) s8
    (wz SHB) fl s11 t3 t4 t5 t6 F pc fc m.

Section GzCompPfA.
  Context {rc : runConstT}.

  

  Lemma gzc_headA : forall (RNG : footprint) (Q : machine_state -> Prop) (p size sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 288 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    0 < p -> rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    (size = 0 -> forall (m' : mem) (j : list byte) (y12 : word),
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 288) ->
       rw_cells psegsAS m' (sp - 288) (gzc_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzc_ms1 (wz GZC_112) sp x3 x4 x5 x6 x7 x8 x9 p x11 (wz p) x11 y12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x27
            x28 x29 x30 x31 F AddrAS.f_gz_init fc m')) ->
    (size <> 0 -> forall (m' : mem) (j : list byte) (y10 y12 : word),
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 288) ->
       rw_cells psegsAS m' (sp - 288) (gzc_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzc_ms1 x1 sp x3 x4 x5 x6 x7 x8 x9 p x11 y10 x11 y12 x13 x14 x15 x16 x17 x18 x19 x21 x24 x27
            x28 x29 x30 x31 F GZC_120 fc m')) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz AddrAS.f_gz_comp) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG Q p size sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CSZ SZR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzc_ms1, gzc_any, GZC_112, GZC_120, gzc_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 288, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    unfold shadow_of in K0, K1.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 288%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    vsh p 40 SV ESV. shz_rd SZ 5.
     
    zstep. zstep. zstep. if_false. zstep. rewrite (sx32_small size) by lia. zstep.
    replace (sp + -288) with (sp - 288) in * by lia.
    destruct (Z.eq_dec size 0) as [S0 | S0].
    -  
      brF_f B0. clear B0. zstep. zstep.
      eapply (K0 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_t B0. clear B0.
      eapply (K1 S0); [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

   
  Lemma gzc_p112A : forall (RNG : footprint) (Q : machine_state -> Prop) (p r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (-1)) s8 s11 t3 t4 t5 t6
          F GZC_1712 fc m)) ->
    (r = 0 -> evtF psegsAS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (-1)) s8 s11 t3 t4 t5 t6
          F GZC_120 fc m)) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
         F GZC_112 fc m).
  Proof.
    intros RNG Q p r sp m F fc fl ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzc_ms1, gzc_any, GZC_112, GZC_120, GZC_1712 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

   
  Lemma gzc_p120A : forall (RNG : footprint) (Q : machine_state -> Prop) (p direct sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 64) [C4 (wz direct)] -> 0 <= direct < 2 ^ 31 ->
    (direct = 0 -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 (wz (p + 136)) p fl y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
          F GZC_484 fc m)) ->
    (direct <> 0 -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 s0 (wz (p + 136)) p fl y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
          F GZC_152 fc m)) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
         F GZC_120 fc m).
  Proof.
    intros RNG Q p direct sp m F fc fl ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CDI DIR K0 K1.
    unfold gzc_ms1, gzc_any, GZC_120, GZC_152, GZC_484 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8. zstep. zstep. if_false.
    zstep. rewrite (sx32_small direct) by lia. zstep. zstep.
    destruct (Z.eq_dec direct 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _ _).
    - brF_f B0. clear B0. exact (K1 NE _ _).
  Qed.

  

  Lemma gzc_p152A : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    (avail = 0 -> forall y10 : word, evtF psegsAS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) s1 p fl y10 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144)) s5 s8
          s11 t3 t4 t5 t6 F GZC_1708 fc m)) ->
    (avail <> 0 -> forall y10 : word, evtF psegsAS RNG Q
       (gzc_ms1 (wz GZC_192) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) s1 p fl y10 a1 a2 a3 a4 a5 a6 a7 s2
          (wz (p + 144)) s5 (wz (2 ^ 31 - 1)) s11 t3 t4 t5 t6 F AddrAS.f___errno_location fc m)) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
         F GZC_152 fc m).
  Proof.
    intros RNG Q p avail sp m F fc fl ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CAV AVR K0 K1.
    unfold gzc_ms1, gzc_any, GZC_152, GZC_192, GZC_1708 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
    zstep. rewrite (sx32_small avail) by lia. zstep.
    destruct (Z.eq_dec avail 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _).
    -  
      brF_f B0. clear B0. zstep. zstep. zstep. exact (K1 NE _).
  Qed.

   
  Lemma gzc_p1708A : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1712 fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1708 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1708, GZC_1712 in *.
    zstep. exact K.
  Qed.

   
  Lemma gzc_epiA : forall (RNG : footprint) (Q : machine_state -> Prop) (sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m -> stk psegsAS m lo (sp - 288) -> lo + 288 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAS m (sp - 288) (gzc_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    (stk psegsAS m lo sp ->
     evtF psegsAS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 s5 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1712 fc m).
  Proof.
    intros RNG Q sp lo m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI ST LO SPH FR K.
    unfold gzc_any, GZC_1712, gzc_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 288) with (sp + -288) in * by lia.
     
    zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzCompPfA.
