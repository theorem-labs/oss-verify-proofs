(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.   
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZFU_WRITE_MODE : Z := 31153.

Definition GZFU_80 : Z := (addr! (AddrAUS.f_gzwrite + 80)).     
Definition GZFU_136 : Z := (addr! (AddrAUS.f_gzwrite + 136)).   
Definition GZFU_160 : Z := (addr! (AddrAUS.f_gzwrite + 160)).   
Definition GZFU_180 : Z := (addr! (AddrAUS.f_gzwrite + 180)).   
Definition GZFU_184 : Z := (addr! (AddrAUS.f_gzwrite + 184)).   
Definition GZFU_204 : Z := (addr! (AddrAUS.f_gzwrite + 204)).   
Definition GZFU_208 : Z := (addr! (AddrAUS.f_gzwrite + 208)).   

Definition gzfu_frame (x1 x8 x9 x18 : word) : list cell := [C8 x18; C8 x9; C8 x8; C8 x1].

Definition gzfu_any (ra : word) (sp : Z) (gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
    s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z) (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 32)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAUS).

Section GzWriteFPfAU.
  Context {rc : runConstT}.

  Lemma gzfu_headAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p mode sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    lo + 32 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 32 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 32) 32 ->
    0 < p -> rw_cells psegsAUS m (p + 24) [C4 (wz mode)] -> 0 <= mode < 2 ^ 31 ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 32 \/ sp <= p) ->
    (mode <> GZFU_WRITE_MODE -> forall (m' : mem) (y13 y15 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 32) ->
       rw_cells psegsAUS m' (sp - 32) (gzfu_frame x1 x8 x9 x18) ->
       evtF psegsAUS RNG Q
         (gzfu_any x1 sp x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 y13 (wz SHB) y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
            x26 x27 x28 x29 x30 x31 F GZFU_204 fc m')) ->
    (mode = GZFU_WRITE_MODE -> forall (m' : mem) (y13 y15 : word),
       munch [(sp - 32, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 32) ->
       rw_cells psegsAUS m' (sp - 32) (gzfu_frame x1 x8 x9 x18) ->
       evtF psegsAUS RNG Q
         (gzfu_any x1 sp x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12 y13 (wz SHB) y15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
            x26 x27 x28 x29 x30 x31 F GZFU_80 fc m')) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz AddrAUS.f_gzwrite) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p mode sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CMD MDR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K0 K1.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzfu_any, GZFU_80, GZFU_204, GZFU_WRITE_MODE, gzfu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (L7 : Z.land p 7 = 0) by (change 7 with (Z.ones 3); rewrite Z.land_ones by lia; lia).
    pose proof (munch_refl [(sp - 32, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 32) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    
    zstep. carve_frame 32%nat ST. zstep. zstep. zstep. zstep. zstep. brF_f B0. clear B0.
    
    zstep. zstep. brF_f B0. clear B0.
    
    zstep. zstep. zstep. zstep. zstep. zstep. vsh p 24 SV ESV.
    
    shz_rd SZ 3. zstep. zstep. if_false. zstep. rewrite (sx32_small mode) by lia. zstep. zstep. zstep.
    replace (sp + -32) with (sp - 32) in * by lia.
    destruct (Z.eq_dec mode 31153) as [E | NE].
    - brF_f B0. clear B0.
      eapply (K1 E); [exact MU | exact WM | exact MI | exact ST | exact FR].
    - brF_t B0. clear B0.
      eapply (K0 NE); [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

  Lemma gzfu_p80AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p er ag sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (we : word)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 120) [C4 we] -> sx32 we = wz er -> - 2 ^ 31 <= er < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 76) [C4 (wz ag)] -> 0 <= ag < 2 ^ 31 ->
    ((er = 0 \/ ag <> 0) -> forall y13 y14 y15 : word, evtF psegsAUS RNG Q
       (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 y13 y14 y15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZFU_136 fc m)) ->
    (er <> 0 -> ag = 0 -> forall y13 y14 y15 : word, evtF psegsAUS RNG Q
       (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 y13 y14 y15 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZFU_204 fc m)) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 (wz p) a1 a2 a3 (wz SHB) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_80 fc m).
  Proof.
    intros RNG Q p er ag sp m F fc we ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG P0 (AL & SZ & RV) (FP & FPS) CER HE ERR CAG AGR KW K0.
    unfold gzfu_any, GZFU_80, GZFU_136, GZFU_204 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    
    zstep. zstep. zstep. vsh p 120 SV ESV. shz_rd SZ 15. zstep. zstep. if_false. zstep. rewrite HE. zstep.
    destruct (Z.eq_dec er 0) as [E0 | E0].
    - brF_t B0. clear B0. exact (KW (or_introl E0) _ _ _).
    - brF_f B0. clear B0.
      
      zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false. zstep.
      rewrite (sx32_small ag) by lia. zstep.
      destruct (Z.eq_dec ag 0) as [A0 | A0].
      + brF_t B0. clear B0. exact (K0 E0 A0 _ _ _).
      + brF_f B0. clear B0. exact (KW (or_intror A0) _ _ _).
  Qed.

  Lemma gzfu_p136AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzfu_any (wz GZFU_160) sp gp tp t0 t1 t2 a0 a1 a0 (wz 0) (wz 0) a3 a4 a5 a6 a7 a2 s3 s4 s5 s6 s7 s8 s9 s10 s11
         t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_136 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzfu_any, GZFU_136, GZFU_160 in *.
    
    zstep. zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  Lemma gzfu_p160AU : forall (RNG : footprint) (Q : machine_state -> Prop) (lz sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    - 2 ^ 31 <= lz < 2 ^ 31 ->
    (lz < 0 -> evtF psegsAUS RNG Q
       (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz lz) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
          F GZFU_184 fc m)) ->
    (0 <= lz -> evtF psegsAUS RNG Q
       (gzfu_any (wz GZFU_180) sp gp tp t0 t1 t2 s0 s1 s0 s1 (wz lz) a3 a4 a5 a6 a7 (wz lz) s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F AddrAUS.f_gz_write fc m)) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz lz) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_160 fc m).
  Proof.
    intros RNG Q lz sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG LZR KN KP.
    unfold gzfu_any, GZFU_160, GZFU_180, GZFU_184 in *.
    
    zstep.
    destruct (Z_lt_dec lz 0) as [LT | GE].
    - brF_t B0. clear B0. exact (KN LT).
    - 
      brF_f B0. clear B0. zstep. zstep. zstep. zstep. exact (KP ltac:(lia)).
  Qed.

  Lemma gzfu_p180AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_208 fc m) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_180 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzfu_any, GZFU_180, GZFU_208 in *.
    zstep. exact K.
  Qed.

  Lemma gzfu_p184AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzfu_any (wz GZFU_204) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-3)) (wz AddrAUS.d_gzwrite____str) a3 a4 a5 a6 a7 s2 s3 s4
         s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_184 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzfu_any, GZFU_184, GZFU_204 in *.
    
    zstep. zstep. zstep. zstep. zstep. exact K.
  Qed.

  Lemma gzfu_p204AU : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 (wz 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_208 fc m) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_204 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzfu_any, GZFU_204, GZFU_208 in *.
    zstep. exact K.
  Qed.

  Lemma gzfu_epiAU : forall (RNG : footprint) (Q : machine_state -> Prop) (r sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (x1 x8 x9 x18 : word)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 32) 32 ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp - 32) -> lo + 32 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAUS m (sp - 32) (gzfu_frame x1 x8 x9 x18) ->
    0 <= r < 2 ^ 31 ->
    (stk psegsAUS m lo sp ->
     evtF psegsAUS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 (wz r) a1 a2 a3 a4 a5 a6 a7 x18 s3 s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (gzfu_any ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZFU_208 fc m).
  Proof.
    intros RNG Q r sp lo m F fc x1 x8 x9 x18 ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
      s11 t3 t4 t5 t6 RIMG RSTK MI ST LO SPH FR RR K.
    unfold gzfu_any, GZFU_208, gzfu_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 32) with (sp + -32) in * by lia.
    
    zstep. replace (r + 0) with r by lia. rewrite (SysStep.swrap32_small r) by lia.
    zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzWriteFPfAU.
