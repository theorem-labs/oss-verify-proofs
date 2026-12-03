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

 
Definition GZI_112 : Z := (addr! (AddrAUS.f_gz_init + 112)).    
Definition GZI_140 : Z := (addr! (AddrAUS.f_gz_init + 140)).    
Definition GZI_172 : Z := (addr! (AddrAUS.f_gz_init + 172)).    
Definition GZI_252 : Z := (addr! (AddrAUS.f_gz_init + 252)).    
Definition GZI_272 : Z := (addr! (AddrAUS.f_gz_init + 272)).    
Definition GZI_280 : Z := (addr! (AddrAUS.f_gz_init + 280)).    
Definition GZI_296 : Z := (addr! (AddrAUS.f_gz_init + 296)).    
Definition GZI_476 : Z := (addr! (AddrAUS.f_gz_init + 476)).    
Definition GZI_496 : Z := (addr! (AddrAUS.f_gz_init + 496)).    
Definition GZI_512 : Z := (addr! (AddrAUS.f_gz_init + 512)).    
Definition GZI_524 : Z := (addr! (AddrAUS.f_gz_init + 524)).    
Definition GZI_620 : Z := (addr! (AddrAUS.f_gz_init + 620)).    
Definition GZI_676 : Z := (addr! (AddrAUS.f_gz_init + 676)).    
Definition GZI_692 : Z := (addr! (AddrAUS.f_gz_init + 692)).    

 
Definition gzi_frame (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word) : list cell :=
  [C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].



Definition gzi_ms (ra : word) (sp : Z) (gp tp t0 t1 t2 : word) (p : Z)
    (a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z)
    (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 96)) gp tp t0 t1 t2 (wz p) (wz (p + 44)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 (wz SHB)
          (wz (shadow_of p + 5)) s8 s9 s10 s11 t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAUS).

 
Lemma land7_mod8 : forall p, 0 <= p -> p mod 8 = 0 -> Z.land p 7 = 0.
Proof. intros p H0 H8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact H8. Qed.
#[local] Abbreviation M64 := (ltac:(let v := eval vm_compute in (2 ^ 64) in exact v)) (only parsing).
Lemma shl33_shr32 : forall w, 0 <= w < 2 ^ 31 -> Z.shiftr (Z.shiftl w 33 mod M64) 32 = 2 * w.
Proof.
  intros w H. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by lia. Z.div_mod_to_equations. lia.
Qed.

Section GzInitPfAU.
  Context {rc : runConstT}.

  

  Lemma gzi_headAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p want sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAUS m -> stk psegsAUS m lo sp ->
    lo + 96 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 96 ->
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 96) 96 ->
    0 < p -> rw_cells psegsAUS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    shbase_ok psegsAUS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 96 \/ sp <= p) ->
    (forall m' : mem,
       munch [(sp - 96, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> stk psegsAUS m' lo (sp - 96) ->
       rw_cells psegsAUS m' (sp - 96) (gzi_frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26) ->
       evtF psegsAUS RNG Q
         (gzi_ms (wz GZI_112) sp x3 x4 x5 x6 x7 p (wz (2 * want)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21
            x24 x25 x26 x27 x28 x29 x30 x31 F AddrAUS.f_tramp_malloc fc m')) ->
    evtF psegsAUS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                            F (wz AddrAUS.f_gz_init) fc None m (seg_rom psegsAUS)).
  Proof.
    intros RNG Q p want sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CWT WTR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzi_ms, GZI_112, gzi_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (L7 : Z.land p 7 = 0) by (apply land7_mod8; lia).
    pose proof (munch_refl [(sp - 96, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 96) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    unfold shadow_of in K.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 96%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. brF_f B0. clear B0.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    vsh p 44 SV ESV. shz_rd SZ 5.
     
    zstep. zstep. if_false. zstep. rewrite (sx32_small want) by lia. zstep. zstep.
    rewrite (shl33_shr32 want) by lia. zstep.
    replace (sp + -96) with (sp - 96) in * by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

  

  Lemma gzi_p112AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (in0 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 48) [C8 in0] -> 0 <= q < 2 ^ 64 ->
    (forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz q)] ->
       (q = 0 -> evtF psegsAUS RNG Q
          (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 (wz (p + 48)) s4 s5 s8
             (wz (shadow_of p + 6)) s10 s11 t3 t4 t5 t6 F GZI_252 fc m')) /\
       (q <> 0 -> evtF psegsAUS RNG Q
          (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 (wz (p + 48)) s4 s5 s8
             (wz (shadow_of p + 6)) s10 s11 t3 t4 t5 t6 F GZI_140 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_112 fc m).
  Proof.
    intros RNG Q p q sp m F fc in0 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CIN QR K.
    unfold gzi_ms, GZI_112, GZI_140, GZI_252 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CIN) as (K0 & K1)
    end.
    destruct (Z.eq_dec q 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E).
    - brF_f B0. clear B0. exact (K1 NE).
  Qed.

   
  Lemma gzi_p140AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p direct sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 64) [C4 (wz direct)] -> 0 <= direct < 2 ^ 31 ->
    (direct = 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzi_ms ra sp gp tp t0 t1 t2 p y10 a1 a2 a3 a4 a5 a6 a7 (wz (p + 64)) s3 (wz (p + 136)) s5
          (wz (shadow_of p + 8)) s9 s10 s11 t3 t4 t5 t6 F GZI_280 fc m)) ->
    (direct <> 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzi_ms ra sp gp tp t0 t1 t2 p y10 a1 a2 a3 a4 a5 a6 a7 (wz (p + 64)) s3 (wz (p + 136)) s5
          (wz (shadow_of p + 8)) s9 s10 s11 t3 t4 t5 t6 F GZI_172 fc m)) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_140 fc m).
  Proof.
    intros RNG Q p direct sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CDI DIR K0 K1.
    unfold gzi_ms, GZI_140, GZI_172, GZI_280 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8. zstep. zstep. if_false.
    zstep. rewrite (sx32_small direct) by lia. zstep. zstep.
    destruct (Z.eq_dec direct 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _).
    - brF_f B0. clear B0. exact (K1 NE _).
  Qed.

  

  Lemma gzi_p172AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p want direct sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ni0 sz0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 136) [C8 ni0] ->
    rw_cells psegsAUS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 40) [C4 sz0] ->
    rw_cells psegsAUS m (p + 64) [C4 (wz direct)] -> 0 <= direct < 2 ^ 31 ->
    (forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz 0)] ->
       rw_cells psegsAUS m' (p + 44) [C4 (wz want)] ->
       rw_cells psegsAUS m' (p + 40) [C4 (wz want)] ->
       rw_cells psegsAUS m' (p + 64) [C4 (wz direct)] ->
       (direct = 0 -> forall y10 y12 : word, evtF psegsAUS RNG Q
          (gzi_ms ra sp gp tp t0 t1 t2 p y10 (wz want) y12 a3 a4 a5 a6 a7 (wz (p + 64)) s3 (wz (p + 136)) s5
             (wz (shadow_of p + 8)) s9 s10 s11 t3 t4 t5 t6 F GZI_524 fc m')) /\
       (direct <> 0 -> forall y12 : word, evtF psegsAUS RNG Q
          (gzi_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz want) y12 a3 a4 a5 a6 a7 (wz (p + 64)) s3 (wz (p + 136)) s5
             (wz (shadow_of p + 8)) s9 s10 s11 t3 t4 t5 t6 F GZI_620 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 64)) s3 (wz (p + 136)) s5
         (wz (shadow_of p + 8)) s9 s10 s11 t3 t4 t5 t6 F GZI_172 fc m).
  Proof.
    intros RNG Q p want direct sp m F fc ni0 sz0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s9 s10 s11
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CNI CWT WTR CSZ CDI DIR K.
    unfold gzi_ms, GZI_172, GZI_524, GZI_620 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 5. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5.
    zstep. zstep. rewrite (sx32_small want) by lia. zstep. if_false.
     
    zstep. shz_rd SZ 8. zstep. zstep. if_false. zstep. rewrite (sx32_small direct) by lia. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CNI CWT CSZ CDI) as (KZ & KN)
    end.
    destruct (Z.eq_dec direct 0) as [E | NE].
    - brF_t B0. clear B0. exact (KZ E _ _).
    -  
      brF_f B0. clear B0. zstep. zstep. exact (KN NE _).
  Qed.

  

  Lemma gzi_p252AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzi_ms (wz GZI_272) sp gp tp t0 t1 t2 p (wz p) (wz (-4)) (wz AddrAUS.d_gzwrite____str__4) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_252 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_252, GZI_272 in *.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gzi_p272AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_620 fc m) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_272 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_272, GZI_620 in *.
     
    zstep. zstep. exact K.
  Qed.

   
  Lemma gzi_epiAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 96) 96 ->
    mem_inv psegsAUS m -> stk psegsAUS m lo (sp - 96) -> lo + 96 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAUS m (sp - 96) (gzi_frame x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26) ->
    (stk psegsAUS m lo sp ->
     evtF psegsAUS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26
                s11 t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAUS))) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_620 fc m).
  Proof.
    intros RNG Q p sp lo m F fc x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI ST LO SPH FR K.
    unfold gzi_ms, GZI_620, gzi_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 96) with (sp + -96) in * by lia.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzInitPfAU.
