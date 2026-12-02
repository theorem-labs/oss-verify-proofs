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

 
Definition GZI_108 : Z := (addr! (AddrAS.f_gz_init + 108)).    
Definition GZI_136 : Z := (addr! (AddrAS.f_gz_init + 136)).    
Definition GZI_168 : Z := (addr! (AddrAS.f_gz_init + 168)).    
Definition GZI_232 : Z := (addr! (AddrAS.f_gz_init + 232)).    
Definition GZI_252 : Z := (addr! (AddrAS.f_gz_init + 252)).    
Definition GZI_256 : Z := (addr! (AddrAS.f_gz_init + 256)).    
Definition GZI_316 : Z := (addr! (AddrAS.f_gz_init + 316)).    
Definition GZI_332 : Z := (addr! (AddrAS.f_gz_init + 332)).    
Definition GZI_380 : Z := (addr! (AddrAS.f_gz_init + 380)).    
Definition GZI_456 : Z := (addr! (AddrAS.f_gz_init + 456)).    
Definition GZI_476 : Z := (addr! (AddrAS.f_gz_init + 476)).    
Definition GZI_492 : Z := (addr! (AddrAS.f_gz_init + 492)).    
Definition GZI_504 : Z := (addr! (AddrAS.f_gz_init + 504)).    
Definition GZI_520 : Z := (addr! (AddrAS.f_gz_init + 520)).    
Definition GZI_532 : Z := (addr! (AddrAS.f_gz_init + 532)).    

 
Definition gzi_frame (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 8 j; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].



Definition gzi_ms (ra : word) (sp : Z) (gp tp t0 t1 t2 : word) (p : Z)
    (a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word) (F : bvmap 5 word) (pc : Z)
    (fc : bv 32) (m : mem) : machine_state :=
  MS (mkR ra (wz (sp - 112)) gp tp t0 t1 t2 (wz p) (wz (p + 44)) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 (wz SHB)
          (wz (shadow_of p + 5)) s9 s10 s11 t3 t4 t5 t6)
     F (wz pc) fc None m (seg_rom psegsAS).

 
#[local] Abbreviation M64 := (ltac:(let v := eval vm_compute in (2 ^ 64) in exact v)) (only parsing).
Lemma shl33_shr32 : forall w, 0 <= w < 2 ^ 31 -> Z.shiftr (Z.shiftl w 33 mod M64) 32 = 2 * w.
Proof.
  intros w H. rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite Z.mod_small by lia. Z.div_mod_to_equations. lia.
Qed.

Section GzInitPfA.
  Context {rc : runConstT}.

  

  Lemma gzi_headA : forall (RNG : footprint) (Q : machine_state -> Prop) (p want sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
    mem_inv psegsAS m -> stk psegsAS m lo sp ->
    lo + 112 <= sp -> sp mod 16 = 0 -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 112 ->
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 112) 112 ->
    0 < p -> rw_cells psegsAS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    shbase_ok psegsAS m -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 112 \/ sp <= p) ->
    (forall (m' : mem) (j : list byte) (y11 : word),
       munch [(sp - 112, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> stk psegsAS m' lo (sp - 112) ->
       rw_cells psegsAS m' (sp - 112) (gzi_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzi_ms (wz GZI_108) sp x3 x4 x5 x6 x7 p (wz (2 * want)) y11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
            x25 x26 x27 x28 x29 x30 x31 F AddrAS.f_tramp_malloc fc m')) ->
    evtF psegsAS RNG Q (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz p) x11 x12
                                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                           F (wz AddrAS.f_gz_init) fc None m (seg_rom psegsAS)).
  Proof.
    intros RNG Q p want sp lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
      x25 x26 x27 x28 x29 x30 x31 MI ST LO SP16 SPH SPL RIMG RSTK P0 CWT WTR (GOT & SHV) (AL & SZ & RV) (FP & FPS) SEP
      K.
    unfold A_SHGOT, A_SHVAR in GOT, SHV.
    unfold gzi_ms, GZI_108, gzi_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    pose proof (munch_refl [(sp - 112, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 112) P0 RV SPL) as SV1.
    unfold HIGHMEM_LO in SPL.
    unfold shadow_of in K.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. carve_frame 112%nat ST.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    vsh p 44 SV ESV. shz_rd SZ 5.
     
    zstep. zstep. if_false. zstep. rewrite (sx32_small want) by lia. zstep. zstep.
    rewrite (shl33_shr32 want) by lia. zstep.
    replace (sp + -112) with (sp - 112) in * by lia.
    eapply K; [exact MU | exact WM | exact MI | exact ST | exact FR].
  Qed.

  

  Lemma gzi_p108A : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (in0 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 48) [C8 in0] -> 0 <= q < 2 ^ 64 ->
    (forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 48) [C8 (wz q)] ->
       (q = 0 -> evtF psegsAS RNG Q
          (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 (wz (p + 48)) s4 s5 s6 s9
             (wz (shadow_of p + 6)) s11 t3 t4 t5 t6 F GZI_232 fc m')) /\
       (q <> 0 -> evtF psegsAS RNG Q
          (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 (wz (p + 48)) s4 s5 s6 s9
             (wz (shadow_of p + 6)) s11 t3 t4 t5 t6 F GZI_136 fc m'))) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_108 fc m).
  Proof.
    intros RNG Q p q sp m F fc in0 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CIN QR K.
    unfold gzi_ms, GZI_108, GZI_136, GZI_232 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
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

   
  Lemma gzi_p136A : forall (RNG : footprint) (Q : machine_state -> Prop) (p direct sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 64) [C4 (wz direct)] -> 0 <= direct < 2 ^ 31 ->
    (direct = 0 -> forall y10 : word, evtF psegsAS RNG Q
       (gzi_ms ra sp gp tp t0 t1 t2 p y10 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 64)) (wz (p + 136)) s6 s9 s10
          (wz (shadow_of p + 8)) t3 t4 t5 t6 F GZI_316 fc m)) ->
    (direct <> 0 -> forall y10 : word, evtF psegsAS RNG Q
       (gzi_ms ra sp gp tp t0 t1 t2 p y10 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 64)) (wz (p + 136)) s6 s9 s10
          (wz (shadow_of p + 8)) t3 t4 t5 t6 F GZI_168 fc m)) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_136 fc m).
  Proof.
    intros RNG Q p direct sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CDI DIR K0 K1.
    unfold gzi_ms, GZI_136, GZI_168, GZI_316 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 64 SV ESV. shz_rd SZ 8. zstep. zstep. if_false.
    zstep. rewrite (sx32_small direct) by lia. zstep. zstep.
    destruct (Z.eq_dec direct 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _).
    - brF_f B0. clear B0. exact (K1 NE _).
  Qed.

   
  Lemma gzi_p168A : forall (RNG : footprint) (Q : machine_state -> Prop) (p want sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ni0 sz0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    rw_cells psegsAS m (p + 40) [C4 sz0] ->
    (forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 136) [C8 (wz 0)] ->
       rw_cells psegsAS m' (p + 44) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 40) [C4 (wz want)] ->
       evtF psegsAS RNG Q
         (gzi_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (p + 40)) (wz want) a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 136)) s6 s9
            s10 s11 t3 t4 t5 t6 F GZI_256 fc m')) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 136)) s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_168 fc m).
  Proof.
    intros RNG Q p want sp m F fc ni0 sz0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CNI CWT WTR CSZ K.
    unfold gzi_ms, GZI_168, GZI_256 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 5. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5.
    zstep. zstep. rewrite (sx32_small want) by lia. zstep. if_false.
     
    zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CNI | exact CWT | exact CSZ].
  Qed.

  

  Lemma gzi_p232A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzi_ms (wz GZI_252) sp gp tp t0 t1 t2 p (wz p) (wz (-4)) (wz AddrAS.d_gzwrite____str__4) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 F AddrAS.f_gz_error fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_232 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_232, GZI_252 in *.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gzi_p252A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz (-1)) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_256 fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_252 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_252, GZI_256 in *.
    zstep. exact K.
  Qed.

   
  Lemma gzi_epiA : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp lo : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 112) 112 ->
    mem_inv psegsAS m -> stk psegsAS m lo (sp - 112) -> lo + 112 <= sp -> sp <= 2 ^ 47 ->
    rw_cells psegsAS m (sp - 112) (gzi_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    (stk psegsAS m lo sp ->
     evtF psegsAS RNG Q
       (MS (mkR x1 (wz sp) gp tp t0 t1 t2 x8 x9 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 x24 x25 x26
                x27 t3 t4 t5 t6)
           F (ret_pc x1) fc None m (seg_rom psegsAS))) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_256 fc m).
  Proof.
    intros RNG Q p sp lo m F fc j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI ST LO SPH FR K.
    unfold gzi_ms, GZI_256, gzi_frame in *.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    replace (sp - 112) with (sp + -112) in * by lia.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. release_frame FR ST sp. zstep.
    exact (K ST).
  Qed.

End GzInitPfA.
