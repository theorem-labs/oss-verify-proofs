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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzInitPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzInitPf2A.
  Context {rc : runConstT}.

   
  Lemma gzi_p316A : forall (RNG : footprint) (Q : machine_state -> Prop) (p want sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    evtF psegsAS RNG Q
      (gzi_ms (wz GZI_332) sp gp tp t0 t1 t2 p (wz want) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F AddrAS.f_tramp_malloc fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_316 fc m).
  Proof.
    intros RNG Q p want sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CWT WTR K.
    unfold gzi_ms, GZI_316, GZI_332 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 5. zstep. zstep. if_false. zstep. rewrite (zx32_smallL want) by lia. zstep.
    exact K.
  Qed.

  

  Lemma gzi_p332A : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (out0 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 56) [C8 out0] -> 0 <= q < 2 ^ 64 ->
    (forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 56) [C8 (wz q)] ->
       (q = 0 -> evtF psegsAS RNG Q
          (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 56)) s3 s4 s5 s6
             (wz (shadow_of p + 7)) s10 s11 t3 t4 t5 t6 F GZI_504 fc m')) /\
       (q <> 0 -> evtF psegsAS RNG Q
          (gzi_ms (wz GZI_380) sp gp tp t0 t1 t2 p (wz (p + 200)) (wz 0) (wz 24) a3 a4 a5 a6 a7 (wz (p + 56)) s3 s4
             s5 (wz (p + 96)) (wz (shadow_of p + 7)) s10 s11 t3 t4 t5 t6 F AddrAS.f___asan_memset fc m'))) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_332 fc m).
  Proof.
    intros RNG Q p q sp m F fc out0 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) COUT QR K.
    unfold gzi_ms, GZI_332, GZI_380, GZI_504 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) COUT) as (K0 & K1)
    end.
    destruct (Z.eq_dec q 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E).
    -  
      brF_f B0. clear B0. zstep. zstep. zstep. zstep. zstep. exact (K1 NE).
  Qed.

  

  Lemma gzi_p380A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (lvw stw : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 96) [C4 lvw] ->
    rw_cells psegsAS m (p + 100) [C4 stw] ->
    evtF psegsAS RNG Q
      (gzi_ms (wz GZI_456) sp gp tp t0 t1 t2 p (wz (p + 136)) (sx32 lvw) (wz 8) (wz 31) (wz 8) (sx32 stw)
         (wz AddrAS.d_gzwrite____str__5) (wz 112) s2 s3 s4 (wz (p + 136)) (wz (p + 96)) s9 s10 s11 t3 t4 t5 t6
         F AddrAS.f_deflateInit2_ fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 136)) (wz (p + 96)) s9 s10 s11
         t3 t4 t5 t6 F GZI_380 fc m).
  Proof.
    intros RNG Q p sp m F fc lvw stw ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CLV CST K.
    unfold gzi_ms, GZI_380, GZI_456 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. vsh p 96 SV ESV. shz_rd SZ 12. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 100 SV ESV. shz_rd SZ 12. zstep. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzi_p456A : forall (RNG : footprint) (Q : machine_state -> Prop) (p r outp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 56) [C8 (wz outp)] ->
    - 2 ^ 31 <= r < 2 ^ 31 ->
    (r = 0 -> evtF psegsAS RNG Q
       (gzi_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (p + 56)) s3 s4 s5 s6 (wz (shadow_of p + 7))
          s10 s11 t3 t4 t5 t6 F GZI_532 fc m)) ->
    (r <> 0 -> evtF psegsAS RNG Q
       (gzi_ms (wz GZI_476) sp gp tp t0 t1 t2 p (wz outp) a1 a2 a3 a4 a5 a6 a7 (wz (p + 56)) s3 s4 s5 s6
          (wz (shadow_of p + 7)) s10 s11 t3 t4 t5 t6 F AddrAS.f___interceptor_trampoline_free fc m)) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (p + 56)) s3 s4 s5 s6 (wz (shadow_of p + 7))
         s10 s11 t3 t4 t5 t6 F GZI_456 fc m).
  Proof.
    intros RNG Q p r outp sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) COUT RR K0 K1.
    unfold gzi_ms, GZI_456, GZI_476, GZI_532 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep.
    destruct (Z.eq_dec r 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E).
    -  
      brF_f B0. clear B0. shz_rd SZ 7. zstep. zstep. if_false. zstep. zstep. exact (K1 NE).
  Qed.

  

  Lemma gzi_p476A : forall (RNG : footprint) (Q : machine_state -> Prop) (p inp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 48) [C8 (wz inp)] ->
    evtF psegsAS RNG Q
      (gzi_ms (wz GZI_492) sp gp tp t0 t1 t2 p (wz inp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9
         (wz (shadow_of p + 6)) s11 t3 t4 t5 t6 F AddrAS.f___interceptor_trampoline_free fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 (wz (shadow_of p + 6)) s11
         t3 t4 t5 t6 F GZI_476 fc m).
  Proof.
    intros RNG Q p inp sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CIN K.
    unfold gzi_ms, GZI_476, GZI_492 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep.
    exact K.
  Qed.

  Lemma gzi_p504A : forall (RNG : footprint) (Q : machine_state -> Prop) (p inp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 48) [C8 (wz inp)] ->
    evtF psegsAS RNG Q
      (gzi_ms (wz GZI_520) sp gp tp t0 t1 t2 p (wz inp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9
         (wz (shadow_of p + 6)) s11 t3 t4 t5 t6 F AddrAS.f___interceptor_trampoline_free fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 (wz (shadow_of p + 6)) s11
         t3 t4 t5 t6 F GZI_504 fc m).
  Proof.
    intros RNG Q p inp sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CIN K.
    unfold gzi_ms, GZI_504, GZI_520 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzi_p492A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzi_ms (wz GZI_252) sp gp tp t0 t1 t2 p (wz p) (wz (-4)) (wz AddrAS.d_gzwrite____str__4) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 F AddrAS.f_gz_error fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_492 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_492, GZI_252 in *.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma gzi_p520A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzi_ms (wz GZI_252) sp gp tp t0 t1 t2 p (wz p) (wz (-4)) (wz AddrAS.d_gzwrite____str__4) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 F AddrAS.f_gz_error fc m) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GZI_520 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_520, GZI_252 in *.
    zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzi_p532A : forall (RNG : footprint) (Q : machine_state -> Prop) (p want outp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ni0 sz0 ao0 no0 nx0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 64) [C4 (wz 0)] ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    rw_cells psegsAS m (p + 40) [C4 sz0] ->
    rw_cells psegsAS m (p + 168) [C4 ao0] ->
    rw_cells psegsAS m (p + 56) [C8 (wz outp)] ->
    rw_cells psegsAS m (p + 160) [C8 no0] ->
    rw_cells psegsAS m (p + 8) [C8 nx0] ->
    (forall (m' : mem) (y11 y13 : word),
       munch [(p, p + 248)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 64) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz 0)] ->
       rw_cells psegsAS m' (p + 44) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 40) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 168) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 56) [C8 (wz outp)] ->
       rw_cells psegsAS m' (p + 160) [C8 (wz outp)] ->
       rw_cells psegsAS m' (p + 8) [C8 (wz outp)] ->
       evtF psegsAS RNG Q
         (gzi_ms ra sp gp tp t0 t1 t2 p (wz 0) y11 (wz outp) y13 a4 a5 a6 a7 s2 s3 (wz (p + 64)) (wz (p + 136)) s6
            (wz (shadow_of p + 7)) s10 (wz (shadow_of p + 8)) t3 t4 t5 t6 F GZI_256 fc m')) ->
    evtF psegsAS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 64)) (wz (p + 136)) s6
         (wz (shadow_of p + 7)) s10 (wz (shadow_of p + 8)) t3 t4 t5 t6 F GZI_532 fc m).
  Proof.
    intros RNG Q p want outp sp m F fc ni0 sz0 ao0 no0 nx0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s10
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CDI CNI CWT WTR CSZ CAO COUT CNO CNX K.
    unfold gzi_ms, GZI_532, GZI_256 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 8. zstep. zstep. if_false. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 5. zstep. zstep. rewrite ?(sx32_small 0) by lia. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. rewrite (sx32_small want) by lia.
    zstep. if_false. zstep. zstep. if_true.
     
    zstep. zstep. zstep. vsh p 168 SV ESV. shz_rd SZ 21. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 7. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 160 SV ESV. shz_rd SZ 20. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep. vsh p 8 SV ESV. shz_rd SZ 1. zstep. zstep. if_false.
     
    zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CDI | exact CNI | exact CWT
              | exact CSZ | exact CAO | exact COUT | exact CNO | exact CNX].
  Qed.

End GzInitPf2A.
