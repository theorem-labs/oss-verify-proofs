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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzInitPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Gz_initWalkSA.
  Context {rc : runConstT}.

  

  Lemma gziA_p108n : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (in0 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 48) [C8 in0] -> 0 <= q < 2 ^ 64 ->
    (forall m' : mem,
       munch [(p + 48, p + 56)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 48) [C8 (wz q)] ->
       (q = 0 -> evtF psegsAS RNG Q
          (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 (wz (p + 48)) s4 s5 s6 s9
             (wz (shadow_of p + 6)) s11 t3 t4 t5 t6 F GzInitPfA.GZI_232 fc m')) /\
       (q <> 0 -> evtF psegsAS RNG Q
          (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 (wz (p + 48)) s4 s5 s6 s9
             (wz (shadow_of p + 6)) s11 t3 t4 t5 t6 F GzInitPfA.GZI_136 fc m'))) ->
    evtF psegsAS RNG Q
      (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GzInitPfA.GZI_108 fc m).
  Proof.
    intros RNG Q p q sp m F fc in0 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CIN QR K.
    unfold GzInitPfA.gzi_ms, GzInitPfA.GZI_108, GzInitPfA.GZI_136, GzInitPfA.GZI_232 in *.
    pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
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

  

  Lemma gziA_p168n : forall (RNG : footprint) (Q : machine_state -> Prop) (p want sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ni0 sz0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    rw_cells psegsAS m (p + 40) [C4 sz0] ->
    (forall m' : mem,
       munch [(p + 136, p + 144); (p + 40, p + 44)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 136) [C8 (wz 0)] ->
       rw_cells psegsAS m' (p + 44) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 40) [C4 (wz want)] ->
       evtF psegsAS RNG Q
         (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (p + 40)) (wz want) a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 136))
            s6 s9 s10 s11 t3 t4 t5 t6 F GzInitPfA.GZI_256 fc m')) ->
    evtF psegsAS RNG Q
      (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 136)) s6 s9 s10 s11 t3 t4 t5 t6
         F GzInitPfA.GZI_168 fc m).
  Proof.
    intros RNG Q p want sp m F fc ni0 sz0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CNI CWT WTR CSZ K.
    unfold GzInitPfA.gzi_ms, GzInitPfA.GZI_168, GzInitPfA.GZI_256 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 40, p + 44)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep.
    

    shz_rd SZ 5. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 40 SV ESV. shz_rd SZ 5.
    zstep. zstep. rewrite (sx32_small want) by lia. zstep. if_false.
     
    zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CNI | exact CWT | exact CSZ].
  Qed.

  

  Lemma gziA_p332n : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (out0 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 56) [C8 out0] -> 0 <= q < 2 ^ 64 ->
    (forall m' : mem,
       munch [(p + 56, p + 64)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 56) [C8 (wz q)] ->
       (q = 0 -> evtF psegsAS RNG Q
          (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 56)) s3 s4 s5 s6
             (wz (shadow_of p + 7)) s10 s11 t3 t4 t5 t6 F GzInitPfA.GZI_504 fc m')) /\
       (q <> 0 -> evtF psegsAS RNG Q
          (GzInitPfA.gzi_ms (wz GzInitPfA.GZI_380) sp gp tp t0 t1 t2 p (wz (p + 200)) (wz 0) (wz 24) a3 a4 a5 a6 a7
             (wz (p + 56)) s3 s4 s5 (wz (p + 96)) (wz (shadow_of p + 7)) s10 s11 t3 t4 t5 t6 F
             AddrAS.f___asan_memset fc m'))) ->
    evtF psegsAS RNG Q
      (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
         F GzInitPfA.GZI_332 fc m).
  Proof.
    intros RNG Q p q sp m F fc out0 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) COUT QR K.
    unfold GzInitPfA.gzi_ms, GzInitPfA.GZI_332, GzInitPfA.GZI_380, GzInitPfA.GZI_504 in *.
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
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

  

  Lemma gziA_p532n : forall (RNG : footprint) (Q : machine_state -> Prop) (p want outp sp : Z) (m : mem)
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
       munch [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)] m m' ->
       wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 64) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz 0)] ->
       rw_cells psegsAS m' (p + 44) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 40) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 168) [C4 (wz want)] ->
       rw_cells psegsAS m' (p + 56) [C8 (wz outp)] ->
       rw_cells psegsAS m' (p + 160) [C8 (wz outp)] ->
       rw_cells psegsAS m' (p + 8) [C8 (wz outp)] ->
       evtF psegsAS RNG Q
         (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p (wz 0) y11 (wz outp) y13 a4 a5 a6 a7 s2 s3 (wz (p + 64))
            (wz (p + 136)) s6 (wz (shadow_of p + 7)) s10 (wz (shadow_of p + 8)) t3 t4 t5 t6 F GzInitPfA.GZI_256 fc m')) ->
    evtF psegsAS RNG Q
      (GzInitPfA.gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 64)) (wz (p + 136)) s6
         (wz (shadow_of p + 7)) s10 (wz (shadow_of p + 8)) t3 t4 t5 t6 F GzInitPfA.GZI_532 fc m).
  Proof.
    intros RNG Q p want outp sp m F fc ni0 sz0 ao0 no0 nx0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s6 s10
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CDI CNI CWT WTR CSZ CAO COUT CNO CNX K.
    unfold GzInitPfA.gzi_ms, GzInitPfA.GZI_532, GzInitPfA.GZI_256 in *.
    pose proof (munch_refl [(p + 136, p + 144); (p + 40, p + 44); (p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)]
                  m) as MU.
    pose proof (wmono_refl psegsAS m) as WM.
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
End Gz_initWalkSA.
