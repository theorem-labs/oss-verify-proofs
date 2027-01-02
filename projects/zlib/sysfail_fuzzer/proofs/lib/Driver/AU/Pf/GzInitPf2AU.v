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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzInitPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzInitPf2AU.
  Context {rc : runConstT}.

   
  Lemma gzi_p280AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p want sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 44) [C4 (wz want)] -> 0 <= want < 2 ^ 31 ->
    evtF psegsAUS RNG Q
      (gzi_ms (wz GZI_296) sp gp tp t0 t1 t2 p (wz want) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F AddrAUS.f_tramp_malloc fc m) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_280 fc m).
  Proof.
    intros RNG Q p want sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CWT WTR K.
    unfold gzi_ms, GZI_280, GZI_296 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 5. zstep. zstep. if_false. zstep. rewrite (zx32_smallL want) by lia. zstep.
    exact K.
  Qed.

  

  Lemma gzi_p296AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (out0 z0 z1 z2 lvw stw : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 56) [C8 out0] -> 0 <= q < 2 ^ 64 ->
    rw_cells psegsAUS m (p + 200) [C8 z0] ->
    rw_cells psegsAUS m (p + 208) [C8 z1] ->
    rw_cells psegsAUS m (p + 216) [C8 z2] ->
    rw_cells psegsAUS m (p + 96) [C4 lvw] ->
    rw_cells psegsAUS m (p + 100) [C4 stw] ->
    (q = 0 -> forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 56) [C8 (wz q)] ->
       evtF psegsAUS RNG Q
         (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 136)) (wz (p + 56)) s8 s9
            (wz (shadow_of p + 7)) s11 t3 t4 t5 t6 F GZI_676 fc m')) ->
    (q <> 0 -> forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 56) [C8 (wz q)] ->
       rw_cells psegsAUS m' (p + 200) [C8 (wz 0)] ->
       rw_cells psegsAUS m' (p + 208) [C8 (wz 0)] ->
       rw_cells psegsAUS m' (p + 216) [C8 (wz 0)] ->
       rw_cells psegsAUS m' (p + 96) [C4 lvw] ->
       rw_cells psegsAUS m' (p + 100) [C4 stw] ->
       evtF psegsAUS RNG Q
         (gzi_ms (wz GZI_476) sp gp tp t0 t1 t2 p (wz (p + 136)) (sx32 lvw) (wz 8) (wz 31) (wz 8) (sx32 stw)
            (wz AddrAUS.d_gzwrite____str__5) (wz 112) s2 s3 (wz (p + 136)) (wz (p + 56)) s8 s9
            (wz (shadow_of p + 7)) s11 t3 t4 t5 t6 F AddrAUS.f_deflateInit2_ fc m')) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 136)) s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_296 fc m).
  Proof.
    intros RNG Q p q sp m F fc out0 z0 z1 z2 lvw stw ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) COUT QR CZ0 CZ1 CZ2 CLV CST K0 K1.
    unfold gzi_ms, GZI_296, GZI_476, GZI_676 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false. zstep. zstep.
    destruct (Z.eq_dec q 0) as [E | NE].
    - brF_t B0. clear B0.
      eapply (K0 E); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact COUT].
    - brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 200 SV ESV. shz_rd SZ 25. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. vsh p 208 SV ESV. shz_rd SZ 26. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. vsh p 216 SV ESV. shz_rd SZ 27. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. vsh p 96 SV ESV. shz_rd SZ 12. zstep. zstep. if_false.
       
      zstep. zstep. zstep. vsh p 100 SV ESV. shz_rd SZ 12. zstep. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply (K1 NE); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact COUT | exact CZ0
                      | exact CZ1 | exact CZ2 | exact CLV | exact CST].
  Qed.

  

  Lemma gzi_p476AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p r outp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s8 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 56) [C8 (wz outp)] ->
    - 2 ^ 31 <= r < 2 ^ 31 ->
    (r = 0 -> evtF psegsAUS RNG Q
       (gzi_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 56)) s8 s9
          (wz (shadow_of p + 7)) s11 t3 t4 t5 t6 F GZI_172 fc m)) ->
    (r <> 0 -> evtF psegsAUS RNG Q
       (gzi_ms (wz GZI_496) sp gp tp t0 t1 t2 p (wz outp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 56)) s8 s9
          (wz (shadow_of p + 7)) s11 t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_free fc m)) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (p + 56)) s8 s9
         (wz (shadow_of p + 7)) s11 t3 t4 t5 t6 F GZI_476 fc m).
  Proof.
    intros RNG Q p r outp sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s8 s9 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) COUT RR K0 K1.
    unfold gzi_ms, GZI_476, GZI_496, GZI_172 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep.
    destruct (Z.eq_dec r 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E).
    -  
      brF_f B0. clear B0. shz_rd SZ 7. zstep. zstep. if_false. zstep. zstep. exact (K1 NE).
  Qed.

  

  Lemma gzi_p496AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p inp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inp)] ->
    evtF psegsAUS RNG Q
      (gzi_ms (wz GZI_512) sp gp tp t0 t1 t2 p (wz inp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8
         (wz (shadow_of p + 6)) s10 s11 t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_free fc m) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 (wz (shadow_of p + 6)) s10 s11
         t3 t4 t5 t6 F GZI_496 fc m).
  Proof.
    intros RNG Q p inp sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CIN K.
    unfold gzi_ms, GZI_496, GZI_512 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep.
    exact K.
  Qed.

  Lemma gzi_p676AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p inp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inp)] ->
    evtF psegsAUS RNG Q
      (gzi_ms (wz GZI_692) sp gp tp t0 t1 t2 p (wz inp) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8
         (wz (shadow_of p + 6)) s10 s11 t3 t4 t5 t6 F AddrAUS.f___interceptor_trampoline_free fc m) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 (wz (shadow_of p + 6)) s10 s11
         t3 t4 t5 t6 F GZI_676 fc m).
  Proof.
    intros RNG Q p inp sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CIN K.
    unfold gzi_ms, GZI_676, GZI_692 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzi_p512AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzi_ms (wz GZI_272) sp gp tp t0 t1 t2 p (wz p) (wz (-4)) (wz AddrAUS.d_gzwrite____str__4) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_512 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_512, GZI_272 in *.
     
    zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  Lemma gzi_p692AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    evtF psegsAUS RNG Q
      (gzi_ms (wz GZI_272) sp gp tp t0 t1 t2 p (wz p) (wz (-4)) (wz AddrAUS.d_gzwrite____str__4) a3 a4 a5 a6 a7 s2 s3
         s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_error fc m) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_692 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 RIMG K.
    unfold gzi_ms, GZI_692, GZI_272 in *.
    zstep. zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzi_p524AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p want outp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (ao0 no0 nx0 : word)
      (ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 168) [C4 ao0] ->
    rw_cells psegsAUS m (p + 56) [C8 (wz outp)] ->
    rw_cells psegsAUS m (p + 160) [C8 no0] ->
    rw_cells psegsAUS m (p + 8) [C8 nx0] ->
    (forall m' : mem,
       munch [(p, p + 248)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 168) [C4 (wz want)] ->
       rw_cells psegsAUS m' (p + 56) [C8 (wz outp)] ->
       rw_cells psegsAUS m' (p + 160) [C8 (wz outp)] ->
       rw_cells psegsAUS m' (p + 8) [C8 (wz outp)] ->
       evtF psegsAUS RNG Q
         (gzi_ms ra sp gp tp t0 t1 t2 p (wz 0) (wz (p + 8)) (wz outp) a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11
            t3 t4 t5 t6 F GZI_620 fc m')) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p a0 (wz want) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_524 fc m).
  Proof.
    intros RNG Q p want outp sp m F fc ao0 no0 nx0 ra gp tp t0 t1 t2 a0 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAO COUT CNO CNX K.
    unfold gzi_ms, GZI_524, GZI_620 in *.
    pose proof (munch_refl [(p, p + 248)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 168 SV ESV. shz_rd SZ 21. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false.
     
    zstep. zstep. zstep. vsh p 160 SV ESV. shz_rd SZ 20. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep. vsh p 8 SV ESV. shz_rd SZ 1. zstep. zstep. if_false. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CAO | exact COUT | exact CNO
              | exact CNX].
  Qed.

End GzInitPf2AU.
