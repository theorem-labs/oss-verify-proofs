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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzInitPfAU GzInitPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Fields.
  Context {rc : runConstT}.

  Lemma field_112AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (in0 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 48) [C8 in0] -> 0 <= q < 2 ^ 64 ->
    (forall m' : mem,
       munch [(p + 48, p + 56)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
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
    pose proof (munch_refl [(p + 48, p + 56)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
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

  Lemma field_172AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p want direct sp : Z) (m : mem)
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
       munch [(p + 136, p + 144); (p + 40, p + 44)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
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
    pose proof (munch_refl [(p + 136, p + 144); (p + 40, p + 44)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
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

  Lemma field_524AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p want outp sp : Z) (m : mem)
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
       munch [(p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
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
    pose proof (munch_refl [(p + 168, p + 172); (p + 160, p + 168); (p + 8, p + 16)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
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
End Fields.
