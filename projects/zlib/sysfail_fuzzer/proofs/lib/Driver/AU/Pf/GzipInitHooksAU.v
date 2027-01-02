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

  Lemma field_296_partsAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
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
       munch [(p + 56, p + 64)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 56) [C8 (wz q)] ->
       evtF psegsAUS RNG Q
         (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 136)) (wz (p + 56)) s8 s9
            (wz (shadow_of p + 7)) s11 t3 t4 t5 t6 F GZI_676 fc m')) ->
    (q <> 0 -> forall m5 : mem,
       munch [(p + 56, p + 64)] m m5 -> wmono psegsAUS m m5 -> mem_inv psegsAUS m5 -> gz_blkA m5 p ->
       rw_cells psegsAUS m5 (p + 56) [C8 (wz q)] ->
       forall m' : mem,
       munch [(p + 200, p + 224)] m5 m' -> wmono psegsAUS m5 m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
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
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false. zstep. zstep.
    destruct (Z.eq_dec q 0) as [E | NE].
    - brF_t B0. clear B0.
      eapply (K0 E); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact COUT].
    - brF_f B0. clear B0.
      lazymatch type of MU with munch _ _ ?m5 =>
        specialize (K1 NE m5 MU WM MI ltac:(gz_blk_close AL SZ RV ESV) COUT);
        clear MU WM; pose proof (munch_refl [(p + 200, p + 224)] m5) as MU;
        pose proof (wmono_refl psegsAUS m5) as WM
      end.
       
      zstep. zstep. zstep. vsh p 200 SV ESV. shz_rd SZ 25. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. vsh p 208 SV ESV. shz_rd SZ 26. zstep. zstep. if_false. zstep.
      zstep. zstep. zstep. vsh p 216 SV ESV. shz_rd SZ 27. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. vsh p 96 SV ESV. shz_rd SZ 12. zstep. zstep. if_false.
       
      zstep. zstep. zstep. vsh p 100 SV ESV. shz_rd SZ 12. zstep. zstep. zstep. if_false. zstep.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K1; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact COUT | exact CZ0
                      | exact CZ1 | exact CZ2 | exact CLV | exact CST].
  Qed.

  Lemma field_296_nullAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p q sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (out0 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 56) [C8 out0] -> 0 <= q < 2 ^ 64 ->
    q = 0 ->
    (forall m' : mem,
       munch [(p + 56, p + 64)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 56) [C8 (wz q)] ->
       evtF psegsAUS RNG Q
         (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 136)) (wz (p + 56)) s8 s9
            (wz (shadow_of p + 7)) s11 t3 t4 t5 t6 F GZI_676 fc m')) ->
    evtF psegsAUS RNG Q
      (gzi_ms ra sp gp tp t0 t1 t2 p (wz q) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz (p + 136)) s5 s8 s9 s10 s11 t3 t4 t5 t6
         F GZI_296 fc m).
  Proof.
    intros RNG Q p q sp m F fc out0 ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) COUT QR EQ K0.
    unfold gzi_ms, GZI_296, GZI_476, GZI_676 in *.
    pose proof (munch_refl [(p + 56, p + 64)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    zstep. zstep. zstep. vsh p 56 SV ESV. shz_rd SZ 7. zstep. zstep. if_false. zstep. zstep.
    brF_t B0. clear B0.
    eapply K0; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact COUT].
  Qed.
End Fields.
