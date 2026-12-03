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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPf3AU.
Section Result.
  Context {rc : runConstT}.
  Lemma gzc_p1400AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ret have ao sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (w112 : word)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 160) 8 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 160) [C8 w112] ->
    rw_cells psegsAUS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    - 2 ^ 31 <= ret < 2 ^ 31 -> 0 <= have < 2 ^ 31 ->
    (forall m' : mem,
       munch [(sp - 160, sp - 152)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 160) [C8 (wz ret)] ->
       rw_cells psegsAUS m' (p + 168) [C4 (wz ao)] ->
       (ret = -2 -> evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ret) (wz (-2)) a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9
             (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_1736 fc m')) /\
       (ret <> -2 -> have <> ao -> evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ao) (wz (-2)) a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9
             (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_984 fc m')) /\
       (ret <> -2 -> have = ao -> evtF psegsAUS RNG Q
          (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ao) (wz (-2)) a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9
             (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_1764 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ret) a1 a2 a3 a4 a5 a6 a7 s2 s3 (wz have) s5 s6 s7 s8 s9 (wz (p + 168))
         (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_1400 fc m).
  Proof.
    intros RNG Q p ret have ao sp m F fc w112 ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s6 s7 s8 s9
      t3 t4 t5 t6 RIMG RSL MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP C112 CAO AOR RTR HVR K.
    unfold gzc_any, GZC_1400, GZC_984, GZC_1736, GZC_1764 in *.
    pose proof (munch_refl [(sp - 160, sp - 152)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 160) with (sp + -160) in * by lia.
     
    zstep. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) C112 CAO) as (KE & KL & KD)
    end.
    destruct (Z.eq_dec ret (-2)) as [E | NE].
    - brF_t B0. clear B0. exact (KE E).
    -  
      brF_f B0. clear B0. shz_rd SZ 21. zstep. zstep. if_false. zstep. rewrite (sx32_small ao) by lia. zstep.
      destruct (Z.eq_dec have ao) as [EH | NH].
      +  
        brF_f B0. clear B0. zstep. exact (KD NE EH).
      + brF_t B0. clear B0. exact (KL NE NH).
  Qed.
End Result.
