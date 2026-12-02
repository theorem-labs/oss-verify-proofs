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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A GzCompPf3A GzCompPf6A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPf7A.
Section Result.
  Context {rc : runConstT}.
  Lemma gzc_p972A : forall (RNG : footprint) (Q : machine_state -> Prop) (ea sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (c48 : cell)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m ->
    rw_cells psegsAS m (sp - 176) [C8 (wz SHB)] ->
    ((exists jb : list byte, c48 = CB 8 jb) \/ (exists w : word, c48 = C8 w)) ->
    rw_cells psegsAS m (sp - 240) [c48] ->
    0 <= ea < 2 ^ 47 ->
    (forall m' : mem,
       munch [(sp - 240, sp - 232)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
       rw_cells psegsAS m' (sp - 240) [C8 (wz (Z.land ea 7 + 3))] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz (Z.land ea 7 + 3)) (wz SHB) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
            (wz (shadow_of ea)) (wz ea) t3 t4 t5 t6 F GZC_1000 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 (wz ea) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_972 fc m).
  Proof.
    intros RNG Q ea sp m F fc c48 ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSTK MI C112 HC C48 EAR K.
    unfold gzc_any, GZC_972, GZC_1000 in *.
    pose proof (munch_refl [(sp - 240, sp - 232)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold shadow_of in K.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 176) with (sp + -176) in * by lia.
    replace (sp - 240) with (sp + -240) in * by lia.
     
    destruct HC as [[jb ->] | [w ->]].
    - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact C48].
    - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact C48].
  Qed.
End Result.
