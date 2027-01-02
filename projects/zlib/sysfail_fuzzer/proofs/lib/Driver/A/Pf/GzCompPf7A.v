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

Definition GZC_288 : Z := (addr! (AddrAS.f_gz_comp + 288)).     
Definition GZC_1000 : Z := (addr! (AddrAS.f_gz_comp + 1000)).   

 
Definition gzc_frameD (j1 : list byte) (w128 : word) (j2 : list byte) (w160 w168 w176 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 128 j1; C8 w128; CB 24 j2; C8 w160; C8 w168; C8 w176;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section GzCompPf7A.
  Context {rc : runConstT}.

  

  Lemma gzc_p192A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ea sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 288) (gzc_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    0 <= ea < 2 ^ 47 ->
    (forall (m' : mem) (j1 j2 : list byte),
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 288)
         (gzc_frameD j1 (wz p) j2 (wz (Z.land (p + 76) 7 + 3)) (wz (Z.land ea 7 + 3)) (wz (Z.land (p + 144) 7 + 3))
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) (wz (Z.land (p + 76) 7 + 3)) (wz SHB)
            a2 a3 a4 a5 a6 a7 (wz ea) (wz (p + 144)) (wz (p + 76)) (wz (p + 28)) (wz (shadow_of p + 3))
            (wz (shadow_of ea)) (wz (2 ^ 31 - 1)) (wz (Z.land (p + 28) 7 + 3)) (wz (shadow_of p + 9))
            (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZC_288 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz (p + 136)) p fl (wz ea) a1 a2 a3 a4 a5 a6 a7 s2
         (wz (p + 144)) s5 (wz (2 ^ 31 - 1)) s11 t3 t4 t5 t6 F GZC_192 fc m).
  Proof.
    intros RNG Q p ea sp m F fc fl j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s5 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR EAR K.
    unfold gzc_ms1, gzc_any, GZC_192, GZC_288, gzc_frame, gzc_frameD in *.
    pose proof (munch_refl [(sp - 288, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. vsh p 76 SV ESV. zstep. zstep. zstep. vsh p 28 SV ESV.
    zstep. zstep. vsh p 136 SV ESV.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR].
  Qed.

  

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
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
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
    pose proof (munch_refl [(sp - 288, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    unfold shadow_of in K.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 176) with (sp + -176) in * by lia.
    replace (sp - 240) with (sp + -240) in * by lia.
     
    destruct HC as [[jb ->] | [w ->]].
    - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact C48].
    - zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      eapply K; [exact MU | exact WM | exact MI | exact C48].
  Qed.

End GzCompPf7A.
