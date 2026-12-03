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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA GzCompPf2A GzCompPf3A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

 
Definition gzc_frameL (j0 : list byte) (w8 w16 w24 w32 w40 : word) (j48 : list byte)
    (w56 w64 w72 w80 w88 w96 w104 w112 w120 w128 w136 w144 w152 w160 w168 w176 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40; CB 8 j48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88; C8 w96; C8 w104;
   C8 w112; C8 w120; C8 w128; C8 w136; C8 w144; C8 w152; C8 w160; C8 w168; C8 w176;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section GzCompPf5A.
  Context {rc : runConstT}.

   
  Lemma gzc_p688A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word) (j1 j2 : list byte) (w56 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 288) (gzc_frame56 j1 w56 j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    (forall (m' : mem) (j0 j48 : list byte) (w8 w16 w24 w32 y11 y12 y13 y14 : word),
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 288)
         (gzc_frameL j0 w8 w16 w24 w32 (wz (p + 104)) j48 w56 (wz (shadow_of p + 13)) (wz (shadow_of p + 13))
            (wz (shadow_of p + 7)) (wz (p + 56)) (wz (shadow_of p + 5)) (wz (p + 40)) (wz SHB) (wz (p + 168)) (wz p)
            (wz (shadow_of p + 21)) fl (wz 0) (wz (p + 28)) (wz (shadow_of p + 9)) (wz (p + 76))
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAS m' (p + 168) [C4 (wz ao)] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 (wz ao) y11 y12 y13 y14 (wz SHB) (wz (p + 56)) a7
            (wz (shadow_of p + 1)) (wz (shadow_of p + 3)) (wz (2 ^ 31)) s5 (wz (shadow_of p + 21)) (wz (p + 160))
            (wz (2 ^ 31 - 1)) (wz (p + 8)) fl (wz (p + 168)) t3 t4 t5 t6 F GZC_912 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 p fl a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3 s5
         (wz (shadow_of p + 13)) s11 t3 t4 t5 t6 F GZC_688 fc m).
  Proof.
    intros RNG Q p ao sp m F fc fl j1 j2 w56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAO AOR K.
    unfold gzc_ms1, gzc_any, GZC_688, GZC_912, gzc_frame56, gzc_frameL in *.
    pose proof (munch_refl [(sp - 288, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 168 SV ESV. zstep.
     
    shz_rd SZ 21. zstep. zstep. zstep. zstep. if_false.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. rewrite (sx32_small ao) by lia.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. vsh p 160 SV ESV. zstep. vsh p 8 SV ESV. zstep. vsh p 76 SV ESV. zstep.
     
    zstep. zstep. zstep. vsh p 28 SV ESV.
     
    zstep. zstep. zstep. zstep. zstep.
     
    zstep. vsh p 56 SV ESV. zstep. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CAO].
  Qed.

End GzCompPf5A.
