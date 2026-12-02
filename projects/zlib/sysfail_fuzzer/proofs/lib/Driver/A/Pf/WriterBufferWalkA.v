(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWritePfA GzWritePf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Local Ltac gzw284_t1 SZ size have avail inb a :=
  shz_rd SZ 17; zstep; zstep; if_false; shz_rd SZ 6; zstep; zstep; if_false;
  zstep; shz_rd SZ 5; zstep; zstep; zstep; zstep; zstep; if_false;
  zstep; zstep; rewrite (sx32_small size) by lia; zstep; zstep.

Local Ltac gzw284_have have avail inb a :=
  replace (a + avail - inb) with have by lia.
Local Ltac gzw284_t2 SZ size have len K MU WM MI AL RV ESV CAV CNI CIN CSZ :=
  zstep; rewrite (SysStep.swrap32_small (size - have)) by lia;
  zstep; zstep; rewrite ?(Z.mod_small (size - have)) by lia;
  zstep; zstep;
  let LT := fresh "LT" in let GE := fresh "GE" in let B := fresh "B" in
  destruct (Z_lt_dec len (size - have)) as [LT | GE];
  [ brF_t B; clear B; replace (Z.min len (size - have)) with len in K by lia
  | brF_f B; clear B; zstep; replace (Z.min len (size - have)) with (size - have) in K by lia ];
  (zstep; zstep; rewrite ?(Z.mod_small have) by lia; zstep; zstep; zstep; zstep;
   eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CAV | exact CNI | exact CIN
             | exact CSZ]).

Section WriterBufferWalkA.
  Context {rc : runConstT}.

  Lemma gzw_p284A : forall (RNG : footprint) (Q : machine_state -> Prop)
      (p len size avail nin nin1 inb have sp : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 160) 160 ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 160 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 112) [C8 (wz (shadow_of p + 5))] ->
    rw_cells psegsAS m (sp - 120) [C8 (wz (p + 40))] ->
    rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    rw_cells psegsAS m (p + 136) [C8 (wz nin)] ->
    rw_cells psegsAS m (p + 48) [C8 (wz inb)] ->
    rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    (avail = 0 -> nin1 = inb) -> (avail <> 0 -> nin1 = nin) ->
    have = nin1 + avail - inb -> 0 <= have <= size ->
    0 <= inb < 2 ^ 64 -> 0 <= nin1 -> nin1 + avail < 2 ^ 64 ->
    0 <= len < 2 ^ 31 ->
    (forall (m' : mem) (y13 : word),
       munch [(p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 144) [C4 (wz avail)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz nin1)] ->
       rw_cells psegsAS m' (p + 48) [C8 (wz inb)] ->
       rw_cells psegsAS m' (p + 40) [C4 (wz size)] ->
       evtF psegsAS RNG Q
         (gzw_any (wz GZW_428) sp gp tp t0 t1 t2 (wz (shadow_of p + 17)) (wz p) (wz (inb + have)) s4
            (wz (Z.min len (size - have))) y13 a4 a5 a6 a7 (wz (shadow_of p + 6)) (wz (p + 144)) s4 (wz (p + 136))
            (wz (p + 48)) (wz (p + 16)) (wz (Z.min len (size - have))) (wz (shadow_of p + 18)) (wz (shadow_of p + 2))
            (wz len) t3 t4 t5 t6 F AddrAS.f___asan_memcpy fc m')) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 17)) (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 6))
         (wz (p + 144)) s4 s5 (wz (p + 48)) (wz (p + 16)) (wz (p + 136)) (wz (shadow_of p + 18)) (wz (shadow_of p + 2))
         (wz len) t3 t4 t5 t6 F GZW_284 fc m).
  Proof.
    intros RNG Q p len size avail nin nin1 inb have sp m F fc ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5
      t3 t4 t5 t6 RIMG RSTK MI P0 (AL & SZ & RV) (FP & FPS) SEP C48 C40 CAV AVR CNI CIN CSZ SZR N0 N1 HV HVR IBR NN0 NNH LNR K.
    unfold gzw_any, GZW_284, GZW_428 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in C48, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 160) with (sp + -160) in * by lia. replace (sp - 112) with (sp + -112) in * by lia.
    replace (sp - 120) with (sp + -120) in * by lia.

    shz_rd SZ 18. zstep. zstep. if_false. zstep. rewrite (zx32_smallL avail) by lia. zstep.
    destruct (Z.eq_dec avail 0) as [A0 | A0].
    - pose proof (N0 A0) as E. subst nin1. brF_f B0. clear B0.

      shz_rd SZ 6. zstep. zstep. if_false. shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep.
      gzw284_t1 SZ size have avail inb inb.
      gzw284_have have avail inb inb.
      gzw284_t2 SZ size have len K MU WM MI AL RV ESV CAV CNI CIN CSZ.
    - pose proof (N1 A0) as E. subst nin1. brF_t B0. clear B0.
      gzw284_t1 SZ size have avail inb nin.
      gzw284_have have avail inb nin.
      gzw284_t2 SZ size have len K MU WM MI AL RV ESV CAV CNI CIN CSZ.
  Qed.

End WriterBufferWalkA.
