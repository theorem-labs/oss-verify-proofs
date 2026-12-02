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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzWritePfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZW_284 : Z := (addr! (AddrAS.f_gz_write + 284)).
Definition GZW_428 : Z := (addr! (AddrAS.f_gz_write + 428)).
Definition GZW_492 : Z := (addr! (AddrAS.f_gz_write + 492)).
Definition GZW_548 : Z := (addr! (AddrAS.f_gz_write + 548)).
Definition GZW_796 : Z := (addr! (AddrAS.f_gz_write + 796)).


Definition gzw_frameC (j0 : list byte) (w8 w16 w24 w32 w40 w48 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 8 j0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section GzWritePf2A.
  Context {rc : runConstT}.


  Lemma gzw_p428A : forall (RNG : footprint) (Q : machine_state -> Prop) (p len n avail pos bufz sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s8 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 <= avail -> avail + n < 2 ^ 31 ->
    rw_cells psegsAS m (p + 16) [C8 (wz pos)] ->
    0 <= n <= len -> len < 2 ^ 31 ->
    (forall m' : mem,
       munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 144) [C4 (wz (avail + n))] ->
       rw_cells psegsAS m' (p + 16) [C8 (wz (pos + n))] ->
       (n = len -> forall y10 : word, evtF psegsAS RNG Q
          (gzw_any ra sp gp tp t0 t1 t2 s0 (wz p) y10 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144)) (wz bufz) s5 s6
             (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz (len - n)) t3 t4 t5 t6
             F GZW_788 fc m')) /\
       (n <> len -> evtF psegsAS RNG Q
          (gzw_any (wz GZW_492) sp gp tp t0 t1 t2 s0 (wz p) (wz p) (wz 0) a2 a3 a4 a5 a6 a7 s2 (wz (p + 144))
             (wz (bufz + n)) s5 s6 (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 2))
             (wz (len - n)) t3 t4 t5 t6 F AddrAS.f_gz_comp fc m'))) ->
    evtF psegsAS RNG Q
      (gzw_any ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144)) (wz bufz) s5 s6 (wz (p + 16))
         (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz len) t3 t4 t5 t6 F GZW_428 fc m).
  Proof.
    intros RNG Q p len n avail pos bufz sp m F fc ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s8
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AV0 AVH CPOS NR LNH K.
    unfold gzw_any, GZW_428, GZW_492, GZW_788 in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.

    shz_rd SZ 18. zstep. zstep. if_false. zstep. rewrite (sx32_small avail) by lia. zstep. zstep.

    shz_rd SZ 2. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
    replace (n + pos) with (pos + n) in * by lia.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CPOS) as (KD & KM)
    end.
    destruct (Z.eq_dec n len) as [E | NE].
    - brF_t B0. clear B0. exact (KD E _).
    -
      brF_f B0. clear B0. zstep. zstep. zstep. zstep. exact (KM NE).
  Qed.


End GzWritePf2A.
