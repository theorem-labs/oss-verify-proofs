(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzZeroPf2AU GzCompPf7AU GzWritePfAU GzWritePf3AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZWU_292 : Z := (addr! (AddrAUS.f_gz_write + 292)).
Definition GZWU_484 : Z := (addr! (AddrAUS.f_gz_write + 484)).
Definition GZWU_588 : Z := (addr! (AddrAUS.f_gz_write + 588)).
Definition GZWU_920 : Z := (addr! (AddrAUS.f_gz_write + 920)).

Definition gzwu_frameC (w0 w8 w16 w24 w32 w40 w48 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [C8 w0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

Section GzWritePf2AU.
  Context {rc : runConstT}.

  Lemma gzwu_p184AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p len size sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j j2 : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 160) 160 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 160 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 160 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 160)
      (gzwu_frame j (wz (shadow_of p + 5)) j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 -> 0 <= len < 2 ^ 31 ->
    (size <= len -> forall y10 : word, evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) y10 a1 a2 a3 a4 a5 a6 a7 (wz (p + 40)) (wz (p + 144)) (wz SHB) s5 s6 s7
          (wz (p + 136)) s9 s10 (wz len) t3 t4 t5 t6 F GZWU_648 fc m)) ->
    (len < size -> forall (m' : mem) (w0 w8 y10 y11 : word),
       munch [(sp - 160, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 160)
         (gzwu_frameC w0 w8 (wz SHB) (wz len) (wz (p + 40)) (wz (shadow_of p + 5)) (wz (p + 48))
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       evtF psegsAUS RNG Q
         (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 17)) (wz p) y10 y11 (wz (p + 48)) a3 a4 a5 a6 a7
            (wz (shadow_of p + 6)) (wz (p + 144)) (wz SHB) s5 s6 (wz (p + 16)) (wz (p + 136)) (wz (shadow_of p + 18))
            (wz (shadow_of p + 2)) (wz len) t3 t4 t5 t6 F GZWU_292 fc m')) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 40)) s3 (wz SHB) s5 s6 s7 s8 s9 s10
         (wz len) t3 t4 t5 t6 F GZWU_184 fc m).
  Proof.
    intros RNG Q p len size sp m F fc j j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CSZ SZR LNR KL KC.
    unfold gzwu_any, GZWU_184, GZWU_292, GZWU_648, gzwu_frame, gzwu_frameC in *.
    pose proof (munch_refl [(sp - 160, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 160) P0 RV SPL) as SV1.
    unfold shadow_of in FR, KL, KC |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 160) with (sp + -160) in * by lia.

    zstep. shz_rd SZ 5. zstep. zstep. if_false. zstep. rewrite (zx32_smallL size) by lia. zstep. zstep. zstep.
    destruct (Z_lt_dec len size) as [LT | GE].
    - brF_f B0. clear B0.

      zstep. zstep. zstep. zstep. zstep. zstep. zstep.

      zstep. vsh p 144 SV ESV. zstep. zstep. zstep. zstep. zstep. vsh p 136 SV ESV.

      zstep. zstep. zstep. zstep. vsh p 48 SV ESV. zstep. zstep. vsh p 16 SV ESV. zstep.
      eapply (KC LT); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR].
    - brF_t B0. clear B0. exact (KL ltac:(lia) _).
  Qed.

  Lemma gzwu_p484AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p len n avail pos bufz sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 <= avail -> avail + n < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 16) [C8 (wz pos)] -> 0 <= pos -> pos + n < 2 ^ 63 ->
    0 <= n <= len -> len < 2 ^ 31 -> 0 < bufz -> bufz + n < 2 ^ 64 ->
    (forall m' : mem,
       munch [(p + 144, p + 148); (p + 16, p + 24)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz (avail + n))] ->
       rw_cells psegsAUS m' (p + 16) [C8 (wz (pos + n))] ->
       (n = len -> forall y10 y11 y12 : word, evtF psegsAUS RNG Q
          (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) y10 y11 y12 a3 a4 a5 a6 a7 s2 (wz (p + 144)) (wz (bufz + n))
             (wz bufz) s6 (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz (len - n))
             t3 t4 t5 t6 F GZWU_912 fc m')) /\
       (n <> len -> forall y12 : word, evtF psegsAUS RNG Q
          (gzwu_any (wz GZWU_588) sp gp tp t0 t1 t2 s0 (wz p) (wz p) (wz 0) y12 a3 a4 a5 a6 a7 s2 (wz (p + 144))
             (wz (bufz + n)) (wz bufz) s6 (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 2))
             (wz (len - n)) t3 t4 t5 t6 F AddrAUS.f_gz_comp fc m'))) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144)) s4 (wz bufz) s6 (wz (p + 16))
         (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 2)) (wz len) t3 t4 t5 t6 F GZWU_484 fc m).
  Proof.
    intros RNG Q p len n avail pos bufz sp m F fc ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s4 s6
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AV0 AVH CPOS PS0 PSH NR LNH BF0 BFH K.
    unfold gzwu_any, GZWU_484, GZWU_588, GZWU_912 in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.

    shz_rd SZ 18. zstep. zstep. if_false. zstep. rewrite (sx32_small avail) by lia. zstep. zstep.

    shz_rd SZ 2. zstep. zstep. if_false. zstep. zstep. zstep. zstep. zstep.
    rewrite (lxs63 (pos + n)) by lia. rewrite (lxs63 pos) by lia. rewrite (lxs63 n) by lia.
    rewrite (ltb_add_false (pos + n) pos) by lia.
    rewrite (ltb_add_false0 n) by lia.
    if_false.

    shz_rd SZ 2. zstep. zstep. if_false. zstep. zstep. zstep. brF_f B0. clear B0.

    zstep. zstep. zstep. zstep. rewrite (ovf_xor bufz (bufz + n)) by lia. if_false. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CPOS) as (KD & KM)
    end.
    destruct (Z.eq_dec n len) as [E | NE].
    - brF_t B0. clear B0. exact (KD E _ _ _).
    -
      brF_f B0. clear B0. zstep. zstep. zstep. exact (KM NE _).
  Qed.

  Lemma gzwu_p588AU : forall (RNG : footprint) (Q : machine_state -> Prop) (r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s4 s6 s7 s6 s9 s10 s11
          t3 t4 t5 t6 F GZWU_920 fc m)) ->
    (r = 0 -> evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s4 s6 s7 s6 s9 s10 s11
          t3 t4 t5 t6 F GZWU_292 fc m)) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZWU_588 fc m).
  Proof.
    intros RNG Q r sp m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzwu_any, GZWU_588, GZWU_292, GZWU_920 in *.
    destruct RR as [R0 | R1]; subst r.
    -
      zstep. zstep. zstep. zstep. if_true. exact (K0 eq_refl).
    -
      zstep. zstep. zstep. zstep. if_false. zstep. exact (K1 eq_refl).
  Qed.

End GzWritePf2AU.
