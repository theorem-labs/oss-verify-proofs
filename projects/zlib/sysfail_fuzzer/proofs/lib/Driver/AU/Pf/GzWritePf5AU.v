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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzWritePfAU GzWritePf3AU GzWritePf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation M64 := (ltac:(let v := eval vm_compute in (2 ^ 64) in exact v)) (only parsing).

Lemma mask_zero : forall ag x, ag = 0 -> Z.land ((Z.b2z (ag <? 1) + -1) mod M64) x = 0.
Proof. intros ag x ->. reflexivity. Qed.
Lemma mask_all : forall ag x, 0 < ag -> 0 <= x < 2 ^ 64 -> Z.land ((Z.b2z (ag <? 1) + -1) mod M64) x = x.
Proof.
  intros ag x Hag Hx. destruct (Z.ltb_spec ag 1) as [L | _]; [lia |].
  replace ((Z.b2z false + -1) mod M64) with (Z.ones 64) by (vm_compute; reflexivity).
  rewrite Z.land_comm, Z.land_ones by lia. apply Z.mod_small. exact Hx.
Qed.

Section GzWritePf5AU.
  Context {rc : runConstT}.

  Lemma gzwu_p920AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ag put left sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 160) 160 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (sp - 144) [C8 (wz SHB)] ->
    rw_cells psegsAUS m (sp - 136) [C8 (wz put)] ->
    rw_cells psegsAUS m (p + 76) [C4 (wz ag)] -> 0 <= ag < 2 ^ 31 ->
    0 <= left <= put -> put < 2 ^ 31 ->
    (ag = 0 -> forall y11 y12 : word, evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) (wz 0) y11 y12 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz left)
          t3 t4 t5 t6 F GZWU_1100 fc m)) ->
    (ag <> 0 -> forall y11 y12 : word, evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) (wz (put - left)) y11 y12 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
          (wz left) t3 t4 t5 t6 F GZWU_1100 fc m)) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 (wz left) t3 t4 t5 t6
         F GZWU_920 fc m).
  Proof.
    intros RNG Q p ag put left sp m F fc ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
      t3 t4 t5 t6 RIMG RSTK P0 (AL & SZ & RV) (FP & FPS) C16 C24 CAG AGR LFR PUH K0 K1.
    unfold gzwu_any, GZWU_920, GZWU_1100 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 160) with (sp + -160) in * by lia. replace (sp - 144) with (sp + -144) in * by lia.
    replace (sp - 136) with (sp + -136) in * by lia.

    zstep. zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
    zstep. rewrite (sx32_small ag) by lia. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct (Z.eq_dec ag 0) as [A0 | A0].
    - rewrite (mask_zero ag (put - left) A0). exact (K0 A0 _ _).
    - rewrite (mask_all ag (put - left)) by lia. exact (K1 A0 _ _).
  Qed.

  Lemma gzwu_p964AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ag put left inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (av0 n0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 av0] ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    rw_cells psegsAUS m (p + 136) [C8 n0] ->
    rw_cells psegsAUS m (p + 76) [C4 (wz ag)] -> 0 <= ag < 2 ^ 31 ->
    0 <= left <= put -> put < 2 ^ 31 ->
    (forall m' : mem,
       munch [(p + 136, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 76) [C4 (wz ag)] ->
       (ag = 0 -> forall y11 : word, evtF psegsAUS RNG Q
          (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz 0) y11 a2 a3 a4 a5 a6 a7
             (wz (shadow_of p + 17)) s3 s4 (wz left) (wz SHB) s7 s8 s9 s10 (wz put) t3 t4 t5 t6 F GZWU_1100 fc m')) /\
       (ag <> 0 -> forall y11 : word, evtF psegsAUS RNG Q
          (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz (put - left)) y11 a2 a3 a4 a5 a6 a7
             (wz (shadow_of p + 17)) s3 s4 (wz left) (wz SHB) s7 s8 s9 s10 (wz put) t3 t4 t5 t6
             F GZWU_1100 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 17)) s3 s4
         (wz left) (wz SHB) s7 s8 s9 s10 (wz put) t3 t4 t5 t6 F GZWU_964 fc m).
  Proof.
    intros RNG Q p ag put left inb sp m F fc av0 n0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s7 s8 s9 s10
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV CIN CNI CAG AGR LFR PUH K.
    unfold gzwu_any, GZWU_964, GZWU_1100 in *.
    pose proof (munch_refl [(p + 136, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.

    shz_rd SZ 18. zstep. zstep. if_false. zstep.

    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep.

    zstep. zstep. zstep. vsh p 76 SV ESV. shz_rd SZ 9. zstep. zstep. if_false.
    zstep. rewrite (sx32_small ag) by lia. zstep. zstep. zstep. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CIN CNI CAG) as (K0 & K1)
    end.
    destruct (Z.eq_dec ag 0) as [A0 | A0].
    - rewrite (mask_zero ag (put - left) A0). exact (K0 A0 _).
    - rewrite (mask_all ag (put - left)) by lia. exact (K1 A0 _).
  Qed.

End GzWritePf5AU.
