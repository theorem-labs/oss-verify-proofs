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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzZeroPf2AU GzWritePfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZWU_648 : Z := (addr! (AddrAUS.f_gz_write + 648)).
Definition GZWU_684 : Z := (addr! (AddrAUS.f_gz_write + 684)).
Definition GZWU_692 : Z := (addr! (AddrAUS.f_gz_write + 692)).
Definition GZWU_760 : Z := (addr! (AddrAUS.f_gz_write + 760)).
Definition GZWU_796 : Z := (addr! (AddrAUS.f_gz_write + 796)).
Definition GZWU_964 : Z := (addr! (AddrAUS.f_gz_write + 964)).
Definition GZWU_1056 : Z := (addr! (AddrAUS.f_gz_write + 1056)).

Definition gzwu_frameL (j : list byte) (w40 w48 : word) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    : list cell :=
  [CB 40 j; C8 w40; C8 w48; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9;
   C8 x8; C8 x1].

Section GzWritePf3AU.
  Context {rc : runConstT}.

  Lemma gzwu_p648AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    (avail = 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) y10 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144))
          (wz SHB) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZWU_692 fc m)) ->
    (avail <> 0 -> evtF psegsAUS RNG Q
       (gzwu_any (wz GZWU_684) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz p) (wz 0) a2 a3 a4 a5 a6 a7 s2
          (wz (p + 144)) (wz SHB) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_gz_comp fc m)) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144)) (wz SHB) s5 s6 s7 s8 s9 s10
         s11 t3 t4 t5 t6 F GZWU_648 fc m).
  Proof.
    intros RNG Q p avail sp m F fc ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG P0 (AL & SZ & RV) (FP & FPS) CAV AVR K0 K1.
    unfold gzwu_any, GZWU_648, GZWU_684, GZWU_692 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.

    zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false. zstep. rewrite (sx32_small avail) by lia.
    zstep.
    destruct (Z.eq_dec avail 0) as [A0 | A0].
    - brF_t B0. clear B0. exact (K0 A0 _).
    -
      brF_f B0. clear B0. zstep. zstep. zstep. exact (K1 A0).
  Qed.

  Lemma gzwu_p684AU : forall (RNG : footprint) (Q : machine_state -> Prop) (r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    (r = 0 \/ r = -1) ->
    (r = -1 -> evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 s0 s1 (wz (-1)) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZWU_904 fc m)) ->
    (r = 0 -> evtF psegsAUS RNG Q
       (gzwu_any ra sp gp tp t0 t1 t2 s0 s1 (wz 0) (wz (-1)) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
          t3 t4 t5 t6 F GZWU_692 fc m)) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 s0 s1 (wz r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZWU_684 fc m).
  Proof.
    intros RNG Q r sp m F fc ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG RR K1 K0.
    unfold gzwu_any, GZWU_684, GZWU_692, GZWU_904 in *.
    destruct RR as [R0 | R1]; subst r.
    - zstep. zstep. if_false. exact (K0 eq_refl).
    - zstep. zstep. if_true. exact (K1 eq_refl).
  Qed.

  Lemma gzwu_p692AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p bufz sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j j2 : list byte) (w40 n0 len : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s6 s7 s9 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 160) 160 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 160 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 160 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 160) (gzwu_frame j w40 j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 136) [C8 n0] ->
    (forall (m' : mem) (j' : list byte) (w40' y10 y11 : word),
       munch [(sp - 160, sp); (p + 136, p + 144)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 160)
         (gzwu_frameL j' w40' (wz (p + 136)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz bufz)] ->
       evtF psegsAUS RNG Q
         (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) y10 y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 17))
            (wz (p + 144)) (wz (p + 16)) len (wz SHB) (wz (-1)) (wz (2 ^ 32 - 1)) (wz (shadow_of p + 2)) s10 len
            t3 t4 t5 t6 F GZWU_760 fc m')) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144)) (wz SHB)
         (wz bufz) s6 s7 (wz (p + 136)) s9 s10 len t3 t4 t5 t6 F GZWU_692 fc m).
  Proof.
    intros RNG Q p bufz sp m F fc j j2 w40 n0 len x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s6 s7 s9 s10 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CNI K.
    unfold gzwu_any, GZWU_692, GZWU_760, gzwu_frame, gzwu_frameL in *.
    pose proof (munch_refl [(sp - 160, sp); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 160) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 160) with (sp + -160) in * by lia.

    zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep. zstep.

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. vsh p 16 SV ESV. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CNI].
  Qed.

  Lemma gzwu_p760AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p left sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (av0 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 av0] -> 0 <= left < 2 ^ 31 ->
    (forall m' : mem,
       munch [(p + 144, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz left)] ->
       evtF psegsAUS RNG Q
         (gzwu_any (wz GZWU_796) sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz p) (wz 0) a2 a3 a4 a5 a6 a7 s2 s3
            s4 (wz left) s6 s7 (wz (2 ^ 32 - 1)) s9 (wz left) s11 t3 t4 t5 t6 F AddrAUS.f_gz_comp fc m')) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz left) s6 s7
         (wz (2 ^ 32 - 1)) s9 s10 s11 t3 t4 t5 t6 F GZWU_760 fc m).
  Proof.
    intros RNG Q p left sp m F fc av0 ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s7 s9 s10 s11
      t3 t4 t5 t6 RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV LFR K.
    unfold gzwu_any, GZWU_760, GZWU_796 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.

    zstep. zstep. brF_t B0. clear B0.

    shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CAV].
  Qed.

  Lemma gzwu_p796AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p r n av pos left sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 (wz av)] -> 0 <= av <= n -> n <= left -> left < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 16) [C8 (wz pos)] -> 0 <= pos -> pos + left < 2 ^ 63 ->
    (r = 0 \/ r = -1) ->
    (forall m' : mem,
       munch [(p + 16, p + 24)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz av)] ->
       rw_cells psegsAUS m' (p + 16) [C8 (wz (pos + (n - av)))] ->
       (r = -1 -> forall y11 y12 y13 y14 : word, evtF psegsAUS RNG Q
          (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz r) y11 y12 y13 y14 a5 a6 a7 s2
             (wz (p + 144)) (wz (p + 16)) (wz (left - (n - av))) s6 (wz (-1)) s8 (wz (shadow_of p + 2)) (wz n) s11
             t3 t4 t5 t6 F GZWU_964 fc m')) /\
       (r = 0 -> left - (n - av) <> 0 -> forall y11 y12 y13 y14 : word, evtF psegsAUS RNG Q
          (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz r) y11 y12 y13 y14 a5 a6 a7 s2
             (wz (p + 144)) (wz (p + 16)) (wz (left - (n - av))) s6 (wz (-1)) s8 (wz (shadow_of p + 2)) (wz n) s11
             t3 t4 t5 t6 F GZWU_760 fc m')) /\
       (r = 0 -> left - (n - av) = 0 -> forall y11 y12 y13 y14 : word, evtF psegsAUS RNG Q
          (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz r) y11 y12 y13 y14 a5 a6 a7 s2
             (wz (p + 144)) (wz (p + 16)) (wz (left - (n - av))) s6 (wz (-1)) s8 (wz (shadow_of p + 2)) (wz n) s11
             t3 t4 t5 t6 F GZWU_1056 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 18)) (wz p) (wz r) a1 a2 a3 a4 a5 a6 a7 s2 (wz (p + 144))
         (wz (p + 16)) (wz left) s6 (wz (-1)) s8 (wz (shadow_of p + 2)) (wz n) s11 t3 t4 t5 t6 F GZWU_796 fc m).
  Proof.
    intros RNG Q p r n av pos left sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s2 s6 s8 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AVR NL LFH CPOS PS0 PSH RR K.
    unfold gzwu_any, GZWU_796, GZWU_760, GZWU_964, GZWU_1056 in *.
    pose proof (munch_refl [(p + 16, p + 24)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.

    shz_rd SZ 18. zstep. zstep. if_false. shz_rd SZ 2. zstep. zstep. if_false.
    zstep. rewrite (sx32_small av) by lia. zstep. zstep. rewrite (SysStep.swrap32_small (n - av)) by lia.
    zstep. zstep. rewrite ?(Z.mod_small (n - av)) by lia. zstep. zstep. zstep. zstep.
    rewrite (lxs63 (pos + (n - av))) by lia. rewrite (lxs63 pos) by lia. rewrite (lxs63 (n - av)) by lia.
    rewrite (ltb_add_false (pos + (n - av)) pos) by lia.
    rewrite (ltb_add_false0 (n - av)) by lia.
    if_false.

    shz_rd SZ 2. zstep. zstep. if_false. zstep. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CPOS) as (KE & KL & KD)
    end.
    destruct RR as [R0 | R1].
    - brF_f B0. clear B0.

      zstep.
      destruct (Z.eq_dec (left - (n - av)) 0) as [E | NE].
      +
        brF_f B0. clear B0. zstep. exact (KD R0 E _ _ _ _).
      + brF_t B0. clear B0. exact (KL R0 NE _ _ _ _).
    - brF_t B0. clear B0. exact (KE R1 _ _ _ _).
  Qed.

  Lemma gzwu_p1056AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (n0 : word)
      (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 112) 8 ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 160 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 112) [C8 (wz (p + 136))] ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    rw_cells psegsAUS m (p + 136) [C8 n0] ->
    (forall (m' : mem) (y11 : word),
       munch [(p + 136, p + 144)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz inb)] ->
       evtF psegsAUS RNG Q
         (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) s11 y11 (wz (p + 136)) a3 a4 a5 a6 a7 (wz (shadow_of p + 17)) s3
            s4 s5 (wz SHB) s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZWU_1100 fc m')) ->
    evtF psegsAUS RNG Q
      (gzwu_any ra sp gp tp t0 t1 t2 s0 (wz p) a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 17)) s3 s4 s5 (wz SHB) s7 s8
         s9 s10 s11 t3 t4 t5 t6 F GZWU_1056 fc m).
  Proof.
    intros RNG Q p inb sp m F fc n0 ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSL MI P0 (AL & SZ & RV) (FP & FPS) SEP C48 CIN CNI K.
    unfold gzwu_any, GZWU_1056, GZWU_1100 in *.
    pose proof (munch_refl [(p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 160) with (sp + -160) in * by lia. replace (sp - 112) with (sp + -112) in * by lia.

    zstep. zstep. zstep. vsh p 48 SV ESV. shz_rd SZ 6. zstep. zstep. if_false.
    shz_rd SZ 17. zstep. zstep. zstep. if_false. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CIN | exact CNI].
  Qed.

End GzWritePf3AU.
