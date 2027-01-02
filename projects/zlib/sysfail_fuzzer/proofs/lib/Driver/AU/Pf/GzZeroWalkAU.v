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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzZeroPfAU GzZeroPf2AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section Fields.
  Context {rc : runConstT}.

  Lemma gzz_p264nAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p n inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 144)
      (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 144) [C4 av0] ->
    rw_cells psegsAUS m (p + 136) [C8 ni0] ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    0 <= n < 2 ^ 31 ->
    (forall (m' : mem) (j' : list byte),
       munch [(sp - 144, sp); (p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 144)
         (gzz_frame24 j' (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz n)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAUS RNG Q
         (gzz_ms (wz GZZ_324) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4
            (wz SHB) s6 (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 (wz (shadow_of p + 17)) t3 t4 t5 t6
            F AddrAUS.f_gz_comp fc m')) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 (wz SHB) s6 (wz n)
         (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 s11 t3 t4 t5 t6 F GZZ_264 fc m).
  Proof.
    intros RNG Q p n inb sp m F fc j av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN NR K.
    unfold gzz_ms, GZZ_264, GZZ_324, gzz_frame, gzz_frame24 in *.
    pose proof (munch_refl [(sp - 144, sp); (p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 144) P0 RV SPL) as SV1.
    unfold shadow_of in FR, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 6. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CAV | exact CNI
              | exact CIN].
  Qed.

  Lemma gzz_p324nAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p n av pos skip r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 (wz av)] -> 0 <= av <= n -> 0 <= n < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 16) [C8 (wz pos)] -> 0 <= pos -> pos + n < 2 ^ 63 ->
    rw_cells psegsAUS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 -> n <= skip ->
    (r = 0 \/ r = -1) ->
    (forall m' : mem,
       munch [(p + 16, p + 24); (p + 112, p + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz av)] ->
       rw_cells psegsAUS m' (p + 16) [C8 (wz (pos + (n - av)))] ->
       rw_cells psegsAUS m' (p + 112) [C8 (wz (skip - (n - av)))] ->
       (r = -1 -> forall y13 y14 : word, evtF psegsAUS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (skip - (n - av))) (wz (-1)) y13 y14 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz (shadow_of p + 2)) (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) s9
             (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F GZZ_720 fc m')) /\
       (r = 0 -> skip = n - av -> forall y13 y14 : word, evtF psegsAUS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz 0) (wz (-1)) y13 y14 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz (shadow_of p + 2)) (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) s9
             (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F GZZ_764 fc m')) /\
       (r = 0 -> skip <> n - av -> forall y13 y14 : word, evtF psegsAUS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (skip - (n - av))) (wz (-1)) y13 y14 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz (shadow_of p + 2)) (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) s9
             (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F GZZ_452 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 (wz (p + 112)) (wz SHB) s6 (wz n)
         (wz (shadow_of p + 18)) s9 (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F GZZ_324 fc m).
  Proof.
    intros RNG Q p n av pos skip r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s9 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AVR NR CPOS POS0 POSH CSK SKR NLE RR K.
    unfold gzz_ms, GZZ_324, GZZ_452, GZZ_720, GZZ_764 in *.
    pose proof (munch_refl [(p + 16, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small av) by lia. zstep. zstep.
    rewrite (SysStep.swrap32_small (n - av)) by lia.
    zstep. zstep. rewrite !(Z.mod_small (n - av)) by lia.
     
    zstep. zstep. zstep. zstep.
    rewrite (lxs63 (pos + (n - av))) by lia. rewrite (lxs63 pos) by lia. rewrite (lxs63 (n - av)) by lia.
    rewrite (ltb_add_false (pos + (n - av)) pos) by lia.
    rewrite (ltb_add_false0 (n - av)) by lia.
    if_false.
     
    shz_rd SZ 2. zstep. zstep. if_false. zstep. shz_rd SZ 14. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(Z.mod_small (skip - (n - av))) by lia.
    rewrite (lxs63 (n - av)) by lia. rewrite (lxs63 (skip - (n - av))) by lia. rewrite (lxs63 skip) by lia.
    rewrite (ltb_c_pos (n - av)). rewrite (ltb_sub_pos skip (n - av)).
    brF_f B0. clear B0.
     
    shz_rd SZ 14. zstep. zstep. if_false. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CPOS CSK) as (KE & KD & KL)
    end.
    destruct RR as [R0 | R1]; subst r.
    -  
      zstep. if_false. zstep.
      destruct (Z.eq_dec skip (n - av)) as [E | NE].
      + brF_t B0. clear B0. replace (skip - (n - av)) with 0 by lia. exact (KD eq_refl E _ _).
      + brF_f B0. clear B0. exact (KL eq_refl NE _ _).
    - zstep. if_true. exact (KE eq_refl _ _).
  Qed.

  Lemma gzz_p720nAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 144)
      (gzz_frame24 j (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 144) [C4 av0] ->
    rw_cells psegsAUS m (p + 136) [C8 ni0] ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    (forall m' : mem,
       munch [(p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 144)
         (gzz_frame24 j (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAUS RNG Q
         (gzz_ms ra sp gp tp t0 t1 t2 p (wz (p + 136)) (wz (-1)) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5
            s6 s7 (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 (wz (shadow_of p + 17)) t3 t4 t5 t6
            F GZZ_764 fc m')) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5 s6 s7
         (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZZ_720 fc m).
  Proof.
    intros RNG Q p inb sp m F fc j av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s10 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN K.
    unfold gzz_ms, GZZ_720, GZZ_764, gzz_frame24 in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 144) P0 RV SPL) as SV1.
    unfold shadow_of in FR, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 6. zstep. zstep. zstep. if_false. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CAV | exact CNI | exact CIN].
  Qed.

  Lemma gzz_p720LnAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (w8 w16 av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s10 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 144)
      (gzz_frameL j w8 w16 (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 144) [C4 av0] ->
    rw_cells psegsAUS m (p + 136) [C8 ni0] ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    (forall m' : mem,
       munch [(p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 144)
         (gzz_frameL j w8 w16 (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAUS RNG Q
         (gzz_ms ra sp gp tp t0 t1 t2 p (wz (p + 136)) (wz (-1)) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5
            s6 s7 (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 (wz (shadow_of p + 17)) t3 t4 t5 t6
            F GZZ_764 fc m')) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5 s6 s7
         (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) s10 (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZZ_720 fc m).
  Proof.
    intros RNG Q p inb sp m F fc j w8 w16 av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s10 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN K.
    unfold gzz_ms, GZZ_720, GZZ_764, gzz_frameL in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 144) P0 RV SPL) as SV1.
    unfold shadow_of in FR, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep.
     
    shz_rd SZ 6. zstep. zstep. zstep. if_false. shz_rd SZ 17. zstep. zstep. if_false.
     
    zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CAV | exact CNI | exact CIN].
  Qed.

  Lemma gzz_p476nAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p size skip inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (w8 w16 w24 av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 144)
      (gzz_frameL j w8 w16 w24 (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 ->
    rw_cells psegsAUS m (p + 144) [C4 av0] ->
    rw_cells psegsAUS m (p + 136) [C8 ni0] ->
    rw_cells psegsAUS m (p + 48) [C8 (wz inb)] ->
    (forall (n : Z) (m' : mem), n = Z.min skip size ->
       munch [(p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 144)
         (gzz_frameL j w8 w16 w24 (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 40) [C4 (wz size)] ->
       rw_cells psegsAUS m' (p + 112) [C8 (wz skip)] ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz n)] ->
       rw_cells psegsAUS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAUS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAUS RNG Q
         (gzz_ms (wz GZZ_560) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48))
            (wz (p + 112)) s5 s6 (wz n) (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) (wz (shadow_of p + 14))
            (wz (shadow_of p + 17)) t3 t4 t5 t6 F AddrAUS.f_gz_comp fc m')) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) s5 s6 s7
         (wz (shadow_of p + 18)) (wz (shadow_of p + 6)) (wz (shadow_of p + 14)) (wz (shadow_of p + 17)) t3 t4 t5 t6
         F GZZ_476 fc m).
  Proof.
    intros RNG Q p size skip inb sp m F fc j w8 w16 w24 av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CSZ SZR CSK SKR CAV CNI CIN K.
    unfold gzz_ms, GZZ_476, GZZ_560, gzz_frameL in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 144) P0 RV SPL) as SV1.
    unfold shadow_of in FR, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
    

    shz_rd SZ 14. zstep. zstep. if_false. zstep. vsh p 40 SV ESV. shz_rd SZ 5. zstep. zstep. zstep. if_false.
     
    zstep. rewrite (zx32_smallL size) by lia. zstep.
    rewrite (bv_lts_small64 skip size) by lia.
    destruct (Z.ltb_spec skip size) as [LT | GE]; cbv iota.
    -  
      shz_rd SZ 18. zstep. zstep. if_false. zstep.
       
      shz_rd SZ 6. zstep. zstep. if_false. shz_rd SZ 17. zstep. zstep. if_false.
       
      zstep. zstep. zstep. zstep. zstep.
      eapply (K skip); [lia | exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CSZ
                       | exact CSK | exact CAV | exact CNI | exact CIN].
    -  
      zstep.
      shz_rd SZ 18. zstep. zstep. if_false. zstep.
      shz_rd SZ 6. zstep. zstep. if_false. shz_rd SZ 17. zstep. zstep. if_false.
      zstep. zstep. zstep. zstep. zstep.
      eapply (K size); [lia | exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CSZ
                       | exact CSK | exact CAV | exact CNI | exact CIN].
  Qed.

  Lemma gzz_p560nAU : forall (RNG : footprint) (Q : machine_state -> Prop) (p n av pos skip r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s9 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 (wz av)] -> 0 <= av <= n -> 0 <= n < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 16) [C8 (wz pos)] -> 0 <= pos -> pos + n < 2 ^ 63 ->
    rw_cells psegsAUS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 -> n <= skip ->
    (r = 0 \/ r = -1) ->
    (forall m' : mem,
       munch [(p + 16, p + 24); (p + 112, p + 120)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz av)] ->
       rw_cells psegsAUS m' (p + 16) [C8 (wz (pos + (n - av)))] ->
       rw_cells psegsAUS m' (p + 112) [C8 (wz (skip - (n - av)))] ->
       (r = -1 -> forall y13 y14 : word, evtF psegsAUS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (skip - (n - av))) (wz (-1)) y13 y14 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz (shadow_of p + 2)) (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) s9
             (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F GZZ_720 fc m')) /\
       (r = 0 -> skip = n - av -> forall y13 y14 : word, evtF psegsAUS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz 0) (wz (-1)) y13 y14 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz (shadow_of p + 2)) (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) s9
             (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F GZZ_764 fc m')) /\
       (r = 0 -> skip <> n - av -> forall y13 y14 : word, evtF psegsAUS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (skip - (n - av))) (wz (-1)) y13 y14 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz (shadow_of p + 2)) (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) s9
             (wz (shadow_of p + 14)) s11 t3 t4 t5 t6 F GZZ_476 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 (wz (p + 112))
         (wz (shadow_of p + 2)) (wz (p + 16)) (wz n) (wz (shadow_of p + 18)) s9 (wz (shadow_of p + 14)) s11 t3 t4 t5 t6
         F GZZ_560 fc m).
  Proof.
    intros RNG Q p n av pos skip r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s9 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AVR NR CPOS POS0 POSH CSK SKR NLE RR K.
    unfold gzz_ms, GZZ_560, GZZ_476, GZZ_720, GZZ_764 in *.
    pose proof (munch_refl [(p + 16, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 18. zstep. zstep. if_false. shz_rd SZ 2. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small av) by lia. zstep. zstep.
    rewrite (SysStep.swrap32_small (n - av)) by lia.
    zstep. zstep. rewrite !(Z.mod_small (n - av)) by lia.
     
    zstep. zstep. zstep. zstep.
    rewrite (lxs63 (pos + (n - av))) by lia. rewrite (lxs63 pos) by lia. rewrite (lxs63 (n - av)) by lia.
    rewrite (ltb_add_false (pos + (n - av)) pos) by lia.
    rewrite (ltb_add_false0 (n - av)) by lia.
    if_false.
     
    shz_rd SZ 2. zstep. zstep. if_false. zstep. shz_rd SZ 14. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep.
    rewrite ?(Z.mod_small (skip - (n - av))) by lia.
    rewrite (lxs63 (n - av)) by lia. rewrite (lxs63 (skip - (n - av))) by lia. rewrite (lxs63 skip) by lia.
    rewrite (ltb_c_pos (n - av)). rewrite (ltb_sub_pos skip (n - av)).
    brF_f B0. clear B0.
     
    shz_rd SZ 14. zstep. zstep. if_false. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CPOS CSK) as (KE & KD & KL)
    end.
    destruct RR as [R0 | R1]; subst r.
    -  
      zstep. if_false. zstep.
      destruct (Z.eq_dec skip (n - av)) as [E | NE].
      +  
        brF_f B0. clear B0. zstep. replace (skip - (n - av)) with 0 by lia. exact (KD eq_refl E _ _).
      + brF_t B0. clear B0. exact (KL eq_refl NE _ _).
    - zstep. if_true. exact (KE eq_refl _ _).
  Qed.
End Fields.
