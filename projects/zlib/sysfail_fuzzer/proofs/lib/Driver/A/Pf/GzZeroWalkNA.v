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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzZeroPfA GzZeroPf2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Section GzZeroWalkNA.
  Context {rc : runConstT}.
  

  Lemma gzz_p256nA : forall (RNG : footprint) (Q : machine_state -> Prop) (p n inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 144)
      (gzz_frame j (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 144) [C4 av0] ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 48) [C8 (wz inb)] ->
    0 <= n < 2 ^ 31 ->
    (forall (m' : mem) (j' : list byte),
       munch [(sp - 144, sp); (p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 144)
         (gzz_frame24 j' (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAS m' (p + 144) [C4 (wz n)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAS RNG Q
         (gzz_ms (wz GZZ_308) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4
            (wz n) s6 (wz SHB) (wz (shadow_of p + 18)) s9 s10 (wz (shadow_of p + 17)) t3 t4 t5 t6
            F AddrAS.f_gz_comp fc m')) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 (wz n) s6 (wz SHB)
         (wz (shadow_of p + 18)) s9 s10 s11 t3 t4 t5 t6 F GZZ_256 fc m).
  Proof.
    intros RNG Q p n inb sp m F fc j av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s6 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN NR K.
    unfold gzz_ms, GZZ_256, GZZ_308, gzz_frame, gzz_frame24 in *. unfold HIGHMEM_LO in SPL.
    pose proof (munch_refl [(sp - 144, sp); (p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    pose proof (nshz_248 p ltac:(lia) AL) as N31.
    unfold shz0 in SZ. rewrite N31 in SZ. unfold shadow_of in SZ.
    rewrite N31 in FPS. unfold shadow_of in FPS. change (Z.of_nat 31) with 31 in FPS.
    assert (PH : p + 248 <= 2 ^ 47) by (unfold amem_rng, SHB in RV; lia).
    assert (HN31 : Z.of_nat (length (repeat (Z_to_bv 8 0) 31)) = 31) by (rewrite repeat_length; reflexivity).
    assert (SV0 : 0 <= Z.shiftr p 3 + SHB) by (unfold SHB; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
    assert (SV1 : Z.shiftr p 3 + SHB + 31 <= sp - 144).
    { unfold amem_rng, SHB in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    assert (SVP : p + 248 <= Z.shiftr p 3 + SHB \/ Z.shiftr p 3 + SHB + 31 <= p).
    { unfold amem_rng, SHB, HIGHMEM_LO in *. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      Z.div_mod_to_equations. lia. }
    unfold shadow_of in FR, K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 144) with (sp + -144) in * by lia.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep.
     
    zstep. zstep. vsh p 136 SV ESV. shz_rd SZ 17. zstep. zstep. if_false. zstep.
     
    zstep. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | | exact FR | exact CAV | exact CNI | exact CIN].
    split; [exact AL | split; [ | exact RV]].
    unfold shz0, shadow_of. rewrite N31. unfold id in ESV. rewrite <- ESV. exact SZ.
  Qed.

  

  Lemma gzz_p308nA : forall (RNG : footprint) (Q : machine_state -> Prop) (p n av pos skip r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 144) [C4 (wz av)] -> 0 <= av <= n -> 0 <= n < 2 ^ 31 ->
    rw_cells psegsAS m (p + 16) [C8 (wz pos)] ->
    rw_cells psegsAS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 ->
    (r = 0 \/ r = -1) ->
    (forall m' : mem,
       munch [(p + 16, p + 24); (p + 112, p + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 144) [C4 (wz av)] ->
       rw_cells psegsAS m' (p + 16) [C8 (wz (pos + (n - av)))] ->
       rw_cells psegsAS m' (p + 112) [C8 (wz (skip - (n - av)))] ->
       (r = -1 -> evtF psegsAS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (n - av)) (wz skip) (wz (skip - (n - av))) (wz (-1)) a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18))
             (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6 F GZZ_632 fc m')) /\
       (r = 0 -> skip = n - av -> evtF psegsAS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz 0) (wz skip) (wz (skip - (n - av))) (wz (-1)) a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18))
             (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6 F GZZ_676 fc m')) /\
       (r = 0 -> skip <> n - av -> evtF psegsAS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (n - av)) (wz skip) (wz (skip - (n - av))) (wz (-1)) a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18))
             (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6 F GZZ_404 fc m'))) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 (wz (p + 112)) (wz n) s6 (wz SHB)
         (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6 F GZZ_308 fc m).
  Proof.
    intros RNG Q p n av pos skip r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s6 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AVR NR CPOS CSK SKR RR K.
    unfold gzz_ms, GZZ_308, GZZ_404, GZZ_632, GZZ_676 in *.
    pose proof (munch_refl [(p + 16, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep. zstep. vsh p 16 SV ESV. shz_rd SZ 2. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small av) by lia. zstep. zstep.
    rewrite (SysStep.swrap32_small (n - av)) by lia.
    zstep. zstep. rewrite !(Z.mod_small (n - av)) by lia. zstep. zstep.
     
    shz_rd SZ 14. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CPOS CSK) as (KE & KD & KL)
    end.
    destruct RR as [R0 | R1]; subst r.
    -  
      zstep. if_false. zstep.
      destruct (Z.eq_dec skip (n - av)) as [E | NE].
      + brF_f B0. clear B0. zstep. zstep. exact (KD eq_refl E).
      + brF_t B0. clear B0. exact (KL eq_refl NE).
    - zstep. if_true. exact (KE eq_refl).
  Qed.

   
  Lemma gzz_p632nA : forall (RNG : footprint) (Q : machine_state -> Prop) (p inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 144)
      (gzz_frame24 j (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 144) [C4 av0] ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 48) [C8 (wz inb)] ->
    (forall m' : mem,
       munch [(p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 144)
         (gzz_frame24 j (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAS m' (p + 144) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAS RNG Q
         (gzz_ms ra sp gp tp t0 t1 t2 p (wz (p + 136)) (wz (-1)) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5
            s6 s7 (wz (shadow_of p + 18)) s9 (wz (shadow_of p + 6)) (wz (shadow_of p + 17)) t3 t4 t5 t6
            F GZZ_676 fc m')) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5 s6 s7
         (wz (shadow_of p + 18)) s9 (wz (shadow_of p + 6)) (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZZ_632 fc m).
  Proof.
    intros RNG Q p inb sp m F fc j av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s9 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN K.
    unfold gzz_ms, GZZ_632, GZZ_676, gzz_frame24 in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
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

  

  Lemma gzz_p428nA : forall (RNG : footprint) (Q : machine_state -> Prop) (p size skip inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (w8 w16 w24 av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 144)
      (gzz_frameL j w8 w16 w24 (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    rw_cells psegsAS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 ->
    rw_cells psegsAS m (p + 144) [C4 av0] ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 48) [C8 (wz inb)] ->
    (forall (n : Z) (m' : mem), n = Z.min skip size ->
       munch [(p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 144)
         (gzz_frameL j w8 w16 w24 (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAS m' (p + 40) [C4 (wz size)] ->
       rw_cells psegsAS m' (p + 112) [C8 (wz skip)] ->
       rw_cells psegsAS m' (p + 144) [C4 (wz n)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAS RNG Q
         (gzz_ms (wz GZZ_512) sp gp tp t0 t1 t2 p (wz p) (wz 0) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48))
            (wz (p + 112)) (wz n) s6 s7 (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) (wz (shadow_of p + 6))
            (wz (shadow_of p + 17)) t3 t4 t5 t6 F AddrAS.f_gz_comp fc m')) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) (wz (p + 112)) s5 s6 s7
         (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) (wz (shadow_of p + 6)) (wz (shadow_of p + 17)) t3 t4 t5 t6
         F GZZ_428 fc m).
  Proof.
    intros RNG Q p size skip inb sp m F fc j w8 w16 w24 av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s7 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CSZ SZR CSK SKR CAV CNI CIN K.
    unfold gzz_ms, GZZ_428, GZZ_512, gzz_frameL in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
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

  

  Lemma gzz_p512nA : forall (RNG : footprint) (Q : machine_state -> Prop) (p n av pos skip r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 144) [C4 (wz av)] -> 0 <= av <= n -> 0 <= n < 2 ^ 31 ->
    rw_cells psegsAS m (p + 16) [C8 (wz pos)] ->
    rw_cells psegsAS m (p + 112) [C8 (wz skip)] -> 0 < skip < 2 ^ 63 ->
    (r = 0 \/ r = -1) ->
    (forall m' : mem,
       munch [(p + 16, p + 24); (p + 112, p + 120)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 144) [C4 (wz av)] ->
       rw_cells psegsAS m' (p + 16) [C8 (wz (pos + (n - av)))] ->
       rw_cells psegsAS m' (p + 112) [C8 (wz (skip - (n - av)))] ->
       (r = -1 -> evtF psegsAS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (n - av)) (wz skip) (wz (-1)) a4 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18))
             (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6 F GZZ_632 fc m')) /\
       (r = 0 -> skip = n - av -> evtF psegsAS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz 0) (wz skip) (wz (-1)) a4 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18))
             (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6 F GZZ_676 fc m')) /\
       (r = 0 -> skip <> n - av -> evtF psegsAS RNG Q
          (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) (wz (n - av)) (wz skip) (wz (-1)) a4 a5 a6 a7
             (wz (p + 144)) s3 (wz (p + 112)) (wz n) (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18))
             (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6 F GZZ_428 fc m'))) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) s3 (wz (p + 112)) (wz n)
         (wz (p + 16)) (wz (shadow_of p + 2)) (wz (shadow_of p + 18)) (wz (shadow_of p + 14)) s10 s11 t3 t4 t5 t6
         F GZZ_512 fc m).
  Proof.
    intros RNG Q p n av pos skip r sp m F fc ra gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s3 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV AVR NR CPOS CSK SKR RR K.
    unfold gzz_ms, GZZ_512, GZZ_428, GZZ_632, GZZ_676 in *.
    pose proof (munch_refl [(p + 16, p + 24); (p + 112, p + 120)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 18. zstep. zstep. if_false. shz_rd SZ 2. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small av) by lia. zstep. zstep.
    rewrite (SysStep.swrap32_small (n - av)) by lia.
    zstep. zstep. rewrite !(Z.mod_small (n - av)) by lia. zstep. zstep.
     
    shz_rd SZ 14. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV CPOS CSK) as (KE & KD & KL)
    end.
    destruct RR as [R0 | R1]; subst r.
    -  
      zstep. if_false. zstep.
      destruct (Z.eq_dec skip (n - av)) as [E | NE].
      +  
        brF_f B0. clear B0. zstep. zstep. zstep. exact (KD eq_refl E).
      + brF_t B0. clear B0. exact (KL eq_refl NE).
    - zstep. if_true. exact (KE eq_refl).
  Qed.

   
  Lemma gzz_p632LnA : forall (RNG : footprint) (Q : machine_state -> Prop) (p inb sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j : list byte) (w8 w16 av0 ni0 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s9 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 144) 144 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 144 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 144 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 144)
      (gzz_frameL j w8 w16 (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 144) [C4 av0] ->
    rw_cells psegsAS m (p + 136) [C8 ni0] ->
    rw_cells psegsAS m (p + 48) [C8 (wz inb)] ->
    (forall m' : mem,
       munch [(p + 144, p + 148); (p + 136, p + 144)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 144)
         (gzz_frameL j w8 w16 (wz (p + 136)) (shadow_of (p + 40)) x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAS m' (p + 144) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 136) [C8 (wz inb)] ->
       rw_cells psegsAS m' (p + 48) [C8 (wz inb)] ->
       evtF psegsAS RNG Q
         (gzz_ms ra sp gp tp t0 t1 t2 p (wz (p + 136)) (wz (-1)) a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5
            s6 s7 (wz (shadow_of p + 18)) s9 (wz (shadow_of p + 6)) (wz (shadow_of p + 17)) t3 t4 t5 t6
            F GZZ_676 fc m')) ->
    evtF psegsAS RNG Q
      (gzz_ms ra sp gp tp t0 t1 t2 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (p + 144)) (wz (p + 48)) s4 s5 s6 s7
         (wz (shadow_of p + 18)) s9 (wz (shadow_of p + 6)) (wz (shadow_of p + 17)) t3 t4 t5 t6 F GZZ_632 fc m).
  Proof.
    intros RNG Q p inb sp m F fc j w8 w16 av0 ni0 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s9 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAV CNI CIN K.
    unfold gzz_ms, GZZ_632, GZZ_676, gzz_frameL in *.
    pose proof (munch_refl [(p + 144, p + 148); (p + 136, p + 144)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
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
End GzZeroWalkNA.
