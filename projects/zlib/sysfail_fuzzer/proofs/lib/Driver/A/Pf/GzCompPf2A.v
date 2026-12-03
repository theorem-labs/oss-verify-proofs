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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import GzCompPfA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_516 : Z := (addr! (AddrAS.f_gz_comp + 516)).     
Definition GZC_588 : Z := (addr! (AddrAS.f_gz_comp + 588)).     
Definition GZC_608 : Z := (addr! (AddrAS.f_gz_comp + 608)).     
Definition GZC_676 : Z := (addr! (AddrAS.f_gz_comp + 676)).     
Definition GZC_688 : Z := (addr! (AddrAS.f_gz_comp + 688)).     
Definition GZC_1448 : Z := (addr! (AddrAS.f_gz_comp + 1448)).   
Definition GZC_1468 : Z := (addr! (AddrAS.f_gz_comp + 1468)).   
Definition GZC_1616 : Z := (addr! (AddrAS.f_gz_comp + 1616)).   
Definition GZC_1636 : Z := (addr! (AddrAS.f_gz_comp + 1636)).   
Definition GZC_1640 : Z := (addr! (AddrAS.f_gz_comp + 1640)).   
Definition GZC_1660 : Z := (addr! (AddrAS.f_gz_comp + 1660)).   

 
Definition gzc_frame56 (j1 : list byte) (w56 : word) (j2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 56 j1; C8 w56; CB 120 j2; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9;
   C8 x8; C8 x1].

Section GzCompPf2A.
  Context {rc : runConstT}.

  

  Lemma gzc_p484A : forall (RNG : footprint) (Q : machine_state -> Prop) (p w108 sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word) (j : list byte)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 288 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 288) (gzc_frame j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAS m (p + 108) [C4 (wz w108)] -> 0 <= w108 < 2 ^ 31 ->
    (forall (m' : mem) (j1 j2 : list byte),
       munch [(sp - 288, sp)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (sp - 288)
         (gzc_frame56 j1 (wz (p + 108)) j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAS m' (p + 108) [C4 (wz w108)] ->
       (w108 = 0 -> forall y10 y11 y12 : word, evtF psegsAS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s5 (wz (shadow_of p + 13)) s11
             t3 t4 t5 t6 F GZC_608 fc m')) /\
       (w108 <> 0 -> forall y10 y11 y12 : word, evtF psegsAS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s5 (wz (shadow_of p + 13)) s11
             t3 t4 t5 t6 F GZC_516 fc m'))) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p fl a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
         F GZC_484 fc m).
  Proof.
    intros RNG Q p w108 sp m F fc fl j x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s8 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CW WR K.
    unfold gzc_ms1, gzc_any, GZC_484, GZC_516, GZC_608, gzc_frame, gzc_frame56 in *.
    pose proof (munch_refl [(sp - 288, sp)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 288) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia.
     
    zstep. zstep. zstep. vsh p 108 SV ESV. shz_rd SZ 13. zstep. zstep. if_false.
    zstep. zstep. rewrite (sx32_small w108) by lia. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' _ _ MU WM MI ltac:(gz_blk_close AL SZ RV ESV) FR CW) as (K0 & K1)
    end.
    destruct (Z.eq_dec w108 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _ _ _).
    - brF_f B0. clear B0. exact (K1 NE _ _ _).
  Qed.

  

  Lemma gzc_p516A : forall (RNG : footprint) (Q : machine_state -> Prop) (p flush avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (w0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 108) [C4 w0] ->
    rw_cells psegsAS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    0 <= flush <= 5 ->
    (flush = 4 -> avail = 0 -> forall (m' : mem) (y10 : word),
       munch [(p + 108, p + 112); (p + 144, p + 148)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 108) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 144) [C4 (wz avail)] ->
       evtF psegsAS RNG Q
         (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p (wz flush) y10 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
            (wz (p + 144)) s5 (wz (shadow_of p + 13)) s11 t3 t4 t5 t6 F GZC_608 fc m')) ->
    (flush <> 4 \/ avail <> 0 -> forall m' : mem,
       munch [(p + 108, p + 112); (p + 144, p + 148)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 108) [C4 (wz 0)] ->
       rw_cells psegsAS m' (p + 144) [C4 (wz 0)] ->
       evtF psegsAS RNG Q
         (gzc_ms1 (wz GZC_588) sp gp tp t0 t1 t2 (wz avail) s1 p (wz flush) (wz p) (wz 4) a2 a3 a4 a5 a6 a7
            (wz (shadow_of p + 18)) (wz (p + 144)) s5 (wz (shadow_of p + 13)) s11 t3 t4 t5 t6
            F AddrAS.f_gz_comp fc m')) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p (wz flush) a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 (wz (shadow_of p + 13)) s11
         t3 t4 t5 t6 F GZC_516 fc m).
  Proof.
    intros RNG Q p flush avail sp m F fc w0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CW CAV AVR FLR K0 K1.
    unfold gzc_ms1, gzc_any, GZC_516, GZC_588, GZC_608 in *.
    pose proof (munch_refl [(p + 108, p + 112); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 13. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
     
    zstep. rewrite (sx32_small avail) by lia. zstep. zstep.
    destruct (Z.eq_dec flush 4) as [F4 | F4].
    - brF_f B0. clear B0.
       
      zstep.
      destruct (Z.eq_dec avail 0) as [A0 | A0].
      + brF_t B0. clear B0.
        eapply (K0 F4 A0); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CW | exact CAV].
      +  
        brF_f B0. clear B0.
        shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
        eapply (K1 (or_intror A0)); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CW
                                    | exact CAV].
    - brF_t B0. clear B0.
      shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep. zstep. zstep.
      eapply (K1 (or_introl F4)); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CW
                                  | exact CAV].
  Qed.

  

  Lemma gzc_p588A : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl av0 : word)
      (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s5 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 144) [C4 av0] ->
    (r = 0 \/ r = -1) ->
    (forall m' : mem,
       munch [(p + 144, p + 148)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 144) [C4 (wz avail)] ->
       (r = -1 -> forall y11 : word, evtF psegsAS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p fl (wz r) y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
             (wz (p + 144)) (wz (-1)) s8 s11 t3 t4 t5 t6 F GZC_1712 fc m')) /\
       (r = 0 -> forall y11 : word, evtF psegsAS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p fl (wz r) y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
             (wz (p + 144)) (wz (-1)) s8 s11 t3 t4 t5 t6 F GZC_608 fc m'))) ->
    evtF psegsAS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p fl (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
         (wz (p + 144)) s5 s8 s11 t3 t4 t5 t6 F GZC_588 fc m).
  Proof.
    intros RNG Q p avail r sp m F fc fl av0 ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s5 s8 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV RR K.
    unfold gzc_ms1, gzc_any, GZC_588, GZC_608, GZC_1712 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 18. zstep. zstep. if_false. zstep. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' MU WM MI ltac:(gz_blk_close AL SZ RV ESV) CAV) as (KE & KO)
    end.
    destruct RR as [R0 | R1]; subst r.
    - zstep. if_false. exact (KO eq_refl _).
    - zstep. if_true. exact (KE eq_refl _).
  Qed.

   
  Lemma gzc_p676A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (r0 : word)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (p + 104) [C4 r0] ->
    (forall (m' : mem) (y10 : word),
       munch [(p + 104, p + 108)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 104) [C4 (wz 0)] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 y10 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3 s4 s5 s6
            s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_688 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3 s4 s5 s6 s7
         s8 s9 s10 s11 t3 t4 t5 t6 F GZC_676 fc m).
  Proof.
    intros RNG Q p sp m F fc r0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CR K.
    unfold gzc_any, GZC_676, GZC_688 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 13. zstep. zstep. if_false. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR].
  Qed.

  

  Lemma gzc_p1640A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 160) 8 ->
    rw_cells psegsAS m (sp - 160) [C8 (wz p)] ->
    evtF psegsAS RNG Q
      (gzc_any (wz GZC_1660) sp gp tp t0 t1 t2 s0 s1 (wz p) (wz (-2)) (wz AddrAS.d_gzwrite____str__6) a3 a4 a5 a6 a7
         s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F AddrAS.f_gz_error fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1640 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSL CP K.
    unfold gzc_any, GZC_1640, GZC_1660 in *.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 160) with (sp + -160) in * by lia.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gzc_p1660A : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz (-1)) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1712 fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1660 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1660, GZC_1712 in *.
     
    zstep. zstep. exact K.
  Qed.

  

  Lemma gzc_p1448A : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 160) 8 ->
    rw_cells psegsAS m (sp - 160) [C8 (wz p)] ->
    evtF psegsAS RNG Q
      (gzc_any (wz GZC_1468) sp gp tp t0 t1 t2 s0 s1 (wz p) (wz (-1)) a0 a3 a4 a5 a6 a7 s2 s3 s4 (wz (-1)) s6 s7 s8
         s9 s10 s11 t3 t4 t5 t6 F AddrAS.f_gz_error fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1448 fc m).
  Proof.
    intros RNG Q p sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
      t3 t4 t5 t6 RIMG RSL CP K.
    unfold gzc_any, GZC_1448, GZC_1468 in *.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 160) with (sp + -160) in * by lia.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

  

  Lemma gzc_p1616A : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzc_any (wz GZC_1636) sp gp tp t0 t1 t2 s0 s1 s0 (wz (-1)) a0 a3 a4 a5 a6 a7 s2 s3 s4 (wz (-1)) s6 s7 s8
         s9 s10 s11 t3 t4 t5 t6 F AddrAS.f_gz_error fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1616 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1616, GZC_1636 in *.
     
    zstep. zstep. zstep. zstep. zstep.
    exact K.
  Qed.

   
  Lemma gzc_p1468A : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1712 fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1468 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1468, GZC_1712 in *.
    zstep. exact K.
  Qed.

  Lemma gzc_p1636A : forall (RNG : footprint) (Q : machine_state -> Prop) (sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1712 fc m) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F GZC_1636 fc m).
  Proof.
    intros RNG Q sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG K.
    unfold gzc_any, GZC_1636, GZC_1712 in *.
    zstep. exact K.
  Qed.

End GzCompPf2A.
