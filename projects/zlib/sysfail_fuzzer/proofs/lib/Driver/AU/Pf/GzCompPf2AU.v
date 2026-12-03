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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_592 : Z := (addr! (AddrAUS.f_gz_comp + 592)).     
Definition GZC_668 : Z := (addr! (AddrAUS.f_gz_comp + 668)).     
Definition GZC_688 : Z := (addr! (AddrAUS.f_gz_comp + 688)).     
Definition GZC_760 : Z := (addr! (AddrAUS.f_gz_comp + 760)).     
Definition GZC_772 : Z := (addr! (AddrAUS.f_gz_comp + 772)).     

 
Definition gzc_frameH40 (ja : list byte) (w40 : word) (jb : list byte) (w120 w128 : word) (j2 : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [CB 40 ja; C8 w40; CB 72 jb; C8 w120; C8 w128; CB 32 j2;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Lemma lor_lt_pow2 : forall a b n, 0 <= a < 2 ^ n -> 0 <= b < 2 ^ n -> 0 < n -> 0 <= Z.lor a b < 2 ^ n.
Proof.
  intros a b n Ha Hb Hn.
  assert (N0 : 0 <= Z.lor a b) by (apply Z.lor_nonneg; lia).
  split; [exact N0|].
  destruct (Z.eq_dec (Z.lor a b) 0) as [E | NE]; [rewrite E; lia|].
  apply Z.log2_lt_pow2; [lia|]. rewrite Z.log2_lor by lia.
  apply Z.max_lub_lt.
  - destruct (Z.eq_dec a 0) as [-> | A0]; [cbn; lia | apply Z.log2_lt_pow2; lia].
  - destruct (Z.eq_dec b 0) as [-> | B0]; [cbn; lia | apply Z.log2_lt_pow2; lia].
Qed.

Lemma lor_nonzero : forall a b, (a <> 0 \/ b <> 0) -> Z.lor a b <> 0.
Proof. intros a b H E. apply Z.lor_eq_0_iff in E. lia. Qed.

Section GzCompPf2AU.
  Context {rc : runConstT}.

  

  Lemma gzc_p560AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p w108 sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (j1 j2 : list byte) (w120 w128 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 272) (gzc_frameH j1 w120 w128 j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 108) [C4 (wz w108)] -> 0 <= w108 < 2 ^ 31 ->
    (forall (m' : mem) (ja jb : list byte),
       munch [(sp - 272, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 272)
         (gzc_frameH40 ja (wz (p + 108)) jb w120 w128 j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 108) [C4 (wz w108)] ->
       (w108 = 0 -> forall y10 y11 y12 : word, evtF psegsAUS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s5 (wz (shadow_of p + 13)) s10 s11
             t3 t4 t5 t6 F GZC_688 fc m')) /\
       (w108 <> 0 -> forall y10 y11 y12 : word, evtF psegsAUS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p y10 y11 y12 a3 a4 a5 a6 a7 s2 s3 s5 (wz (shadow_of p + 13)) s10 s11
             t3 t4 t5 t6 F GZC_592 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
         F GZC_560 fc m).
  Proof.
    intros RNG Q p w108 sp m F fc j1 j2 w120 w128 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CW WR K.
    unfold gzc_ms1, gzc_any, GZC_560, GZC_592, GZC_688, gzc_frameH, gzc_frameH40 in *.
    pose proof (munch_refl [(sp - 272, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia.
     
    zstep. zstep. zstep. vsh p 108 SV ESV. shz_rd SZ 13. zstep. zstep. if_false.
    zstep. zstep. rewrite (sx32_small w108) by lia. zstep.
    lazymatch type of MU with munch _ _ ?m' =>
      destruct (K m' _ _ MU WM MI ltac:(gz_blk_close AL SZ RV ESV) FR CW) as (K0 & K1)
    end.
    destruct (Z.eq_dec w108 0) as [E | NE].
    - brF_t B0. clear B0. exact (K0 E _ _ _).
    - brF_f B0. clear B0. exact (K1 NE _ _ _).
  Qed.

  

  Lemma gzc_p592AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p flush avail sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (w0 : word)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 152) 8 ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 152) [C8 (wz flush)] -> 0 <= flush <= 5 ->
    rw_cells psegsAUS m (p + 108) [C4 w0] ->
    rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    (flush = 4 -> avail = 0 -> forall (m' : mem) (y10 : word),
       munch [(p + 108, p + 112); (p + 144, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 108) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz avail)] ->
       evtF psegsAUS RNG Q
         (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p y10 a1 (wz flush) a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
            (wz (p + 144)) s5 (wz (shadow_of p + 13)) s10 s11 t3 t4 t5 t6 F GZC_688 fc m')) ->
    (flush <> 4 \/ avail <> 0 -> forall m' : mem,
       munch [(p + 108, p + 112); (p + 144, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 108) [C4 (wz 0)] ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q
         (gzc_ms1 (wz GZC_668) sp gp tp t0 t1 t2 (wz avail) s1 p (wz p) (wz 4) (wz flush) a3 a4 a5 a6 a7
            (wz (shadow_of p + 18)) (wz (p + 144)) s5 (wz (shadow_of p + 13)) s10 s11 t3 t4 t5 t6
            F AddrAUS.f_gz_comp fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 (wz (shadow_of p + 13)) s10 s11
         t3 t4 t5 t6 F GZC_592 fc m).
  Proof.
    intros RNG Q p flush avail sp m F fc w0 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s10 s11 t3 t4 t5 t6
      RIMG RSL MI P0 (AL & SZ & RV) (FP & FPS) SEP C120 FLR CW CAV AVR K0 K1.
    unfold gzc_ms1, gzc_any, GZC_592, GZC_668, GZC_688 in *.
    pose proof (munch_refl [(p + 108, p + 112); (p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 152) with (sp + -152) in * by lia.
    

    shz_rd SZ 13. zstep. zstep. if_false. zstep.
    zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. zstep. if_false.
     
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

  

  Lemma gzc_p668AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p avail r sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (av0 : word)
      (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 144) [C4 av0] ->
    (r = 0 \/ r = -1) ->
    (forall m' : mem,
       munch [(p + 144, p + 148)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 144) [C4 (wz avail)] ->
       (r = -1 -> forall y11 : word, evtF psegsAUS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p (wz r) y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
             (wz (p + 144)) (wz (-1)) s9 s10 s11 t3 t4 t5 t6 F GZC_1808 fc m')) /\
       (r = 0 -> forall y11 : word, evtF psegsAUS RNG Q
          (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p (wz r) y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
             (wz (p + 144)) (wz (-1)) s9 s10 s11 t3 t4 t5 t6 F GZC_688 fc m'))) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 (wz avail) s1 p (wz r) a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 18))
         (wz (p + 144)) s5 s9 s10 s11 t3 t4 t5 t6 F GZC_668 fc m).
  Proof.
    intros RNG Q p avail r sp m F fc av0 ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s5 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CAV RR K.
    unfold gzc_ms1, gzc_any, GZC_668, GZC_688, GZC_1808 in *.
    pose proof (munch_refl [(p + 144, p + 148)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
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

  

  Lemma gzc_p688AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p reset avail flush sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 152) 8 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (sp - 152) [C8 (wz flush)] -> 0 <= flush <= 5 ->
    rw_cells psegsAUS m (p + 104) [C4 (wz reset)] -> 0 <= reset < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 144) [C4 (wz avail)] -> 0 <= avail < 2 ^ 31 ->
    (reset = 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 p y10 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3
          (wz flush) s9 s10 s11 t3 t4 t5 t6 F GZC_772 fc m)) ->
    (reset <> 0 -> avail = 0 -> flush = 0 -> forall y10 y11 : word, evtF psegsAUS RNG Q
       (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 p y10 y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3
          (wz flush) s9 s10 s11 t3 t4 t5 t6 F GZC_1804 fc m)) ->
    (reset <> 0 -> (avail <> 0 \/ flush <> 0) -> forall y11 : word, evtF psegsAUS RNG Q
       (gzc_ms1 (wz GZC_760) sp gp tp t0 t1 t2 (wz (p + 104)) s1 p s1 y11 a2 a3 a4 a5 a6 a7
          (wz (shadow_of p + 13)) s3 (wz flush) s9 s10 s11 t3 t4 t5 t6 F AddrAUS.f_deflateReset fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 s0 s1 p a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11 t3 t4 t5 t6
         F GZC_688 fc m).
  Proof.
    intros RNG Q p reset avail flush sp m F fc ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s5 s9 s10 s11
      t3 t4 t5 t6 RIMG RSL P0 (AL & SZ & RV) (FP & FPS) C120 FLR CRS RSR CAV AVR K0 KZ KR.
    unfold gzc_ms1, gzc_any, GZC_688, GZC_760, GZC_772, GZC_1804 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, KZ, KR |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 152) with (sp + -152) in * by lia.
    

    zstep. zstep. zstep. vsh p 104 SV ESV. shz_rd SZ 13. zstep. zstep. if_false.
    zstep. rewrite (sx32_small reset) by lia. zstep. zstep.
    destruct (Z.eq_dec reset 0) as [R0 | R0].
    - brF_t B0. clear B0. exact (K0 R0 _).
    - brF_f B0. clear B0.
       
      zstep. zstep. zstep. vsh p 144 SV ESV. shz_rd SZ 18. zstep. zstep. if_false.
      zstep. rewrite (sx32_small avail) by lia. zstep. zstep.
      destruct (Z.eq_dec avail 0) as [A0 | A0]; [destruct (Z.eq_dec flush 0) as [F0 | F0] |].
      + subst avail flush. if_true. exact (KZ R0 eq_refl eq_refl _ _).
      + pose proof (lor_lt_pow2 avail flush 31 ltac:(lia) ltac:(lia) ltac:(lia)) as LB.
        pose proof (lor_nonzero avail flush (or_intror F0)) as LN.
        set (L := Z.lor avail flush) in *.
         
        brF_f B0. clear B0. zstep. zstep. exact (KR R0 (or_intror F0) _).
      + pose proof (lor_lt_pow2 avail flush 31 ltac:(lia) ltac:(lia) ltac:(lia)) as LB.
        pose proof (lor_nonzero avail flush (or_introl A0)) as LN.
        set (L := Z.lor avail flush) in *.
        brF_f B0. clear B0. zstep. zstep. exact (KR R0 (or_introl A0) _).
  Qed.

   
  Lemma gzc_p760AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (r0 : word)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (p + 104) [C4 r0] ->
    (forall (m' : mem) (y10 : word),
       munch [(p + 104, p + 108)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 104) [C4 (wz 0)] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 y10 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3 s4 s5 s6
            s7 s8 s9 s10 s11 t3 t4 t5 t6 F GZC_772 fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3 s4 s5 s6 s7
         s8 s9 s10 s11 t3 t4 t5 t6 F GZC_760 fc m).
  Proof.
    intros RNG Q p sp m F fc r0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      RIMG MI P0 (AL & SZ & RV) (FP & FPS) CR K.
    unfold gzc_any, GZC_760, GZC_772 in *.
    pose proof (munch_refl [(p + 104, p + 108)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
     
    shz_rd SZ 13. zstep. zstep. if_false. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CR].
  Qed.

End GzCompPf2AU.
