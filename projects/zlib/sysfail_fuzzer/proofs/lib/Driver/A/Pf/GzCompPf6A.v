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

Definition GZC_972 : Z := (addr! (AddrAS.f_gz_comp + 972)).     
Definition GZC_1168 : Z := (addr! (AddrAS.f_gz_comp + 1168)).   

 
Local Ltac gzc912_tail SZ xn nout KS KE W :=
  shz_rd SZ 20; zstep; zstep; if_false; shz_rd SZ 1; zstep; zstep; if_false; zstep; zstep; zstep;
  let LT := fresh "LT" in let GE := fresh "GE" in let B := fresh "B" in
  destruct (Z_lt_dec xn nout) as [LT | GE];
  [ brF_f B; clear B; zstep; exact (KE W LT _ _)
  | brF_t B; clear B; exact (KS W ltac:(lia) _ _) ].

Section GzCompPf6A.
  Context {rc : runConstT}.

  

  Lemma gzc_p912A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao flush ret nout xn sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 136) 8 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAS m (sp - 136) [C8 (wz ret)] -> - 2 ^ 31 <= ret < 2 ^ 31 ->
    rw_cells psegsAS m (p + 160) [C8 (wz nout)] -> 0 <= nout < 2 ^ 64 ->
    rw_cells psegsAS m (p + 8) [C8 (wz xn)] -> 0 <= xn < 2 ^ 64 ->
    0 <= ao < 2 ^ 31 -> 0 <= flush <= 5 ->
    (ao <> 0 -> (flush = 0 \/ (flush = 4 /\ ret <> 1)) -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3 s4
          s5 s6 (wz (p + 160)) s8 (wz (p + 8)) (wz flush) s11 t3 t4 t5 t6 F GZC_1272 fc m)) ->
    ((ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))) -> nout <= xn -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 y10 y11 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3 s4
          (wz xn) (wz nout) (wz (p + 160)) s8 (wz (p + 8)) (wz flush) s11 t3 t4 t5 t6 F GZC_1168 fc m)) ->
    ((ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))) -> xn < nout -> forall y10 y11 : word, evtF psegsAS RNG Q
       (gzc_any (wz GZC_972) sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 y10 y11 a2 a3 a4 a5 a6 a7
          (wz (shadow_of p + 1)) s3 s4 (wz xn) (wz nout) (wz (p + 160)) s8 (wz (p + 8)) (wz flush) s11 t3 t4 t5 t6
          F AddrAS.f___errno_location fc m)) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 (wz ao) a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3 s4
         s5 s6 (wz (p + 160)) s8 (wz (p + 8)) (wz flush) s11 t3 t4 t5 t6 F GZC_912 fc m).
  Proof.
    intros RNG Q p ao flush ret nout xn sp m F fc ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s11
      t3 t4 t5 t6 RIMG RSL P0 (AL & SZ & RV) (FP & FPS) C152 RTR CNO NOR CXN XNR AOR FLR K0 KS KE.
    unfold gzc_any, GZC_912, GZC_972, GZC_1168, GZC_1272 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, KS, KE |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 136) with (sp + -136) in * by lia.
     
    zstep.
    destruct (Z.eq_dec ao 0) as [A0 | A0].
    - brF_t B0. clear B0. gzc912_tail SZ xn nout KS KE (or_introl A0 : ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))).
    -  
      brF_f B0. clear B0. zstep.
      destruct (Z.eq_dec flush 0) as [F0 | F0].
      + brF_t B0. clear B0. exact (K0 A0 (or_introl F0) _ _).
      +  
        brF_f B0. clear B0. zstep. zstep.
        destruct (Z.eq_dec flush 4) as [F4 | F4].
        *  
          brF_f B0. clear B0. zstep. zstep. zstep.
          destruct (Z.eq_dec ret 1) as [R1 | R1].
          -- brF_f B0. clear B0.
             gzc912_tail SZ xn nout KS KE
               (or_intror (conj F0 (or_intror R1)) : ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))).
          -- brF_t B0. clear B0. exact (K0 A0 (or_intror (conj F4 R1)) _ _).
        * brF_t B0. clear B0.
          gzc912_tail SZ xn nout KS KE
            (or_intror (conj F0 (or_introl F4)) : ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))).
  Qed.

  

  Lemma gzc_p1168A : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao size outp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl no0 nx0 : word)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAS.img_lo (AddrAS.img_hi - AddrAS.img_lo) -> rng RNG (sp - 288) 288 ->
    mem_inv psegsAS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 288 \/ sp <= p) ->
    rw_cells psegsAS m (sp - 152) [C8 (wz (shadow_of p + 21))] ->
    rw_cells psegsAS m (sp - 168) [C8 (wz (p + 168))] ->
    rw_cells psegsAS m (sp - 144) [C8 fl] ->
    rw_cells psegsAS m (sp - 192) [C8 (wz (shadow_of p + 5))] ->
    rw_cells psegsAS m (sp - 184) [C8 (wz (p + 40))] ->
    rw_cells psegsAS m (sp - 208) [C8 (wz (shadow_of p + 7))] ->
    rw_cells psegsAS m (sp - 200) [C8 (wz (p + 56))] ->
    rw_cells psegsAS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    rw_cells psegsAS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    rw_cells psegsAS m (p + 56) [C8 (wz outp)] ->
    rw_cells psegsAS m (p + 160) [C8 no0] ->
    rw_cells psegsAS m (p + 8) [C8 nx0] ->
    (ao <> 0 -> forall y10 : word, evtF psegsAS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 y10 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3 s4
          s5 (wz (shadow_of p + 21)) (wz (p + 160)) s8 (wz (p + 8)) fl (wz (p + 168)) t3 t4 t5 t6
          F GZC_1272 fc m)) ->
    (ao = 0 -> forall (m' : mem) (y11 : word),
       munch [(p + 8, p + 16); (p + 160, p + 168); (p + 168, p + 172)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> gz_blkA m' p ->
       rw_cells psegsAS m' (p + 168) [C4 (wz size)] ->
       rw_cells psegsAS m' (p + 40) [C4 (wz size)] ->
       rw_cells psegsAS m' (p + 56) [C8 (wz outp)] ->
       rw_cells psegsAS m' (p + 160) [C8 (wz outp)] ->
       rw_cells psegsAS m' (p + 8) [C8 (wz outp)] ->
       evtF psegsAS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 (wz outp) y11 a2 a3 a4 a5 a6 a7
            (wz (shadow_of p + 1)) s3 s4 s5 (wz (shadow_of p + 21)) (wz (p + 160)) s8 (wz (p + 8)) fl (wz (p + 168))
            t3 t4 t5 t6 F GZC_1272 fc m')) ->
    evtF psegsAS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 20)) s1 a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 1)) s3 s4 s5
         s6 (wz (p + 160)) s8 (wz (p + 8)) s10 s11 t3 t4 t5 t6 F GZC_1168 fc m).
  Proof.
    intros RNG Q p ao size outp sp m F fc fl no0 nx0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s4 s5 s6 s8
      s10 s11 t3 t4 t5 t6 RIMG RSTK MI P0 (AL & SZ & RV) (FP & FPS) SEP C136 C120 C144 C96 C104 C80 C88
      CAO AOR CSZ SZR COUT CNO CNX K1 K0.
    unfold gzc_any, GZC_1168, GZC_1272 in *.
    pose proof (munch_refl [(p + 8, p + 16); (p + 160, p + 168); (p + 168, p + 172)] m) as MU. pose proof (wmono_refl psegsAS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in C136, C96, C80, K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 288) with (sp + -288) in * by lia. replace (sp - 152) with (sp + -152) in * by lia.
    replace (sp - 168) with (sp + -168) in * by lia. replace (sp - 144) with (sp + -144) in * by lia.
    replace (sp - 192) with (sp + -192) in * by lia. replace (sp - 184) with (sp + -184) in * by lia.
    replace (sp - 208) with (sp + -208) in * by lia. replace (sp - 200) with (sp + -200) in * by lia.
    

    zstep. shz_rd SZ 21. zstep. zstep. if_false. zstep. zstep. rewrite (sx32_small ao) by lia. zstep. zstep.
    destruct (Z.eq_dec ao 0) as [A0 | A0].
    - brF_f B0. clear B0.
      

      zstep. shz_rd SZ 5. zstep. zstep. if_false. shz_rd SZ 21. zstep. zstep. zstep.
      rewrite (sx32_small size) by lia. zstep. if_false. zstep.
       
      zstep. shz_rd SZ 7. zstep. zstep. if_false. shz_rd SZ 20. zstep. zstep. if_false.
       
      zstep. zstep. zstep. shz_rd SZ 1. zstep. zstep. if_false. zstep.
      eapply (K0 A0); [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact CAO | exact CSZ
                      | exact COUT | exact CNO | exact CNX].
    - brF_t B0. clear B0. exact (K1 A0 _).
  Qed.

End GzCompPf6A.
