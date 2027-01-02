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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import GzCompPfAU GzCompPf2AU GzCompPf3AU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation wz z := (Z_to_bv 64 z).

Definition GZC_1044 : Z := (addr! (AddrAUS.f_gz_comp + 1044)).   
Definition GZC_1272 : Z := (addr! (AddrAUS.f_gz_comp + 1272)).   

 
Definition gzc_frameL (w0 w8 w16 w24 w32 w40 w48 w56 w64 w72 w80 w88 w96 w104 w112 w120 w128 w136 w144 w152 w160 : word)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : list cell :=
  [C8 w0; C8 w8; C8 w16; C8 w24; C8 w32; C8 w40; C8 w48; C8 w56; C8 w64; C8 w72; C8 w80; C8 w88; C8 w96; C8 w104;
   C8 w112; C8 w120; C8 w128; C8 w136; C8 w144; C8 w152; C8 w160;
   C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1].

 
Local Ltac gzc984_tail SZ xn nout KS KE W :=
  shz_rd SZ 20; zstep; zstep; if_false; shz_rd SZ 1; zstep; zstep; if_false; zstep; zstep; zstep;
  let LT := fresh "LT" in let GE := fresh "GE" in let B := fresh "B" in
  destruct (Z_lt_dec xn nout) as [LT | GE];
  [ brF_f B; clear B; zstep; exact (KE W LT _ _)
  | brF_t B; clear B; exact (KS W ltac:(lia) _ _) ].

Section GzCompPf4AU.
  Context {rc : runConstT}.

   
  Lemma gzc_p772AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl : word) (ja jb j2 : list byte) (w40 w128 : word)
      (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s9 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    mem_inv psegsAUS m -> sp <= 2 ^ 47 -> HIGHMEM_LO <= sp - 272 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 272) (gzc_frameH40 ja w40 jb fl w128 j2 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
    rw_cells psegsAUS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    (forall (m' : mem) (w0 w8 w16 w24 y11 y12 y13 y14 : word),
       munch [(sp - 272, sp)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (sp - 272)
         (gzc_frameL w0 w8 w16 w24 (wz (p + 104)) w40 s9 (wz (shadow_of p + 13)) (wz (shadow_of p + 7)) (wz (p + 56))
            (wz (shadow_of p + 5)) (wz (p + 40)) (wz (shadow_of p + 21)) (wz (p + 168)) (wz 0) fl w128
            (wz (2 ^ 31 - 1)) (wz (p + 28)) (wz (shadow_of p + 9)) (wz (p + 76))
            x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27) ->
       rw_cells psegsAUS m' (p + 168) [C4 (wz ao)] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 (wz ao) y11 y12 y13 y14 (wz SHB) (wz (p + 56)) a7
            (wz (2 ^ 31)) (wz SHB) (wz p) fl (wz (shadow_of p + 3)) (wz (shadow_of p + 20)) (wz (p + 8))
            (wz (p + 160)) (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6 F GZC_984 fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_ms1 ra sp gp tp t0 t1 t2 (wz (p + 104)) s1 p a0 a1 a2 a3 a4 a5 a6 a7 (wz (shadow_of p + 13)) s3 fl
         s9 s10 s11 t3 t4 t5 t6 F GZC_772 fc m).
  Proof.
    intros RNG Q p ao sp m F fc fl ja jb j2 w40 w128 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
      ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s3 s9 s10 s11 t3 t4 t5 t6
      RIMG RSTK MI SPH SPL P0 (AL & SZ & RV) (FP & FPS) SEP FR CAO AOR K.
    unfold gzc_ms1, gzc_any, GZC_772, GZC_984, gzc_frameH40, gzc_frameL in *.
    pose proof (munch_refl [(sp - 272, sp)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    pose proof (shadow_blk_below p (sp - 272) P0 RV SPL) as SV1.
    unfold shadow_of in K |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia.
     
    zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. vsh p 168 SV ESV.
     
    shz_rd SZ 21. zstep. zstep. zstep. zstep. if_false.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. rewrite (sx32_small ao) by lia.
    

    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. vsh p 160 SV ESV. zstep. vsh p 8 SV ESV. zstep. vsh p 76 SV ESV. zstep.
     
    zstep. zstep. zstep. vsh p 28 SV ESV.
     
    zstep. zstep. zstep. zstep. zstep.
     
    zstep. vsh p 56 SV ESV. zstep. zstep. zstep.
    eapply K; [exact MU | exact WM | exact MI | gz_blk_close AL SZ RV ESV | exact FR | exact CAO].
  Qed.

  

  Lemma gzc_p984AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao flush ret nout xn sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32)
      (ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 160) 8 ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    rw_cells psegsAUS m (sp - 160) [C8 (wz ret)] -> - 2 ^ 31 <= ret < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 160) [C8 (wz nout)] -> 0 <= nout < 2 ^ 64 ->
    rw_cells psegsAUS m (p + 8) [C8 (wz xn)] -> 0 <= xn < 2 ^ 64 ->
    0 <= ao < 2 ^ 31 -> 0 <= flush <= 5 ->
    (ao <> 0 -> (flush = 0 \/ (flush = 4 /\ ret <> 1)) -> forall y10 y11 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz flush) s6
          (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6 F GZC_1376 fc m)) ->
    ((ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))) -> nout <= xn -> forall y10 y11 : word,
       evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 (wz nout) (wz xn) s6
          (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6 F GZC_1272 fc m)) ->
    ((ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))) -> xn < nout -> forall y10 y11 : word,
       evtF psegsAUS RNG Q
       (gzc_any (wz GZC_1044) sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 y10 y11 a2 a3 a4 a5 a6 a7 s2 s3 (wz nout)
          (wz xn) s6 (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6
          F AddrAUS.f___errno_location fc m)) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 (wz ao) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 (wz flush) s6
         (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6 F GZC_984 fc m).
  Proof.
    intros RNG Q p ao flush ret nout xn sp m F fc ra gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s6 s10 s11
      t3 t4 t5 t6 RIMG RSL P0 (AL & SZ & RV) (FP & FPS) C112 RTR CNO NOR CXN XNR AOR FLR K0 KS KE.
    unfold gzc_any, GZC_984, GZC_1044, GZC_1272, GZC_1376 in *.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in K0, KS, KE |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 160) with (sp + -160) in * by lia.
     
    zstep.
    destruct (Z.eq_dec ao 0) as [A0 | A0].
    - brF_t B0. clear B0. gzc984_tail SZ xn nout KS KE (or_introl A0 : ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))).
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
             gzc984_tail SZ xn nout KS KE
               (or_intror (conj F0 (or_intror R1)) : ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))).
          -- brF_t B0. clear B0. exact (K0 A0 (or_intror (conj F4 R1)) _ _).
        * brF_t B0. clear B0.
          gzc984_tail SZ xn nout KS KE
            (or_intror (conj F0 (or_introl F4)) : ao = 0 \/ (flush <> 0 /\ (flush <> 4 \/ ret = 1))).
  Qed.

  

  Lemma gzc_p1272AU : forall (RNG : footprint) (Q : machine_state -> Prop) (p ao size outp sp : Z) (m : mem)
      (F : bvmap 5 word) (fc : bv 32) (fl no0 nx0 : word)
      (ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s10 s11 t3 t4 t5 t6 : word),
    rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) -> rng RNG (sp - 272) 272 ->
    mem_inv psegsAUS m ->
    0 < p -> gz_blkA m p -> gz_fpA RNG p ->
    (p + 248 <= sp - 272 \/ sp <= p) ->
    rw_cells psegsAUS m (sp - 176) [C8 (wz (shadow_of p + 21))] ->
    rw_cells psegsAUS m (sp - 168) [C8 (wz (p + 168))] ->
    rw_cells psegsAUS m (sp - 152) [C8 fl] ->
    rw_cells psegsAUS m (sp - 192) [C8 (wz (shadow_of p + 5))] ->
    rw_cells psegsAUS m (sp - 184) [C8 (wz (p + 40))] ->
    rw_cells psegsAUS m (sp - 208) [C8 (wz (shadow_of p + 7))] ->
    rw_cells psegsAUS m (sp - 200) [C8 (wz (p + 56))] ->
    rw_cells psegsAUS m (p + 168) [C4 (wz ao)] -> 0 <= ao < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 40) [C4 (wz size)] -> 0 <= size < 2 ^ 31 ->
    rw_cells psegsAUS m (p + 56) [C8 (wz outp)] ->
    rw_cells psegsAUS m (p + 160) [C8 no0] ->
    rw_cells psegsAUS m (p + 8) [C8 nx0] ->
    (ao <> 0 -> forall y10 : word, evtF psegsAUS RNG Q
       (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 y10 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 fl s6
          (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6
          F GZC_1376 fc m)) ->
    (ao = 0 -> forall (m' : mem) (y11 : word),
       munch [(p + 8, p + 16); (p + 160, p + 168); (p + 168, p + 172)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> gz_blkA m' p ->
       rw_cells psegsAUS m' (p + 168) [C4 (wz size)] ->
       rw_cells psegsAUS m' (p + 40) [C4 (wz size)] ->
       rw_cells psegsAUS m' (p + 56) [C8 (wz outp)] ->
       rw_cells psegsAUS m' (p + 160) [C8 (wz outp)] ->
       rw_cells psegsAUS m' (p + 8) [C8 (wz outp)] ->
       evtF psegsAUS RNG Q
         (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 (wz outp) y11 a2 a3 a4 a5 a6 a7 s2 s3 s4 fl s6
            (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) (wz (p + 168)) (wz (shadow_of p + 21)) t3 t4 t5 t6
            F GZC_1376 fc m')) ->
    evtF psegsAUS RNG Q
      (gzc_any ra sp gp tp t0 t1 t2 (wz (shadow_of p + 1)) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
         (wz (shadow_of p + 20)) (wz (p + 8)) (wz (p + 160)) s10 s11 t3 t4 t5 t6 F GZC_1272 fc m).
  Proof.
    intros RNG Q p ao size outp sp m F fc fl no0 nx0 ra gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6
      s10 s11 t3 t4 t5 t6 RIMG RSTK MI P0 (AL & SZ & RV) (FP & FPS) SEP C96 C104 C120 C80 C88 C64 C72
      CAO AOR CSZ SZR COUT CNO CNX K1 K0.
    unfold gzc_any, GZC_1272, GZC_1376 in *.
    pose proof (munch_refl [(p + 8, p + 16); (p + 160, p + 168); (p + 168, p + 172)] m) as MU. pose proof (wmono_refl psegsAUS m) as WM.
    gz_blk_open p P0 AL SZ RV FPS.
    unfold shadow_of in C96, C80, C64, K0, K1 |- *.
    set (SV := Z.shiftr p 3 + SHB) in *. assert (ESV : id (SV = Z.shiftr p 3 + SHB)) by reflexivity. clearbody SV.
    replace (sp - 272) with (sp + -272) in * by lia. replace (sp - 176) with (sp + -176) in * by lia.
    replace (sp - 168) with (sp + -168) in * by lia. replace (sp - 152) with (sp + -152) in * by lia.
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

End GzCompPf4AU.
