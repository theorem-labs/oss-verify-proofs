(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdInitCellP.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdInitRawU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.    
Import ZdInitRawU(swrap_id32, negw_small, di_ok_facts, sllw_1, sllw_128, hshift_val, sllw_64,
  sx32_small, shl1_range, zx32_lbs, pbs_val, lbs_range, symend_val).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).



Lemma r30_runs_size : forall x y, Z.of_nat (cells_size [CB 2804 x; CB 2880 y]) = 5684.
Proof. intros x y. reflexivity. Qed.

Lemma r30_cut3 : forall segs m A pre x y post n,
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post) ->
  rw_cells segs m A pre /\ rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] /\ rw_cells segs m (A + n + 5684) post.
Proof.
  intros segs m A pre x y post n E H.
  apply (proj1 (Startup_kit.rw_cells_app segs m A pre _)) in H. destruct H as [H1 H]. rewrite E in H.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post) in H.
  apply (proj1 (Startup_kit.rw_cells_app segs m (A + n) _ post)) in H. destruct H as [H2 H3].
  rewrite r30_runs_size in H3.
  split; [exact H1|]. split; [exact H2| exact H3].
Qed.

Lemma r30_join3 : forall segs m A pre x y post n,
  rw_cells segs m A pre -> rw_cells segs m (A + n) [CB 2804 x; CB 2880 y] -> rw_cells segs m (A + n + 5684) post ->
  Z.of_nat (cells_size pre) = n ->
  rw_cells segs m A (pre ++ CB 2804 x :: CB 2880 y :: post).
Proof.
  intros segs m A pre x y post n H1 H2 H3 E.
  apply (proj2 (Startup_kit.rw_cells_app segs m A pre _)). split; [exact H1|]. rewrite E.
  change (CB 2804 x :: CB 2880 y :: post) with ([CB 2804 x; CB 2880 y] ++ post).
  apply (proj2 (Startup_kit.rw_cells_app segs m (A + n) _ post)). split; [exact H2|].
  rewrite r30_runs_size. exact H3.
Qed.

Local Ltac r30_pre l :=
  lazymatch l with
  | CB 2804 _ :: _ => constr:(@nil cell)
  | ?c :: ?t => let p := r30_pre t in constr:(c :: p)
  end.
Local Ltac r30_rest l :=
  lazymatch l with
  | CB 2804 ?x :: CB 2880 ?y :: ?t => constr:((x, y, t))
  | _ :: ?t => r30_rest t
  end.
Local Ltac r30_cut H :=
  lazymatch type of H with rw_cells ?sg ?mm ?A ?l =>
    let pre := r30_pre l in
    let r := r30_rest l in
    lazymatch r with (?x, ?y, ?post) =>
      let n := eval vm_compute in (Z.of_nat (cells_size pre)) in
      let k := eval vm_compute in (n + 5684) in
      let HL := fresh "R30L" in let HM := fresh "R30M" in let HH := fresh "R30H" in
      let MU := fresh "R30MU" in let WM := fresh "R30WM" in
      change l with (pre ++ CB 2804 x :: CB 2880 y :: post) in H;
      destruct (r30_cut3 sg mm A pre x y post n ltac:(vm_compute; reflexivity) H) as (HL & HM & HH);
      clear H;
      replace (A + n + 5684) with (A + k) in HH by lia;
      change (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y]) with (id (rw_cells sg mm (A + n) [CB 2804 x; CB 2880 y])) in HM;
      pose proof (munch_refl [(0, A + n); (A + k, 2^64)] mm) as MU;
      pose proof (wmono_refl sg mm) as WM
    end
  end.


Local Ltac r30_join H :=
  lazymatch goal with HM : id (rw_cells ?sg ?m0 (?A + ?n) [CB 2804 ?x; CB 2880 ?y]) |- _ =>
    let k := eval vm_compute in (n + 5684) in
    lazymatch goal with MU : munch [(0, A + n); (A + k, 2^64)] m0 ?mN |- _ =>
    lazymatch goal with WM : wmono sg m0 mN |- _ =>
    lazymatch goal with HL : rw_cells sg mN A _ |- _ =>
    lazymatch goal with HH : rw_cells sg mN (A + k) _ |- _ =>
      unfold id in HM;
      let M1 := fresh "R30M1" in
      pose proof (rw_cells_transport sg _ m0 mN (A + n) _ HM MU WM
                    ltac:(rewrite r30_runs_size; cbn [disjoint_from]; lia)) as M1;
      replace (A + k) with (A + n + 5684) in HH by lia;
      pose proof (r30_join3 sg mN A _ _ _ _ n HL M1 HH ltac:(vm_compute; reflexivity)) as H;
      cbn [app] in H;
      clear HL HM HH M1 MU
    end end end end
  end.

 
Definition zs_fresh : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook);
   C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].
 
Definition zs_msg0 : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 0); CB 8 (skipn 56 (repeat (Z_to_bv 8 0) 64));
   C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].



Definition di_frame (s8 : word) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

 
 



Lemma init2_seg0b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 : word)
    (pv lv w ml st0 wr f : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  rw_cells psegsS m pv zs_msg0 ->
  0 <= lv <= 9 -> 8 <= w <= 15 -> 1 <= ml <= 9 -> 0 <= st0 <= 4 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 0) ->
  (forall (t1' a3' a7' : word),
     evt psegsS Q
       (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968)
                a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) s4 (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x154))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1 t2 s0 s1 a0 (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 w) (Z_to_bv 64 ml)
             (Z_to_bv 64 st0) (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) (Z_to_bv 64 f) s2 s3 s4 (Z_to_bv 64 wr) s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0xf8))) fc None m (seg_rom psegsS)).
Proof.
  intros until f. intros PV0 PVH PV8 ZH LR WR MR SR FR F8 K. unfold zs_msg0 in ZH.
   
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
   
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B2. try clear B2.
   
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B3. try clear B3.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec w 8) as [W8|W8].
  - subst w. rewrite (F8 eq_refl). rewrite ?Z.land_0_r. zstep. br_f B4. try clear B4.
     
    do 9 zstep. apply K.
  - replace (Z.b2z (w + -8 <? 1)) with 0 by (destruct (Z.ltb_spec (w + -8) 1); [lia|reflexivity]).
    rewrite Z.land_0_l. zstep. br_f B4. try clear B4.
    do 9 zstep. apply K.
Qed.

 
 



Lemma init2_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv level wb ml st0 : Z),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m pv zs_fresh -> 0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
  -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
  di_bad level Z_DEFLATED wb ml st0 = false ->
  (forall (m1 : mem) (t1' a3' a7' : word),
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     rw_cells psegsS m1 pv zs_msg0 ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1
                (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968) a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 st0) (Z_to_bv 64 (di_level level)) s4 (Z_to_bv 64 (di_wrap wb)) (Z_to_bv 64 (di_wb wb))
                (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x154))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb)
             (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrPS.d_lit_zlib_version) (Z_to_bv 64 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflateInit2_) fc None m (seg_rom psegsS)).
Proof.
  intros until st0. intros MI ST LOSP ZS PV0 PVH PV8 PVS LR WR MR SR DB K.
  destruct (di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
  unfold di_frame in K. unfold zs_fresh in ZS. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  carve_frame 80%nat ST.
   
  do 12 zstep.
   
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. zstep. br_f B2. try clear B2.
   
  zstep. zstep. br_f B3. try clear B3.
   
  zstep. zstep. zstep. br_f B5. try clear B5.
  zstep. zstep. br_f B6. try clear B6.
   
  zstep. zstep.
  unfold di_level, di_wrap, di_wb in K, DLR, DWR, W8.
  destruct (Z.eq_dec level (-1)) as [L1|L1].
  -  
    br_t B7. try clear B7. zstep. zstep.
    rewrite (proj2 (Z.eqb_eq level Z_DEFAULT_COMPRESSION) L1) in K, DLR. cbv beta iota in K, DLR.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    +  
      br_f B8. try clear B8.
      zstep. zstep. br_f B9. try clear B9.
      zstep. zstep. rewrite negw_small by lia.
      zstep. zstep. zstep. br_t B10. try clear B10.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in K, DWR, W8. cbv beta iota in K, DWR, W8.
      eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 _ ml st0 0 1).
      all: try (exact ZS); try lia.
      intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
    + br_t B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      *  
        br_f B9. try clear B9.
        zstep. rewrite swrap_id32 by lia.
        zstep. zstep. zstep. zstep. br_t B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 _ ml st0 2 1).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
      *  
        br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
  - br_f B7. try clear B7.
    rewrite (proj2 (Z.eqb_neq level Z_DEFAULT_COMPRESSION) L1) in K, DLR. cbv beta iota in K, DLR.
    zstep.
    destruct (Z_lt_le_dec wb 0) as [WN|WP].
    + br_t B8. try clear B8.
      zstep. zstep. br_f B9. try clear B9.
      zstep. zstep. rewrite negw_small by lia.
      zstep. zstep. zstep. br_t B10. try clear B10.
      rewrite (proj2 (Z.ltb_lt wb 0) WN) in K, DWR, W8. cbv beta iota in K, DWR, W8.
      eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level _ ml st0 0 1).
      all: try (exact ZS); try lia.
      intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
    + br_f B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * br_f B9. try clear B9.
        zstep. rewrite swrap_id32 by lia.
        zstep. zstep. zstep. zstep. br_t B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level _ ml st0 2 1).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
      * br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ t1' a3' a7' MI ST FR ZS MU WM).
Qed.

 
 

Lemma init2_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' s6' s7' : word) (lo : Z) (s8' : word),
  stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame s8 ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  evt psegsS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegsS) /\ stk psegsS m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
             s7' s8' s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x308))) fc None m (seg_rom psegsS)).
Proof.
  intros until s8'. intros ST LOSP FR. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
   
  do 12 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

 
 

 
Definition di_pieces (b : list byte) : list cell :=
  [CB 8 (sl b 0 8); CB 4 (sl b 8 4); CB 4 (sl b 12 4); CB 8 (sl b 16 8); CB 8 (sl b 24 8); CB 16 (sl b 32 16);
   CB 4 (sl b 48 4); CB 4 (sl b 52 4); CB 8 (sl b 56 8); CB 8 (sl b 64 8); CB 1 (sl b 72 1); CB 7 (sl b 73 7);
   CB 4 (sl b 80 4); CB 4 (sl b 84 4); CB 4 (sl b 88 4); CB 4 (sl b 92 4); CB 8 (sl b 96 8); CB 8 (sl b 104 8);
   CB 8 (sl b 112 8); CB 8 (sl b 120 8); CB 4 (sl b 128 4); CB 4 (sl b 132 4); CB 4 (sl b 136 4); CB 4 (sl b 140 4);
   CB 4 (sl b 144 4); CB 48 (sl b 148 48); CB 4 (sl b 196 4); CB 4 (sl b 200 4);
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); CB 8 (sl b 5888 8); CB 4 (sl b 5896 4); CB 4 (sl b 5900 4); CB 4 (sl b 5904 4); CB 44 (sl b 5908 44);
   CB 8 (sl b 5952 8); CB 8 (sl b 5960 8)].



 
Lemma firstn_add' : forall {A} n m (l : list A), firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  induction n as [|n IH]; intros m l; [reflexivity|].
  destruct l as [|x l]; [destruct m; reflexivity|]. cbn. f_equal. apply IH.
Qed.

Lemma sl_cat : forall b o n o' k, o' = (o + n)%nat -> sl b o n ++ sl b o' k = sl b o (n + k).
Proof.
  intros b o n o' k ->. unfold sl. rewrite firstn_add'. f_equal. rewrite skipn_skipn.
  replace (n + o)%nat with (o + n)%nat by lia. reflexivity.
Qed.

Lemma di_pieces_split : forall (m : mem) S body, length body = 5968%nat ->
  rw_cells psegsS m S [CB 5968 body] -> rw_cells psegsS m S (di_pieces body).
Proof.
  intros m S body L H. eapply InitMem.rw_cells_recast; [exact H| | |].
  - unfold di_pieces. cbn [cells_wf cell_wf].
    repeat (split; [apply sl_len; rewrite L; apply Nat.leb_le; reflexivity|]). exact I.
  - unfold di_pieces. cbn [cells_bytes cbytes]. rewrite !app_nil_r.
    repeat (rewrite sl_cat by reflexivity).
    unfold sl. cbn [skipn]. apply firstn_all2. rewrite L. apply Nat.leb_le. reflexivity.
  - reflexivity.
Qed.

 
Ltac bfo K := first [br_f K; try clear K | idtac].
Ltac bto K := first [br_t K; try clear K | idtac].

 



 
Definition zs_st (S : Z) : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].

 
Definition di_x (b : list byte) (pv st wr wb9 ml : Z) (cPB cPBS cMT cWN cPR cHD cLV cSG cSB cLB cSE cHW : cell)
    : list cell :=
  [C8 (Z_to_bv 64 pv); C4 (Z_to_bv 64 st); CB 4 (sl b 12 4); cPB; cPBS; CB 16 (sl b 32 16);
   C4 (Z_to_bv 64 wr); CB 4 (sl b 52 4); CB 8 (sl b 56 8)  ;
   CB 8 (sl b 64 8); cMT; CB 7 (sl b 73 7);
   C4 (Z_to_bv 64 (Z.shiftl 1 wb9)); C4 (Z_to_bv 64 wb9); C4 (Z_to_bv 64 (Z.shiftl 1 wb9 + -1)); CB 4 (sl b 92 4);
   cWN; CB 8 (sl b 104 8); cPR; cHD; CB 4 (sl b 128 4);
   C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7))); C4 (Z_to_bv 64 (ml + 7)); C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 7) + -1));
   C4 (Z_to_bv 64 ((ml + 9) / 3)); CB 48 (sl b 148 48); cLV; cSG;
   CB 2804 (sl b 204 2804); CB 2880 (sl b 3008 2880); cSB;
   cLB; CB 4 (sl b 5900 4); cSE; CB 44 (sl b 5908 44); cHW; CB 8 (sl b 5960 8)].

 
Definition di_s1 (b : list byte) (pv wr wb9 ml : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (CB 8 (sl b 96 8)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).

 
Lemma init2_seg1_null : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo : Z) (fs8 : word),
  stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  evt psegsS (fun ms' => ms' = MS (mkR fra sp gp tp t0 t1 t2 fs0 fs1 (Z_to_bv 64 (-4)) a1 a2 a3 a4 a5 a6 a7
                                        fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc fra) fc None m (seg_rom psegsS) /\ stk psegsS m lo (bv_unsigned sp))
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))) fc None m (seg_rom psegsS)).
Proof.
  intros until fs8. intros ST LOSP FR.
   
  zstep. zstep. zstep. bto B0.
  exact (init2_ret m F fc fra sp gp tp t0 t1 t2 fs0 fs1 _ a1 a2 a3 a4 a5 a6 a7 fs2 fs3 fs4 fs5 fs6 fs7 fs8 s9 s10 s11 t3 t4 t5 t6
           ra s0 _ s2 s3 s4 s5 s6 s7 lo s8 ST LOSP FR).
Qed.



Lemma init2_seg1a : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a1 a2 a3 a4 a5 a6 a7 s4 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv S lv wr ml w wb9 st0 : Z),
  0 < S -> S + 2^13 <= 2^64 -> 8 <= w <= 15 -> wb9 = (if w =? 8 then 9 else w) ->
  evt psegsS Q
    (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x190))) sp gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S)
             (Z_to_bv 64 (S + 8)) (Z_to_bv 64 0) (Z_to_bv 64 5960) a3 a4 a5 a6 a7
             (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
             s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_memset) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 S) a1 a2 a3 a4 a5 a6 a7
           (Z_to_bv 64 st0) (Z_to_bv 64 lv) s4 (Z_to_bv 64 wr) (Z_to_bv 64 w) (Z_to_bv 64 ml) s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x158))) fc None m (seg_rom psegsS)).
Proof.
  intros until st0. intros S0 SH WR WB9 K.
   
  zstep. zstep. zstep. br_f B0. try clear B0.
   
  do 4 zstep. zstep.
  destruct (Z.eq_dec w 8) as [W8|W8].
  - br_f B1. try clear B1.
     
    zstep. do 5 zstep.
    assert (E9 : wb9 = 9) by (rewrite WB9, W8; reflexivity). rewrite E9 in K. exact K.
  - br_t B1. try clear B1.
    do 5 zstep.
    assert (EW : wb9 = w) by (rewrite WB9, (proj2 (Z.eqb_neq w 8) W8); reflexivity). rewrite EW in K. exact K.
Qed.



Lemma init2_seg1b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7 : word) (lo pv S lv wr ml wb9 st0 : Z) (body : list byte) (fs8 : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < S -> S + 2^13 <= 2^64 -> S mod 8 = 0 ->
  (pv + 112 <= S \/ S + 5968 <= pv) -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (S + 5968 <= lo \/ bv_unsigned sp <= S) ->
  rw_cells psegsS m pv zs_msg0 -> rw_cells psegsS m S (di_pieces body) ->
  1 <= ml <= 9 -> 9 <= wb9 <= 15 ->
  (forall (m1 : mem) (a4' a5' : word),
     mem_inv psegsS m1 -> stk psegsS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsS m1 (bv_unsigned sp + -80) (di_frame fs8 fra fs0 fs1 fs2 fs3 fs4 fs5 fs6 fs7) ->
     rw_cells psegsS m1 pv (zs_st S) -> rw_cells psegsS m1 S (di_s1 body pv wr wb9 ml) ->
     munch [(pv + 56, pv + 64); (S, S + 5968)] m m1 -> wmono psegsS m m1 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) (Z_to_bv 64 0)
                (Z_to_bv 64 (Z.shiftl 1 wb9)) (Z_to_bv 64 2) (Z_to_bv 64 AddrPS.f_fa_zalloc_hook) a4' a5' a6 a7
                (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x1fc))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 (Z_to_bv 64 pv) (Z_to_bv 64 S) a0 a1 a2 a3 a4 a5 a6 a7
           (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 (S + 5888)) (Z_to_bv 64 wr) (Z_to_bv 64 wb9) (Z_to_bv 64 ml)
           s8 s9 s10 s11 t3 t4 t5 t6)
       F (Z_to_bv 64 (addr! (AddrPS.f_deflateInit2_ + 0x190))) fc None m (seg_rom psegsS)).
Proof.
  intros until fs8. intros MI ST LOSP FR PV0 PVH PV8 S0 SH S8 PS PVS SS ZS DS MLR WBR K.
  unfold zs_msg0 in ZS. unfold di_pieces in DS. unfold di_frame in FR, K. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(pv + 56, pv + 64); (S, S + 5968)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  r30_cut DS.    
  

  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  r30_join DS.
  rewrite (sllw_1 wb9), (sllw_128 ml), (hshift_val ml) in * by lia.
  apply K; assumption.
Qed.

 
Definition di_s2 (b : list byte) (pv wr wb9 ml W : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (CB 8 (sl b 112 8))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).

Definition di_s3 (b : list byte) (pv wr wb9 ml W P : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (CB 8 (sl b 120 8)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (CB 4 (sl b 5896 4))
    (CB 4 (sl b 5904 4)) (CB 8 (sl b 5952 8)).

Definition di_s4 (b : list byte) (pv wr wb9 ml W P H : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (CB 8 (sl b 16 8)) (CB 8 (sl b 24 8)) (CB 1 (sl b 72 1)) (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P))
    (C8 (Z_to_bv 64 H)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4)) (CB 8 (sl b 5888 8)) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6))))
    (CB 4 (sl b 5904 4)) (C8 (Z_to_bv 64 0)).

 
Definition di_s5 (b : list byte) (pv st wr wb9 ml W P H B : Z) : list cell :=
  di_x b pv st wr wb9 ml (C8 (Z_to_bv 64 B)) (C8 (Z_to_bv 64 (Z.shiftl 1 (ml + 6) * 4))) (CB 1 (sl b 72 1))
    (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P)) (C8 (Z_to_bv 64 H)) (CB 4 (sl b 196 4)) (CB 4 (sl b 200 4))
    (CB 8 (sl b 5888 8)) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6)))) (CB 4 (sl b 5904 4)) (C8 (Z_to_bv 64 0)).

 
Definition di_ok (b : list byte) (pv wr wb9 ml lv st0 W P H B : Z) : list cell :=
  di_x b pv 42 wr wb9 ml (C8 (Z_to_bv 64 B)) (C8 (Z_to_bv 64 (Z.shiftl 1 (ml + 6) * 4))) (C1 (Z_to_bv 8 8))
    (C8 (Z_to_bv 64 W)) (C8 (Z_to_bv 64 P)) (C8 (Z_to_bv 64 H)) (C4 (Z_to_bv 64 lv)) (C4 (Z_to_bv 64 st0))
    (C8 (Z_to_bv 64 (B + Z.shiftl 1 (ml + 6)))) (C4 (Z_to_bv 64 (Z.shiftl 1 (ml + 6))))
    (C4 (Z_to_bv 64 ((Z.shiftl 1 (ml + 6) - 1) * 3))) (C8 (Z_to_bv 64 0)).

 
Definition zs_fail (S : Z) : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 AddrPS.d_lit_zerr_insufficient_memory); C8 (Z_to_bv 64 S);
   C8 (Z_to_bv 64 AddrPS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrPS.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].
