(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdInitCellU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Lemma swrap_id32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Lemma negw_small : forall x, -2^31 < x < 2^31 -> bv_swrap 32 (0 - x mod 18446744073709551616) = - x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

 
Definition zs_fresh : list cell :=
  [CB 64 (repeat (Z_to_bv 8 0) 64); C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook);
   C8 (Z_to_bv 64 0); CB 24 (repeat (Z_to_bv 8 0) 24)].
 
Definition zs_msg0 : list cell :=
  [CB 48 (firstn 48 (repeat (Z_to_bv 8 0) 64)); C8 (Z_to_bv 64 0); CB 8 (skipn 56 (repeat (Z_to_bv 8 0) 64));
   C8 (Z_to_bv 64 AddrUS.f_fa_zalloc_hook); C8 (Z_to_bv 64 AddrUS.f_fa_zfree_hook); C8 (Z_to_bv 64 0);
   CB 24 (repeat (Z_to_bv 8 0) 24)].



Definition di_frame (j : list byte) (ra s0 s1 s2 s3 s4 s5 s6 s7 : word) : list cell :=
  [CB 8 j; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

 
 



Lemma init2_seg0b : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 : word)
    (pv lv w ml st0 wr f : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 ->
  rw_cells psegsUS m pv zs_msg0 ->
  0 <= lv <= 9 -> 8 <= w <= 15 -> 1 <= ml <= 9 -> 0 <= st0 <= 4 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 0) ->
  (forall (t1' a3' a7' : word),
     evt psegsUS Q
       (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1 (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968)
                a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrUS.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 5968) (Z_to_bv 64 st0) (Z_to_bv 64 lv) (Z_to_bv 64 wr) (Z_to_bv 64 ml) (Z_to_bv 64 (if w =? 8 then 9 else w))
                s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x168))) fc None m (seg_rom psegsUS))) ->
  evt psegsUS Q
    (MS (mkR ra sp gp tp (Z_to_bv 64 pv) t1 t2 s0 s1 a0 (Z_to_bv 64 lv) (Z_to_bv 64 8) (Z_to_bv 64 w) (Z_to_bv 64 ml)
             (Z_to_bv 64 st0) (Z_to_bv 64 AddrUS.f_fa_zalloc_hook) (Z_to_bv 64 f) s2 s3 s4 (Z_to_bv 64 wr) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0xfc))) fc None m (seg_rom psegsUS)).


Proof.
  intros until f. intros PV0 PVH PV8 ZH LR WR MR SR FR F8 K. unfold zs_msg0 in ZH.
   
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
   
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B2. try clear B2.
   
  zstep. rewrite swrap_id32 by lia. zstep. zstep. br_f B3. try clear B3.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec w 8) as [W8|W8].
  - subst w. rewrite (F8 eq_refl). rewrite ?Z.land_0_r. zstep. br_f B4. try clear B4.
     
    zstep. zstep. zstep. zstep. zstep. br_f B5. try clear B5. zstep.
     
    do 7 zstep. apply K.
  - replace (Z.b2z (w + -8 <? 1)) with 0 by (destruct (Z.ltb_spec (w + -8) 1); [lia|reflexivity]).
    rewrite Z.land_0_l. zstep. br_f B4. try clear B4.
    zstep. zstep. zstep. zstep. zstep. br_t B5. try clear B5.
    do 7 zstep. rewrite (proj2 (Z.eqb_neq w 8) W8) in K. apply K.
Qed.

 
 

 
Lemma di_ok_facts : forall level wb ml st0, di_bad level Z_DEFLATED wb ml st0 = false ->
  1 <= ml <= 9 /\ 0 <= st0 <= 4 /\ 0 <= di_level level <= 9 /\ 8 <= di_wb wb <= 15 /\ -15 <= wb
  /\ (di_wb wb = 8 -> di_wrap wb = 1).
Proof.
  intros level wb ml st0 H. unfold di_bad, di_chk, MAX_MEM_LEVEL, Z_FIXED, Z_DEFLATED in H.
  unfold di_level, di_wb, di_wrap, Z_DEFAULT_COMPRESSION in *.
  repeat (match goal with
          | H : context [?a <? ?b] |- _ => destruct (Z.ltb_spec a b)
          | H : context [?a =? ?b] |- _ => destruct (Z.eqb_spec a b)
          | |- context [?a <? ?b] => destruct (Z.ltb_spec a b)
          | |- context [?a =? ?b] => destruct (Z.eqb_spec a b)
          end; cbn [orb andb negb] in *; try discriminate); lia.
Qed.



Lemma init2_seg0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (lo pv level wb ml st0 : Z),
  mem_inv psegsUS m -> stk psegsUS m lo (bv_unsigned sp) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsUS m pv zs_fresh -> 0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> (pv + 112 <= lo \/ bv_unsigned sp <= pv) ->
  -2^31 <= level < 2^31 -> -2^31 <= wb < 2^31 -> -2^31 <= ml < 2^31 -> -2^31 <= st0 < 2^31 ->
  di_bad level Z_DEFLATED wb ml st0 = false ->
  (forall (m1 : mem) (j : list byte) (t1' a3' a7' : word),
     mem_inv psegsUS m1 -> stk psegsUS m1 lo (bv_unsigned sp + -80) ->
     rw_cells psegsUS m1 (bv_unsigned sp + -80) (di_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
     rw_cells psegsUS m1 pv zs_msg0 ->
     munch [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m m1 -> wmono psegsUS m m1 ->
     evt psegsUS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp (Z_to_bv 64 pv) t1' t2 (Z_to_bv 64 pv) s1
                (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 5968) a3' (Z_to_bv 64 ml) (Z_to_bv 64 st0)
                (Z_to_bv 64 AddrUS.f_fa_zalloc_hook) a7'
                (Z_to_bv 64 5968) (Z_to_bv 64 st0) (Z_to_bv 64 (di_level level)) (Z_to_bv 64 (di_wrap wb)) (Z_to_bv 64 ml)
                (Z_to_bv 64 (di_wb9 wb)) s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x168))) fc None m1 (seg_rom psegsUS))) ->
  evt psegsUS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 level) (Z_to_bv 64 8) (Z_to_bv 64 wb)
             (Z_to_bv 64 ml) (Z_to_bv 64 st0) (Z_to_bv 64 AddrUS.d_lit_zlib_version) (Z_to_bv 64 112)
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_deflateInit2_) fc None m (seg_rom psegsUS)).
Proof.
  intros until st0. intros MI ST LOSP ZS PV0 PVH PV8 PVS LR WR MR SR DB K.
  destruct (di_ok_facts _ _ _ _ DB) as (MLR & STR & DLR & DWR & W15 & W8).
  unfold di_frame in K. unfold zs_fresh in ZS. pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -80, bv_unsigned sp); (pv + 48, pv + 56)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  carve_frame 80%nat ST.
   
  do 11 zstep.
   
  zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. zstep. br_f B2. try clear B2.
   
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f_by B4 ltac:(apply B4; apply land7_mod8; lia). try clear B4.
   
  zstep. zstep. zstep. br_f B5. try clear B5.
  zstep. zstep. br_f B6. try clear B6.
   
  zstep. zstep.
  unfold di_level, di_wrap, di_wb9, di_wb in K, DLR, DWR, W8.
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
      intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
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
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
      *  
        br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv 6 wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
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
      intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
    + br_f B8. try clear B8.
      zstep. zstep.
      destruct (Z_lt_le_dec 15 wb) as [WG|WL].
      * br_f B9. try clear B9.
        zstep. rewrite swrap_id32 by lia.
        zstep. zstep. zstep. zstep. br_t B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_lt 15 wb) WG) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level _ ml st0 2 1).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
      * br_t B9. try clear B9.
        zstep. zstep. zstep. zstep. br_f B10. try clear B10.
        rewrite (proj2 (Z.ltb_ge wb 0) WP), (proj2 (Z.ltb_ge 15 wb) WL) in K, DWR, W8. cbv beta iota in K, DWR, W8.
        eapply (init2_seg0b Q _ F fc ra _ gp tp (Z_to_bv 64 0) _ t2 _ s1 s2 s3 s4 (Z_to_bv 64 0) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 _ pv level wb ml st0 1 0).
        all: try (exact ZS); try lia.
        intros t1' a3' a7'. exact (K _ _ t1' a3' a7' MI ST FR ZS MU WM).
Qed.

 
 

Lemma init2_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (ra' s0' s1' s2' s3' s4' s5' s6' s7' : word) (j : list byte) (lo : Z),
  stk psegsUS m lo (bv_unsigned sp + -80) -> lo + 80 <= bv_unsigned sp ->
  rw_cells psegsUS m (bv_unsigned sp + -80) (di_frame j ra s0 s1 s2 s3 s4 s5 s6 s7) ->
  evt psegsUS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                               F (ret_pc ra) fc None m (seg_rom psegsUS) /\ stk psegsUS m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -80)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4' s5' s6'
             s7' s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrUS.f_deflateInit2_ + 0x320))) fc None m (seg_rom psegsUS)).


Proof.
  intros until lo. intros ST LOSP FR. unfold di_frame in FR. pose proof (proj1 ST) as LO0.
  do 11 zstep.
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
  rw_cells psegsUS m S [CB 5968 body] -> rw_cells psegsUS m S (di_pieces body).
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
 
Ltac blit := lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let v := eval vm_compute in c in change c with v; cbv_concl_iota
  end.
