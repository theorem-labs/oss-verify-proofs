(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_memset.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateLz DeflateParams.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require ZdRawU ZdResetRawU ZdReset2RawU ZdParamsRawU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zd Require Import ZdCellsP ZdFrameP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
#[local] Abbreviation land_pos64 := ZdParamsRawU.land_pos64.
#[local] Abbreviation land_neg64 := ZdResetRawU.land_neg64.
#[local] Abbreviation zx16_smallP := ZdParamsRawU.zx16_smallP.
#[local] Abbreviation zx32_smallP := ZdParamsRawU.zx32_smallP.
#[local] Abbreviation slid := ZdParamsRawU.slid.
#[local] Abbreviation slid_range := ZdParamsRawU.slid_range.
#[local] Abbreviation slide_word := ZdParamsRawU.slide_word.
#[local] Abbreviation lsl32_srl31 := ZdReset2RawU.lsl32_srl31.
#[local] Abbreviation cfg_good := ZdReset2RawU.cfg_good.
#[local] Abbreviation cfg_lazy := ZdReset2RawU.cfg_lazy.
#[local] Abbreviation cfg_nice := ZdReset2RawU.cfg_nice.
#[local] Abbreviation cfg_chain := ZdReset2RawU.cfg_chain.
#[local] Abbreviation cfg_row_range := ZdParamsRawU.cfg_row_range.

 
Local Ltac uland K :=
  first [ lia | rewrite land_pos64 in K by lia; lia | rewrite land_neg64 in K by lia; lia
        | match type of K with context [Z.land ?w 18446744073709551615] =>
            destruct (Z_lt_le_dec w 0); [rewrite land_neg64 in K by lia | rewrite land_pos64 in K by lia]; lia end ].
Local Ltac ubt K := br_t_by K ltac:(uland K).
Local Ltac ubf K := br_f_by K ltac:(uland K).



Local Ltac z2bv_to y :=
  match goal with |- context [Z_to_bv 64 ?x] => tryif constr_eq x y then fail else replace x with y by lia end.

 
 

 
Lemma dpp_entry : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (lo pv s st : Z) (za zf : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp) -> lo + 48 <= bv_unsigned sp ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  (pv + 112 <= lo \/ bv_unsigned sp <= pv) -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ZdRawU.dstatus_ok st ->
  (forall (m0 : mem) (j : list byte) (a3' a4' a5' : word),
     mem_inv psegsS m0 -> stk psegsS m0 lo (bv_unsigned sp + -48) ->
     rw_cells psegsS m0 (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     munch [(bv_unsigned sp + -48, bv_unsigned sp)] m m0 -> wmono psegsS m m0 ->
     evt psegsS Q
       (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x84))) fc None m0 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_deflateParams) fc None m (seg_rom psegsS)).
Proof.
  intros until zf. intros MI ST LOSP PVR PVH PV8 SR SH S8 PVS SS ZA ZAN ZF ZFN SC SSt SST SOK K.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(bv_unsigned sp + -48, bv_unsigned sp)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold ZdRawU.dstatus_ok in SOK; cbn in SOK; lia).
  carve_frame 48%nat ST.
   
  do 8 zstep.
   
  zstep. br_f B0. try clear B0.
  zstep. zstep. br_f B1. try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_t B4. try clear B4.
   
  zstep. rewrite (sx32_small st) by lia.
  match goal with |- evt _ _ (MS _ _ _ _ _ ?M0 _) =>
    assert (TAIL : forall a3' a4' a5' : word,
      evt psegsS Q
        (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2
                 a3' a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x84))) fc None M0 (seg_rom psegsS)))
      by (intros a3' a4' a5'; eapply K; eassumption)
  end.
  unfold ZdRawU.dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
   
  1: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_f B6. try clear B6.
       zstep. zstep. br_f B7. try clear B7. zstep. apply TAIL. }
   
  7: { zstep. zstep. zstep. br_t B5. try clear B5. zstep. zstep. br_t B6. try clear B6. apply TAIL. }
   
  all: zstep; zstep; zstep; br_f B5; try clear B5;
       zstep; zstep; zstep; zstep; zstep; br_f B6; try clear B6; apply TAIL.
Qed.

 
Lemma dpp_ret : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
     ra' s0' s1' s2' s3' : word) (lo : Z) (j : list byte),
  stk psegsS m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  evt psegsS (fun ms' => ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                                 F (ret_pc ra) fc None m (seg_rom psegsS) /\ stk psegsS m lo (bv_unsigned sp))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 s0' s1' a0 a1 a2 a3 a4 a5 a6 a7 s2' s3' s4 s5
             s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x44))) fc None m (seg_rom psegsS)).
Proof.
  intros until j. intros ST LOSP FR. pose proof (proj1 ST) as LO0.
  do 7 zstep.
  apply evt_done. split; [reflexivity|].
  release_frame FR ST (bv_unsigned sp). exact ST.
Qed.

 
 

 
Definition cfg_fptrP (l : Z) : Z :=
  if l =? 0 then AddrPS.f_deflate_stored else if l <=? 3 then AddrPS.f_deflate_fast else AddrPS.f_deflate_slow.

Lemma cfg_fptrP_range : forall l, 0 < cfg_fptrP l < 2^63.
Proof. intros l. unfold cfg_fptrP. destruct (l =? 0); [|destruct (l <=? 3)]; lia. Qed.

Lemma cfg_fptrP_eq : forall l1 l2, cfg_fptrP l1 = cfg_fptrP l2 <-> DeflateParams.cfg_func l1 = DeflateParams.cfg_func l2.
Proof.
  intros l1 l2. unfold cfg_fptrP, DeflateParams.cfg_func.
  destruct (l1 =? 0), (l2 =? 0); [| | |destruct (l1 <=? 3), (l2 <=? 3)]; try destruct (l1 <=? 3); try destruct (l2 <=? 3);
    split; intros H; first [reflexivity | discriminate H | lia].
Qed.



Definition cfg_tab_bytesP : list byte :=
  match image_bytes psegsS AddrPS.d_configuration_table 160 return list byte with Some b => b | None => [] end.



Lemma bytes_at_slice_pp : forall m a bs off k,
  bytes_at psegsS m a bs -> (off + k <= length bs)%nat ->
  bytes_at psegsS m (a + Z.of_nat off) (firstn k (skipn off bs)).
Proof.
  intros m a bs off k H Hk.
  rewrite <- (firstn_skipn off bs) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn in H. replace (Nat.min off (length bs)) with off in H by lia.
  rewrite <- (firstn_skipn k (skipn off bs)) in H. apply bytes_at_app in H. destruct H as [H _]. exact H.
Qed.

Lemma cfg_fptr_cellP : forall (m : mem) l, ro_cells psegsS m AddrPS.d_configuration_table [CB 160 cfg_tab_bytesP] -> 0 <= l <= 9 ->
  ro_cells psegsS m (AddrPS.d_configuration_table + l * 16 + 8) [C8 (Z_to_bv 64 (cfg_fptrP l))].
Proof.
  intros m l (_ & BA) Hl. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  let v := eval vm_compute in cfg_tab_bytesP in change cfg_tab_bytesP with v in BA.
  split; [cbn; tauto|]. cbn [cells_bytes cbytes]. rewrite app_nil_r.
  replace (AddrPS.d_configuration_table + l * 16 + 8) with (AddrPS.d_configuration_table + Z.of_nat (Z.to_nat (l * 16 + 8)))
    by lia.
  match type of BA with bytes_at _ _ _ ?v =>
    replace (le8 (Z_to_bv 64 (cfg_fptrP l))) with (firstn 8 (skipn (Z.to_nat (l * 16 + 8)) v)) end.
  - apply bytes_at_slice_pp; [exact BA|]. cbn [length]. lia.
  - destruct (ZdParamsRawU.ten_cases l Hl) as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
      apply ZdParamsRawU.bytes_eq_unsigned; vm_compute; reflexivity.
Qed.

Lemma cfg_row_cellP : forall (m : mem) l, ro_cells psegsS m AddrPS.d_configuration_table [CB 160 cfg_tab_bytesP] -> 0 <= l <= 9 ->
  ro_cells psegsS m (AddrPS.d_configuration_table + l * 16)
    [C2 (Z_to_bv 64 (cfg_good l)); C2 (Z_to_bv 64 (cfg_lazy l)); C2 (Z_to_bv 64 (cfg_nice l)); C2 (Z_to_bv 64 (cfg_chain l))].
Proof.
  intros m l (_ & BA) Hl. cbn [cells_bytes cbytes] in BA. rewrite app_nil_r in BA.
  let v := eval vm_compute in cfg_tab_bytesP in change cfg_tab_bytesP with v in BA.
  split; [cbn; tauto|]. cbn [cells_bytes cbytes].
  replace (AddrPS.d_configuration_table + l * 16) with (AddrPS.d_configuration_table + Z.of_nat (Z.to_nat (l * 16))) by lia.
  match type of BA with bytes_at _ _ _ ?v =>
    replace (le2 (Z_to_bv 64 (cfg_good l)) ++ le2 (Z_to_bv 64 (cfg_lazy l)) ++ le2 (Z_to_bv 64 (cfg_nice l))
             ++ le2 (Z_to_bv 64 (cfg_chain l)) ++ []) with (firstn 8 (skipn (Z.to_nat (l * 16)) v)) end.
  - apply bytes_at_slice_pp; [exact BA|]. cbn [length]. lia.
  - destruct (ZdParamsRawU.ten_cases l Hl) as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
      apply ZdParamsRawU.bytes_eq_unsigned; vm_compute; reflexivity.
Qed.

 
 



Lemma dpp_args : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv level strategy nl lv0 st0 lf0 : Z),
  0 < s -> s + 2^13 <= 2^64 ->
  -2^31 <= level < 2^31 -> -2^31 <= strategy < 2^31 -> nl = (if level =? -1 then 6 else level) ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__level) [C4 (Z_to_bv 64 lv0)] -> 0 <= lv0 <= 9 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strategy) [C4 (Z_to_bv 64 st0)] -> -2^31 <= st0 < 2^31 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__last_flush) [C4 (Z_to_bv 64 lf0)] -> -2^31 <= lf0 < 2^31 ->
  ro_cells psegsS m AddrPS.d_configuration_table [CB 160 cfg_tab_bytesP] ->
  ((nl < 0 \/ 9 < nl \/ strategy < 0 \/ 4 < strategy) ->
   forall a1' a3' : word,
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1' (Z_to_bv 64 strategy)
                a3' a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x44))) fc None m (seg_rom psegsS))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> lf0 <> -2 ->
   forall a3' a4' : word,
     evt psegsS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x140))) sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv)
                (Z_to_bv 64 pv) (Z_to_bv 64 5) (Z_to_bv 64 strategy) a3' a4' a5 a6 a7
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_deflate) fc None m (seg_rom psegsS))) ->
  (0 <= nl <= 9 -> 0 <= strategy <= 4 ->
   ((strategy = st0 /\ DeflateParams.cfg_func lv0 = DeflateParams.cfg_func nl) \/ lf0 = -2) ->
   forall a0' a3' a4' : word,
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0xdc))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 level) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x84))) fc None m (seg_rom psegsS)).
Proof.
  intros until lf0. intros SR SH LR STR Enl CLV LVR CST STR0 CLF LFR CTAB KBAD KCALL KSW.
   
  assert (REST : -2^31 <= nl < 2^31 ->
    evt psegsS Q
      (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
               (Z_to_bv 64 (-1)) a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x90))) fc None m (seg_rom psegsS))).
  { intros NLR.
     
    zstep. zstep.
    destruct (Z_lt_le_dec 4 strategy) as [S4|S4]; [|destruct (Z_lt_le_dec strategy 0) as [S0|S0]].
    { ubt B0. try clear B0. apply KBAD. lia. }
    { ubt B0. try clear B0. apply KBAD. lia. }
    ubf B0. try clear B0.
     
    zstep. zstep.
    destruct (Z_lt_le_dec 9 nl) as [L9|L9]; [|destruct (Z_lt_le_dec nl 0) as [L0|L0]].
    { ubt B1. try clear B1. apply KBAD. lia. }
    { ubt B1. try clear B1. apply KBAD. lia. }
    ubf B1. try clear B1.
     
    assert (TD0 : (strategy <> st0 \/ DeflateParams.cfg_func lv0 <> DeflateParams.cfg_func nl) -> forall a0' a3' a4' : word,
      evt psegsS Q
        (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                 a3' a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0xd0))) fc None m (seg_rom psegsS))).
    { intros DIF a0' a3' a4'.
      zstep. rewrite (sx32_small lf0) by lia. zstep. zstep.
      destruct (Z.eq_dec lf0 (-2)) as [E2|N2].
      - ubf B4. try clear B4. apply KSW; [lia | lia | right; exact E2].
      - ubt B4. try clear B4.
         
        do 5 zstep. apply KCALL; [lia | lia | exact DIF | exact N2]. }
     
    zstep. rewrite (sx32_small st0) by lia. zstep.
    destruct (Z.eq_dec strategy st0) as [ES|NS].
    2: { ubt B2. try clear B2. apply TD0. left; exact NS. }
    ubf B2. try clear B2.
     
    pose proof (cfg_fptr_cellP m lv0 CTAB LVR) as CF0. pose proof (cfg_fptr_cellP m nl CTAB ltac:(lia)) as CF1.
    pose proof (cfg_fptrP_range lv0) as FR0. pose proof (cfg_fptrP_range nl) as FR1.
    zstep. rewrite (sx32_small lv0) by lia.
    zstep. zstep. zstep. zstep. zstep. zstep. rewrite ?Z.shiftl_mul_pow2 in * by lia. change (2 ^ 4) with 16 in *.
    zstep. zstep. zstep.
    destruct (Z.eq_dec (DeflateParams.cfg_func lv0) (DeflateParams.cfg_func nl)) as [EF|NF].
    - pose proof (proj2 (cfg_fptrP_eq lv0 nl) EF) as EP. rewrite EP in *.
      ubt B3. try clear B3. apply KSW; [lia | lia | left; split; [exact ES | exact EF]].
    - assert (NP : cfg_fptrP lv0 <> cfg_fptrP nl) by (intros E; apply NF; apply (proj1 (cfg_fptrP_eq lv0 nl) E)).
      ubf B3. try clear B3. apply TD0. right; exact NF. }
  destruct (Z.eq_dec level (-1)) as [EL|NL].
  - subst level. cbn in Enl. subst nl.
    zstep. zstep. ubf B0. try clear B0. zstep. apply REST. lia.
  - rewrite (proj2 (Z.eqb_neq _ _) NL) in Enl. subst nl.
    zstep. zstep. ubt B0. try clear B0. apply REST. lia.
Qed.

 
 



Lemma dpp_post : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s pv nl strategy rc ai bs ss la : Z),
  0 < pv -> pv + 2^8 <= 2^64 -> 0 < s -> s + 2^13 <= 2^64 ->
  -2^31 <= rc < 2^31 -> 0 <= nl <= 9 -> -2^31 <= strategy < 2^31 ->
  ro_cells psegsS m (pv + AddrPS.o_z_stream__avail_in) [C4 (Z_to_bv 64 ai)] -> 0 <= ai < 2^31 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__block_start) [C8 (Z_to_bv 64 bs)] -> -2^63 <= bs < 2^63 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__strstart) [C4 (Z_to_bv 64 ss)] -> 0 <= ss < 2^32 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__lookahead) [C4 (Z_to_bv 64 la)] -> 0 <= la < 2^32 ->
  bs <= ss ->
  (rc = -2 -> forall a3' : word,
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-2)) a1 a2 a3' a4 a5 a6 a7
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x44))) fc None m (seg_rom psegsS))) ->
  (rc <> -2 -> (ai <> 0 \/ ss - bs + la <> 0) -> forall a1' a2' a3' a4' a5' : word,
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 (-5)) a1' a2' a3' a4' a5' a6 a7
                (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x44))) fc None m (seg_rom psegsS))) ->
  (rc <> -2 -> ai = 0 -> ss - bs + la = 0 -> forall a0' a3' a4' a5' : word,
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                a3' a4' a5' a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0xdc))) fc None m (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) (Z_to_bv 64 pv) (Z_to_bv 64 rc) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x140))) fc None m (seg_rom psegsS)).
Proof.
  intros until la. intros PVR PVH SR SH RCR NLR STR CAI AIR CBS BSR CSS SSR CLA LAR BSS K2 K5 KSW.
   
  zstep. zstep. zstep.
  destruct (Z.eq_dec rc (-2)) as [E2|N2].
  { ubt B0. try clear B0. apply K2. exact E2. }
  ubf B0. try clear B0.
   
  zstep. rewrite (sx32_small ai) by lia. zstep. zstep.
  destruct (Z.eq_dec ai 0) as [A0|AN].
  2: { ubt B1. try clear B1. apply K5; [exact N2 | left; exact AN]. }
  ubf B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rewrite ?(zx32_smallP ss) by lia. zstep. rewrite ?(zx32_smallP la) by lia.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (ss - bs + la) 0) as [S0|SN].
  2: { br_t_by B2 ltac:(change 18446744073709551615 with (Z.ones 64) in B2; rewrite !Z.land_ones in B2 by lia;
                         clear - B2 SN BSR BSS SSR LAR; Z.div_mod_to_equations; lia).
       try clear B2. apply K5; [exact N2 | right; exact SN]. }
  br_f_by B2 ltac:(apply B2; change 18446744073709551615 with (Z.ones 64); rewrite !Z.land_ones by lia;
                   clear - S0 BSR BSS SSR LAR; Z.div_mod_to_equations; lia).
  try clear B2.
   
  zstep. apply KSW; assumption.
Qed.

 
 



Lemma dpp_sw : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s1 a0 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s lv nl strategy mt hs ph : Z) (jlast : word),
  mem_inv psegsS m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__level) [C4 (Z_to_bv 64 lv)] -> 0 <= lv <= 9 -> 0 <= nl <= 9 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__matches) [C4 (Z_to_bv 64 mt)] -> 0 <= mt <= 2 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs < 2^31 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^64 ->
  (lv = 0 -> mt = 2 -> rw_cells psegsS m (ph + 2 * (hs - 1)) [C2 jlast]) ->
  (lv = nl -> forall a0' : word,
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1 a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1e4))) fc None m (seg_rom psegsS))) ->
  (lv <> nl -> (lv <> 0 \/ mt = 0) -> forall (a0' s1' : word),
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0' (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1b0))) fc None m (seg_rom psegsS))) ->
  (lv <> nl -> lv = 0 -> mt = 1 ->
     evt psegsS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x114))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrPS.o_deflate_state__matches)) (Z_to_bv 64 s) (Z_to_bv 64 1) (Z_to_bv 64 strategy)
                a3 a4 a5 a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_slide_hash) fc None m (seg_rom psegsS))) ->
  (lv <> nl -> lv = 0 -> mt = 2 -> forall (m1 : mem),
     mem_inv psegsS m1 -> munch [(ph + 2 * (hs - 1), ph + 2 * hs)] m m1 -> wmono psegsS m m1 ->
     rw_cells psegsS m1 (ph + 2 * (hs - 1)) [C2 (Z_to_bv 64 0)] ->
     evt psegsS Q
       (MS (mkR (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1a0))) sp gp tp t0 t1 t2 (Z_to_bv 64 s)
                (Z_to_bv 64 (s + AddrPS.o_deflate_state__matches)) (Z_to_bv 64 ph) (Z_to_bv 64 0)
                (Z_to_bv 64 (2 * (hs - 1))) a3 a4 a5 a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
                s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 AddrPS.f_memset) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 (Z_to_bv 64 s) s1 a0 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0xdc))) fc None m (seg_rom psegsS)).
Proof.
  intros until jlast. intros MI SR SH S8 CLV LVR NLR CMT MTR CHS HSR CHD PH0 PH2 PHH CLAST KSAME K1AC KSL KMS.
   
  zstep. rewrite (sx32_small lv) by lia. zstep.
  destruct (Z.eq_dec lv nl) as [E|LNE].
  { ubt B0. try clear B0. apply KSAME. exact E. }
  ubf B0. try clear B0.
  zstep. destruct (Z.eq_dec lv 0) as [L0|LN].
  2: { ubt B1. try clear B1. apply K1AC; [exact LNE | left; exact LN]. }
  ubf B1. try clear B1.
   
  zstep. zstep. zstep. zstep. rewrite (sx32_small mt) by lia. zstep.
  destruct (Z.eq_dec mt 0) as [M0|MN].
  { ubt B2. try clear B2. apply K1AC; [exact LNE | right; exact M0]. }
  ubf B2. try clear B2.
   
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec mt 1) as [M1|M2].
  -  
    ubf B3. try clear B3. zstep. zstep. apply KSL; assumption.
  -  
    assert (MT2 : mt = 2) by lia. pose proof (CLAST L0 MT2) as CL.
    pose proof (munch_refl [(ph + 2 * (hs - 1), ph + 2 * hs)] m) as MU. pose proof (wmono_refl psegsS m) as WM.
    ubt B3. try clear B3.
    zstep. rewrite (sx32_small hs) by lia. zstep. zstep. zstep. zstep. rewrite (lsl32_srl31 hs) in * by lia.
    zstep. remember (ph + 2 * (hs - 1)) as ha eqn:Eha in *.
    zstep. zstep. zstep.
    subst ha. eapply KMS; eassumption.
Qed.

 
Lemma dpp_j114 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word),
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1a4))) fc None m (seg_rom psegsS)) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x114))) fc None m (seg_rom psegsS)).
Proof. intros until t6. intros K. zstep. exact K. Qed.



Lemma dpp_slid1a0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s : Z) (jsl : list byte),
  mem_inv psegsS m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegsS m (s + 5960) [CB 4 jsl] ->
  (forall (m1 : mem), mem_inv psegsS m1 -> munch [(s + 5960, s + 5964)] m m1 ->
     wmono psegsS m m1 -> rw_cells psegsS m1 (s + 5960) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrPS.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1a4))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrPS.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1a0))) fc None m (seg_rom psegsS)).
Proof.
  intros until jsl. intros MI SR SH CSL K.
  pose proof (munch_refl [(s + 5960, s + 5964)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. eapply K; eassumption.
Qed.

 
Lemma dpp_fin1a0 : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s nl strategy : Z) (jmt : word),
  mem_inv psegsS m -> 0 < s -> s + 2^13 <= 2^64 ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__matches) [C4 jmt] ->
  (forall (m1 : mem), mem_inv psegsS m1 -> munch [(s + 5928, s + 5932)] m m1 ->
     wmono psegsS m m1 -> rw_cells psegsS m1 (s + AddrPS.o_deflate_state__matches) [C4 (Z_to_bv 64 0)] ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrPS.o_deflate_state__matches)) a0 (Z_to_bv 64 nl)
                (Z_to_bv 64 strategy) a3 a4 a5 a6 a7 (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11
                t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1b0))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 (Z_to_bv 64 (s + AddrPS.o_deflate_state__matches)) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 nl) (Z_to_bv 64 strategy) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1a4))) fc None m (seg_rom psegsS)).
Proof.
  intros until jmt. intros MI SR SH CMT K.
  pose proof (munch_refl [(s + 5928, s + 5932)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. eapply K; eassumption.
Qed.



Definition dpp_ok_post (F : bvmap 5 word) (fc : bv 32) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
    (lo : Z) (W : list (Z * Z)) (m : mem) (P : mem -> Prop) (ms' : machine_state) : Prop :=
  exists (t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch W m m' /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo (bv_unsigned sp) /\ P m'.

 
Lemma dpp_same : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a1 a3 a4 a5 a6 a7
     ra' s1' s2' s3' : word) (lo s strategy : Z) (j : list byte) (jst : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__strategy) [C4 jst] ->
  evt psegsS (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 200, s + 204)] m
               (fun m' => rw_cells psegsS m' (s + AddrPS.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 a1 (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1e4))) fc None m (seg_rom psegsS)).
Proof.
  intros until jst. intros MI ST LOSP FR SR SH SS CST.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 200, s + 204)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
   
  zstep. zstep. zstep. do 7 zstep.
  apply evt_done. unfold dpp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|]. eassumption.
Qed.

 
Lemma dpp_set : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 a0 a3 a4 a5 a6 a7
     ra' s1' s2' s3' : word) (lo s nl strategy : Z) (j : list byte) (jmc jml jlv jst jgd jnc : word),
  mem_inv psegsS m -> stk psegsS m lo (bv_unsigned sp + -48) -> lo + 48 <= bv_unsigned sp ->
  rw_cells psegsS m (bv_unsigned sp + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
  0 < s -> s + 2^13 <= 2^64 -> (s + 5968 <= lo \/ bv_unsigned sp <= s) -> 0 <= nl <= 9 ->
  ro_cells psegsS m AddrPS.d_configuration_table [CB 160 cfg_tab_bytesP] ->
  (s + 5968 <= AddrPS.d_configuration_table \/ AddrPS.d_configuration_table + 160 <= s) ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__max_chain_length) [C4 jmc] ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__max_lazy_match) [C4 jml] ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__level) [C4 jlv] ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__strategy) [C4 jst] ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__good_match) [C4 jgd] ->
  rw_cells psegsS m (s + AddrPS.o_deflate_state__nice_match) [C4 jnc] ->
  evt psegsS (dpp_ok_post F fc ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo
               [(s + 188, s + 212)] m
               (fun m' => rw_cells psegsS m' (s + AddrPS.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 (cfg_chain nl))]
                          /\ rw_cells psegsS m' (s + AddrPS.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 (cfg_lazy nl))]
                          /\ rw_cells psegsS m' (s + AddrPS.o_deflate_state__level) [C4 (Z_to_bv 64 nl)]
                          /\ rw_cells psegsS m' (s + AddrPS.o_deflate_state__strategy) [C4 (Z_to_bv 64 strategy)]
                          /\ rw_cells psegsS m' (s + AddrPS.o_deflate_state__good_match) [C4 (Z_to_bv 64 (cfg_good nl))]
                          /\ rw_cells psegsS m' (s + AddrPS.o_deflate_state__nice_match) [C4 (Z_to_bv 64 (cfg_nice nl))]))
    (MS (mkR ra' (Z_to_bv 64 (bv_unsigned sp + -48)) gp tp t0 t1 t2 (Z_to_bv 64 s) s1' a0 (Z_to_bv 64 nl) (Z_to_bv 64 strategy)
             a3 a4 a5 a6 a7 s2' s3' s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_deflateParams + 0x1b0))) fc None m (seg_rom psegsS)).
Proof.
  intros until jnc. intros MI ST LOSP FR SR SH SS NLR CTAB STB HMC HML HLV HST HGD HNC.
  pose proof (proj1 ST) as LO0.
  pose proof (munch_refl [(s + 188, s + 212)] m) as MU.
  pose proof (wmono_refl psegsS m) as WM.
  pose proof (cfg_row_cellP m nl CTAB NLR) as ROW.
   
  zstep. rewrite ?Z.shiftl_mul_pow2 in * by lia. change (2 ^ 4) with 16 in *.
  zstep. zstep. zstep. remember (AddrPS.d_configuration_table + nl * 16) as rb eqn:Erb in *.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. subst rb.
   
  zstep. zstep. zstep. do 7 zstep.
  apply evt_done. unfold dpp_ok_post. do 15 eexists. split; [reflexivity|].
  split; [eassumption|]. split; [eassumption|]. split; [eassumption|].
  split; [release_frame FR ST (bv_unsigned sp); exact ST|].
  pose proof (cfg_row_range nl NLR) as (RG1 & RG2 & RG3 & RG4). rewrite !zx16_smallP in * by lia.
  repeat (split; [eassumption|]). eassumption.
Qed.

 



 
Lemma rw_C2_cellP : forall (m : mem) a v, rw_cells psegsS m a [C2 (Z_to_bv 64 v)] -> MemRel.cell psegsS m a 2 v.
Proof.
  intros m a v ((_ & B) & _). cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  pose proof (bytes_at_rdn psegsS m a _ 0 2 B ltac:(rewrite length_le2; lia)) as R.
  rewrite Z.add_0_r in R. unfold wa in R. unfold MemRel.cell, SymEx2Expr.zw.
  rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.CkP.BridgeKit.rdn_conv. rewrite R. rewrite CellBridge.le2_Z_to_bv. reflexivity.
Qed.

 
Lemma cell_rw_C2_inPP : forall (m : mem) a v A n, MemRel.cell psegsS m a 2 v -> wr_at psegsS m A n ->
  A <= a -> a + 2 <= A + n -> 0 <= a -> rw_cells psegsS m a [C2 (Z_to_bv 64 v)].
Proof.
  intros m a v A n C W H1 H2 H3. pose proof W as (WB0 & WB1 & _).
  split; [apply (CellBridge.cell_ro_cells_C2 psegsS m a v C); lia|].
  cbn [cells_size csize]. apply (wr_at_sub m A n); first [exact W | lia].
Qed.

 
Lemma slide_cells_stepP : forall (m m' : mem) P hs n ws (f : Z -> Z),
  MemRel.cells psegsS m P 2 2 hs (fun i => if i <? n then f i else slid ws (f i)) ->
  munch [(P + 2 * (n - 1), P + 2 * (n - 1) + 2)] m m' -> 1 <= n <= hs -> 0 <= P -> P + 2 * hs <= 2^64 ->
  MemRel.cell psegsS m' (P + 2 * (n - 1)) 2 (slid ws (f (n - 1))) ->
  MemRel.cells psegsS m' P 2 2 hs (fun i => if i <? n - 1 then f i else slid ws (f i)).
Proof.
  intros m m' P hs n ws f C MU Hn HP HPH C1 i Hi.
  destruct (Z.eq_dec i (n - 1)) as [->|Ni].
  - rewrite (proj2 (Z.ltb_ge (n - 1) (n - 1)) ltac:(lia)). exact C1.
  - replace (if i <? n - 1 then f i else slid ws (f i)) with (if i <? n then f i else slid ws (f i))
      by (destruct (Z.ltb_spec i n), (Z.ltb_spec i (n - 1)); first [reflexivity | lia]).
    eapply cell_munch; [apply (C i Hi) | exact MU | lia | cbn; lia | cbn [disjoint_from]; split; [lia | exact I]].
Qed.

Lemma slide_cells_allP : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegsS m P 2 2 hs (fun i => if i <? 0 then f i else slid ws (f i)) ->
  MemRel.cells psegsS m P 2 2 hs (fun i => slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. specialize (C i Hi). cbv beta in C. rewrite (proj2 (Z.ltb_ge i 0) ltac:(lia)) in C. exact C.
Qed.

Lemma slide_cells_noneP : forall (m : mem) P hs ws (f : Z -> Z),
  MemRel.cells psegsS m P 2 2 hs f -> MemRel.cells psegsS m P 2 2 hs (fun i => if i <? hs then f i else slid ws (f i)).
Proof.
  intros m P hs ws f C i Hi. cbv beta. rewrite (proj2 (Z.ltb_lt i hs) ltac:(lia)). exact (C i Hi).
Qed.

 
Lemma cells2_munchP : forall W (m m' : mem) P n (f : Z -> Z), MemRel.cells psegsS m P 2 2 n f -> munch W m m' ->
  0 <= P -> P + 2 * n <= 2^64 -> (forall i, 0 <= i < n -> disjoint_from W (P + 2 * i) 2) -> MemRel.cells psegsS m' P 2 2 n f.
Proof.
  intros W m m' P n f C MU HP HPn D i Hi.
  eapply cell_munch; [apply C; exact Hi | exact MU | lia | cbn; lia | exact (D i Hi)].
Qed.

 
Lemma shp_loop1 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph n : Z) (fh : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= hs -> hs <= 65536 -> 1 <= ws <= 32768 -> 0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 ->
  (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) ->
  mem_inv psegsS m -> munch [(ph, ph + 2 * hs)] m0 m -> wmono psegsS m0 m -> wr_at psegsS m0 ph (2 * hs) ->
  MemRel.cells psegsS m ph 2 2 hs (fun i => if i <? n then fh i else slid ws (fh i)) ->
  (forall (m1 : mem) (a2' a4' a5' : word),
     mem_inv psegsS m1 -> munch [(ph, ph + 2 * hs)] m0 m1 -> wmono psegsS m0 m1 ->
     MemRel.cells psegsS m1 ph 2 2 hs (fun i => slid ws (fh i)) ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' (Z_to_bv 64 (ph - 2)) a4' a5' a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_slide_hash + 0x50))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 (ph + 2 * (n - 1))) (Z_to_bv 64 (ph - 2))
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_slide_hash + 0x30))) fc None m (seg_rom psegsS)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph n fh
    HK HN HSR WSR PH0 PH2 PHH FR MI MU WM WR C KX.
  assert (PHE : 2 <= ph) by (clear - PH0 PH2; Z.div_mod_to_equations; lia).
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegsS m (ph + 2 * (n - 1)) [C2 (Z_to_bv 64 (fh (n - 1)))]).
  { eapply cell_rw_C2_inPP; [| exact (wr_at_transport psegsS m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (ph + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
   
  zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fh (n - 1))) in * by lia. rewrite (unsigned_lit (fh (n - 1))) in * by lia.
  rewrite (slide_word (fh (n - 1)) ws) in * by lia.
   
  zstep. zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fh (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegsS m2 ph 2 2 hs (fun i => if i <? n - 1 then fh i else slid ws (fh i))).
  { subst pa. eapply slide_cells_stepP; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cellP; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - br_f_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    replace (pa + -2) with (ph - 2) by lia.
    eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_allP. replace 0 with (n - 1) by lia. exact C'.
  - br_t_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    replace (pa + -2) with (ph + 2 * (n - 1 - 1)) by lia.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 s ws hs ph (n - 1) fh); first [reflexivity | lia | eassumption].
Qed.



Lemma shp_loop2 : forall (K : nat) (Q : machine_state -> Prop) (m0 m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws pp n : Z) (fp : Z -> Z),
  Z.to_nat n = K -> 1 <= n <= ws -> 1 <= ws <= 32768 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) ->
  mem_inv psegsS m -> munch [(pp, pp + 2 * ws)] m0 m -> wmono psegsS m0 m -> wr_at psegsS m0 pp (2 * ws) ->
  MemRel.cells psegsS m pp 2 2 ws (fun i => if i <? n then fp i else slid ws (fp i)) ->
  (forall (m1 : mem) (a2' a4' a5' : word),
     mem_inv psegsS m1 -> munch [(pp, pp + 2 * ws)] m0 m1 -> wmono psegsS m0 m1 ->
     MemRel.cells psegsS m1 pp 2 2 ws (fun i => slid ws (fp i)) ->
     evt psegsS Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) a2' (Z_to_bv 64 (pp - 2)) a4' a5' a6 a7
                s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 (addr! (AddrPS.f_slide_hash + 0x98))) fc None m1 (seg_rom psegsS))) ->
  evt psegsS Q
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) (Z_to_bv 64 ws) (Z_to_bv 64 (pp + 2 * (n - 1))) (Z_to_bv 64 (pp - 2))
             a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (addr! (AddrPS.f_slide_hash + 0x78))) fc None m (seg_rom psegsS)).
Proof.
  induction K as [K IH] using lt_wf_ind.
  intros Q m0 m F fc ra sp gp tp t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws pp n fp
    HK HN WSR PP0 PP2 PPH FR MI MU WM WR C KX.
  assert (PPE : 2 <= pp) by (clear - PP0 PP2; Z.div_mod_to_equations; lia).
  pose proof (FR (n - 1) ltac:(lia)) as FRn.
  assert (CN : rw_cells psegsS m (pp + 2 * (n - 1)) [C2 (Z_to_bv 64 (fp (n - 1)))]).
  { eapply cell_rw_C2_inPP; [| exact (wr_at_transport psegsS m0 m _ _ WR WM) | lia | lia | lia].
    pose proof (C (n - 1) ltac:(lia)) as C1. cbv beta in C1. rewrite (proj2 (Z.ltb_lt (n - 1) n) ltac:(lia)) in C1.
    exact C1. }
  remember (pp + 2 * (n - 1)) as pa eqn:Epa in *.
  pose proof (munch_refl [(pa, pa + 2)] m) as MU1.
   
  zstep. zstep. zstep. zstep. zstep.
  rewrite (zx16_smallP (fp (n - 1))) in * by lia. rewrite (unsigned_lit (fp (n - 1))) in * by lia.
  rewrite (slide_word (fp (n - 1)) ws) in * by lia.
   
  zstep. zstep. zstep. name_mem m2.
  pose proof (slid_range ws (fp (n - 1)) ltac:(lia) FRn) as SR1.
  assert (C' : MemRel.cells psegsS m2 pp 2 2 ws (fun i => if i <? n - 1 then fp i else slid ws (fp i))).
  { subst pa. eapply slide_cells_stepP; [exact C | exact MU1 | lia | lia | lia | apply rw_C2_cellP; eassumption]. }
  destruct (Z.eq_dec n 1) as [E1|N1].
  - br_f_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    eapply KX; [eassumption | eassumption | eassumption |].
    apply slide_cells_allP. replace 0 with (n - 1) by lia. exact C'.
  - br_t_by B2 ltac:(rewrite ?land_pos64 in B2 by lia; lia). try clear B2.
    replace (pa + -2) with (pp + 2 * (n - 1 - 1)) by lia.
    eapply (IH (Z.to_nat (n - 1)) ltac:(lia) Q m0 m2 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 s ws pp (n - 1) fp); first [reflexivity | lia | eassumption].
Qed.



Definition slide_postP (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (m : mem) (ms' : machine_state) : Prop :=
  exists (a0' a1' a2' a3' a4' a5' a6' a7' : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (s + 5960, s + 5964)] m m' /\ wmono psegsS m m' /\ mem_inv psegsS m'
    /\ MemRel.cells psegsS m' ph 2 2 hs (fun i => slid ws (fh i))
    /\ MemRel.cells psegsS m' pp 2 2 ws (fun i => slid ws (fp i))
    /\ rw_cells psegsS m' (s + 5960) [C4 (Z_to_bv 64 1)].

Lemma slide_hashP_spec : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (s ws hs ph pp : Z) (fh fp : Z -> Z) (jsl : list byte),
  mem_inv psegsS m -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__w_size) [C4 (Z_to_bv 64 ws)] -> 1 <= ws <= 32768 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__hash_size) [C4 (Z_to_bv 64 hs)] -> 1 <= hs <= 65536 ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__head) [C8 (Z_to_bv 64 ph)] ->
  ro_cells psegsS m (s + AddrPS.o_deflate_state__prev) [C8 (Z_to_bv 64 pp)] ->
  0 < ph -> ph mod 2 = 0 -> ph + 2 * hs <= 2^47 -> 0 < pp -> pp mod 2 = 0 -> pp + 2 * ws <= 2^47 ->
  (ph + 2 * hs <= pp \/ pp + 2 * ws <= ph) -> (s + 5968 <= ph \/ ph + 2 * hs <= s) ->
  (s + 5968 <= pp \/ pp + 2 * ws <= s) ->
  MemRel.cells psegsS m ph 2 2 hs fh -> (forall i, 0 <= i < hs -> 0 <= fh i < 2^16) -> wr_at psegsS m ph (2 * hs) ->
  MemRel.cells psegsS m pp 2 2 ws fp -> (forall i, 0 <= i < ws -> 0 <= fp i < 2^16) -> wr_at psegsS m pp (2 * ws) ->
  rw_cells psegsS m (s + 5960) [CB 4 jsl] ->
  bv_unsigned ra mod 2 = 0 ->
  evt psegsS (slide_postP F fc ra sp gp tp t0 t1 t2 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 s ws hs ph pp fh fp m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 s) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrPS.f_slide_hash) fc None m (seg_rom psegsS)).
Proof.
  intros until jsl.
  intros MI SR SH S8 CWS WSR CHS HSR CHD CPV PH0 PH2 PHH PP0 PP2 PPH HPD SHD SPD HC HFR HW PC PFR PW CSL RA2.
   
  zstep. rewrite (zx32_smallP hs) in * by lia. zstep. zstep. rewrite (zx32_smallP ws) in * by lia.
  do 9 zstep.
  rewrite (lsl32_srl31 hs) in * by lia. rewrite (Z.shiftl_mul_pow2 hs 1) in * by lia.
  z2bv_to (ph + 2 * (hs - 1)). z2bv_to (ph - 2).
   
  eapply (shp_loop1 (Z.to_nat hs) _ m m F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            s ws hs ph hs fh eq_refl ltac:(lia) ltac:(lia) WSR PH0 PH2 PHH HFR MI (munch_refl _ m) (wmono_refl psegsS m) HW
            (slide_cells_noneP m ph hs ws fh HC)).
  intros m1 b2 b4 b5 MI1 MU1 WM1 HC1.
   
  pose proof (ro_cells_transport psegsS _ m m1 _ _ CPV MU1
                ltac:(cbn [disjoint_from]; simpl_sizes; split; [lia | exact I])) as CPV1.
  pose proof (cells2_munchP _ m m1 pp ws fp PC MU1 ltac:(lia) ltac:(lia)
                ltac:(intros i Hi; cbn [disjoint_from]; split; [lia | exact I])) as PC1.
  do 10 zstep.
  rewrite (lsl32_srl31 ws) in * by lia. rewrite (Z.shiftl_mul_pow2 ws 1) in * by lia.
  z2bv_to (pp + 2 * (ws - 1)). z2bv_to (pp - 2).
   
  eapply (shp_loop2 (Z.to_nat ws) _ m1 m1 F fc ra sp gp tp t0 t1 t2 s0 s1 _ _ _ a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
            s ws pp ws fp eq_refl ltac:(lia) WSR PP0 PP2 PPH PFR MI1 (munch_refl _ m1) (wmono_refl psegsS m1)
            (wr_at_transport psegsS m m1 _ _ PW WM1) (slide_cells_noneP m1 pp ws ws fp PC1)).
  intros m2 c2 c4 c5 MI2 MU2 WM2 PC2.
   
  assert (HC2 : MemRel.cells psegsS m2 ph 2 2 hs (fun i => slid ws (fh i))).
  { apply (cells2_munchP _ m1 m2 ph hs _ HC1 MU2 ltac:(lia) ltac:(lia)).
    intros i Hi. cbn [disjoint_from]. split; [lia | exact I]. }
  assert (CSL1 : rw_cells psegsS m1 (s + 5960) [CB 4 jsl])
    by (eapply rw_cells_transport; [exact CSL | exact MU1 | exact WM1 | cbn; lia]).
  assert (CSL2 : rw_cells psegsS m2 (s + 5960) [CB 4 jsl])
    by (eapply rw_cells_transport; [exact CSL1 | exact MU2 | exact WM2 | cbn; lia]).
  assert (MU02 : munch [(ph, ph + 2 * hs); (pp, pp + 2 * ws); (s + 5960, s + 5964)] m m2).
  { apply (munch_trans _ m m1 m2).
    - eapply munch_weaken; [|exact MU1]. intros x Hx. cbn [outside] in Hx |- *. tauto.
    - eapply munch_weaken; [|exact MU2]. intros x Hx. cbn [outside] in Hx |- *. tauto. }
  pose proof (wmono_trans psegsS m m1 m2 WM1 WM2) as WM02.
  clear MU1 MU2 WM1 WM2 CSL CSL1 CPV1 PC1 HC1.
  pose proof (munch_refl [(s + 5960, s + 5964)] m2) as MU3.
   
  zstep. zstep. zstep. zstep. name_mem m3.
  zstep. apply evt_done. unfold slide_postP. do 9 eexists. split; [reflexivity|].
  split; [exact MU02|]. split; [exact WM02|]. split; [eassumption|].
  split.
  { apply (cells2_munchP _ m2 m3 ph hs _ HC2 MU3 ltac:(lia) ltac:(lia)).
    intros i Hi. cbn [disjoint_from]. split; [lia | exact I]. }
  split; [|eassumption].
  apply (cells2_munchP _ m2 m3 pp ws _ PC2 MU3 ltac:(lia) ltac:(lia)).
  intros i Hi. cbn [disjoint_from]. split; [lia | exact I].
Qed.
