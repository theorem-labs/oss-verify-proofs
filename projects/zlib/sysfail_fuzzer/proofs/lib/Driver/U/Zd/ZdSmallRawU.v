(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.    
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zd Require Import ZdRawU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

 
 

 
Definition dtune_post (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (s good lazy nice chain : Z)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ frm0 fc'
    /\ munch [(s + AddrUS.o_deflate_state__max_chain_length, s + AddrUS.o_deflate_state__max_chain_length + 4);
              (s + AddrUS.o_deflate_state__max_lazy_match, s + AddrUS.o_deflate_state__max_lazy_match + 4);
              (s + AddrUS.o_deflate_state__good_match, s + AddrUS.o_deflate_state__good_match + 4);
              (s + AddrUS.o_deflate_state__nice_match, s + AddrUS.o_deflate_state__nice_match + 4)] m m'
    /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ rw_cells psegsUS m' (s + AddrUS.o_deflate_state__max_chain_length) [C4 (Z_to_bv 64 chain)]
    /\ rw_cells psegsUS m' (s + AddrUS.o_deflate_state__max_lazy_match) [C4 (Z_to_bv 64 lazy)]
    /\ rw_cells psegsUS m' (s + AddrUS.o_deflate_state__good_match) [C4 (Z_to_bv 64 good)]
    /\ rw_cells psegsUS m' (s + AddrUS.o_deflate_state__nice_match) [C4 (Z_to_bv 64 nice)].

Lemma deflateTune_raw : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st good lazy nice chain : Z) (za zf jc jl jg jn : word),
  mem_inv psegsUS m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  rw_cells psegsUS m (s + AddrUS.o_deflate_state__max_chain_length) [C4 jc] ->
  rw_cells psegsUS m (s + AddrUS.o_deflate_state__max_lazy_match) [C4 jl] ->
  rw_cells psegsUS m (s + AddrUS.o_deflate_state__good_match) [C4 jg] ->
  rw_cells psegsUS m (s + AddrUS.o_deflate_state__nice_match) [C4 jn] ->
  evt psegsUS (dtune_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s good lazy nice chain m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
             (Z_to_bv 64 chain) a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_deflateTune) fc None m (seg_rom psegsUS)).
Proof.
  intros until jn. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST SOK HC HL HG HN.
  pose proof (munch_refl [(s + 188, s + 188 + 4); (s + 192, s + 192 + 4); (s + 204, s + 204 + 4); (s + 208, s + 208 + 4)] m) as MU.
  pose proof (wmono_refl psegsUS m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
   
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
   
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
   
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
   
  zstep. zstep. br_t B6. try clear B6.
   
  zstep. rewrite (sx32_small st) by lia.
  assert (TAIL : forall (a5' a7' t0' : word),
    evt psegsUS (dtune_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s good lazy nice chain m)
      (MS (mkR ra sp gp tp t0' t1 t2 s0 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 good) (Z_to_bv 64 lazy) (Z_to_bv 64 nice)
               (Z_to_bv 64 chain) a5' (Z_to_bv 64 s) a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateTune + 0x64))) fc None m (seg_rom psegsUS))).
  { intros a5' a7' t0'.
     
    do 6 zstep.
    apply evt_done. unfold dtune_post. do 16 eexists. split; [unfold mkR; reflexivity|].
    repeat match goal with |- _ /\ _ => split end; try eassumption. }
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
   
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
   
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
   
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.





Lemma dsm_bad_bit : forall st, 57 <= st -> st <= 113 -> ~ dstatus_ok st ->
  Z.land (72127979962044417 ≫ ((st + -57) mod 64)) 1 = 0.
Proof.
  intros st L H NOK.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try reflexivity; exfalso; apply NOK; cbn; tauto.
Qed.

 
Lemma dsm_bad_bit2 : forall st, 57 <= st -> st <= 113 -> ~ dstatus_ok st ->
  Z.land (Z.land (72127979962044417 ≫ Z.land (st + -57) 63) 18446744073709551615) 1 = 0.
Proof.
  intros st L H NOK.
  assert (HIN : In st (map (fun k => 57 + Z.of_nat k) (seq 0 57)))
    by (apply in_map_iff; exists (Z.to_nat (st - 57)); split; [lia|]; apply in_seq; lia).
  vm_compute in HIN.
  repeat destruct HIN as [<-|HIN]; try contradiction; try reflexivity; exfalso; apply NOK; cbn; tauto.
Qed.

Ltac bf := let K := fresh "B" in br_f K; try clear K.
Ltac bt := let K := fresh "B" in br_t K; try clear K.
Ltac bfby tac := let K := fresh "B" in br_f_by K ltac:(tac K); try clear K.

Ltac small_bad_walk st NOK FRM :=
  idtac;
  zstep; zstep; zstep; bf;
  zstep; zstep; bfby ltac:(fun K => apply K; apply land7_mod8; lia);
  zstep; zstep; bf;
  zstep; zstep; bf;
  zstep; zstep; bf;
  zstep; zstep; bfby ltac:(fun K => apply K; apply land7_mod8; lia);
  zstep; zstep; bt;
  zstep; rewrite (sx32_small st) by lia;
  let N42 := fresh "N42" in let N666 := fresh "N666" in
  assert (N42 : st <> 42) by (intros ->; apply NOK; cbn; tauto);
  assert (N666 : st <> 666) by (intros ->; apply NOK; cbn; tauto);
  zstep; zstep; zstep;
  let L57 := fresh "L57" in let H113 := fresh "H113" in
  destruct (Z_le_dec 57 st) as [L57|L57]; [destruct (Z_le_dec st 113) as [H113|H113]|];
  [ bf;
    zstep; zstep; zstep; zstep; zstep;
    first [ rewrite (dsm_bad_bit st L57 H113 NOK) | rewrite (dsm_bad_bit2 st L57 H113 NOK) ]; bt;
    zstep; zstep; bf; zstep; zstep; bt;
    zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM])
  | bt;
    zstep; zstep; bf; zstep; zstep; bt;
    zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM])
  | bt;
    zstep; zstep; bf; zstep; zstep; bt;
    zstep; apply evt_done; unfold dpend_bad_post; do 15 eexists; (split; [unfold mkR; reflexivity| exact FRM]) ].

Lemma deflateTune_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegsUS m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegsUS (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_deflateTune) fc None m (seg_rom psegsUS)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR.
  small_bad_walk st NOK FRM.
Qed.

 
 

 
Definition dsh_post (F : bvmap 5 word) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (s hp : Z)
    (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0' t1' t2' a1 a2 a3 a4 a5 a6 a7 t3' t4' t5' t6' : word) (fc' : bv 32) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
             F (ret_pc ra) fc' None m' (seg_rom psegsUS)
    /\ frm0 fc'
    /\ munch [(s + AddrUS.o_deflate_state__gzhead, s + AddrUS.o_deflate_state__gzhead + 8)] m m'
    /\ wmono psegsUS m m' /\ mem_inv psegsUS m'
    /\ rw_cells psegsUS m' (s + AddrUS.o_deflate_state__gzhead) [C8 (Z_to_bv 64 hp)].



Lemma deflateSetHeader_raw : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st wr hp : Z) (za zf jh : word),
  mem_inv psegsUS m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> dstatus_ok st ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__wrap) [C4 (Z_to_bv 64 wr)] -> -2^31 <= wr < 2^31 ->
  rw_cells psegsUS m (s + AddrUS.o_deflate_state__gzhead) [C8 jh] ->
  evt psegsUS (fun ms' => (wr = 2 /\ dsh_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s hp m ms')
                        \/ (wr <> 2 /\ dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m ms'))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) (Z_to_bv 64 hp) a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_deflateSetHeader) fc None m (seg_rom psegsUS)).
Proof.
  intros until jh. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST SOK SW WRR HG.
  pose proof (munch_refl [(s + 56, s + 56 + 8)] m) as MU. pose proof (wmono_refl psegsUS m) as WM.
  assert (STR : -2^31 <= st < 2^31) by (unfold dstatus_ok in SOK; cbn in SOK; lia).
  zstep. zstep. zstep. br_f B0. try clear B0.
  zstep. zstep. br_f_by B1 ltac:(apply B1; apply land7_mod8; lia). try clear B1.
  zstep. zstep. br_f B2. try clear B2.
  zstep. zstep. br_f B3. try clear B3.
  zstep. zstep. br_f B4. try clear B4.
  zstep. zstep. br_f_by B5 ltac:(apply B5; apply land7_mod8; lia). try clear B5.
  zstep. zstep. br_t B6. try clear B6.
  zstep. rewrite (sx32_small st) by lia.
   
  assert (TAIL : forall (a2' a4' a5' : word),
    evt psegsUS (fun ms' => (wr = 2 /\ dsh_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s hp m ms')
                          \/ (wr <> 2 /\ dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m ms'))
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (-2)) (Z_to_bv 64 hp) a2' (Z_to_bv 64 s) a4' a5' a6 a7
               s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 (addr! (AddrUS.f_deflateSetHeader + 0x64))) fc None m (seg_rom psegsUS))).
  { intros a2' a4' a5'.
    zstep. rewrite (sx32_small wr) by lia. zstep. zstep.
    destruct (Z.eq_dec wr 2) as [W2|W2].
    - br_f B7. try clear B7. zstep. zstep. zstep.
      apply evt_done. left. split; [exact W2|]. unfold dsh_post. do 16 eexists. split; [unfold mkR; reflexivity|].
      repeat match goal with |- _ /\ _ => split end; try eassumption.
    - br_t B7. try clear B7. zstep.
      apply evt_done. right. split; [exact W2|]. unfold dpend_bad_post. do 15 eexists. split; [unfold mkR; reflexivity| exact FRM]. }
  unfold dstatus_ok in SOK. cbn [In] in SOK.
  destruct SOK as [E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]; subst st.
  1: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_f B8. try clear B8.
       zstep. zstep. br_f B9. try clear B9. zstep. apply TAIL. }
  7: { zstep. zstep. zstep. br_t B7. try clear B7. zstep. zstep. br_t B8. try clear B8. apply TAIL. }
  all: zstep; zstep; zstep; br_f B7; try clear B7;
       zstep; zstep; zstep; zstep; zstep; br_f B8; try clear B8; apply TAIL.
Qed.

Lemma deflateSetHeader_bad : forall (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (pv s st : Z) (za zf : word),
  mem_inv psegsUS m -> frm0 fc ->
  0 < pv -> pv + 2^8 <= 2^64 -> pv mod 8 = 0 -> 0 < s -> s + 2^13 <= 2^64 -> s mod 8 = 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zalloc) [C8 za] -> bv_unsigned za <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__zfree) [C8 zf] -> bv_unsigned zf <> 0 ->
  ro_cells psegsUS m (pv + AddrUS.o_z_stream__state) [C8 (Z_to_bv 64 s)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__strm) [C8 (Z_to_bv 64 pv)] ->
  ro_cells psegsUS m (s + AddrUS.o_deflate_state__status) [C4 (Z_to_bv 64 st)] -> ~ dstatus_ok st -> -2^31 <= st < 2^31 ->
  evt psegsUS (dpend_bad_post F ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 pv) a1 a2 a3 a4 a5 a6 a7
             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AddrUS.f_deflateSetHeader) fc None m (seg_rom psegsUS)).
Proof.
  intros until zf. intros MI FRM PVR PVH PV8 SR SH S8 ZA ZAN ZF ZFN SC SS SST NOK STR.
  small_bad_walk st NOK FRM.
Qed.
