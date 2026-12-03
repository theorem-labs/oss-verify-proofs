(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzReadP GzRdOpsP GzOpenS GzReadPW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzRdOpsWalkKitP GzFreadAuxP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRun GzRunFacts GzErrorRun GzWriteRunPf GzReadLfrS GzRdSFuel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadRunW2 GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompRunPf GzPathS DslSpec.ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDpostSeqP ZliftSKitP SysCellsP TrampSysStmt GzBmapLawsP GzLkeepSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require SeqExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS GzHandleSU GzOpenSU GzRdOpsSU GzReadSUW RoLitU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg DUSImgFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation PS := DUSImg.psegsUS.
#[local] Abbreviation SB := AddrUS.d_fabsent.
#[local] Ltac zs_wrap e ::= rewrite (unsigned_lit_wrap e).
#[local] Ltac zs_wrap_in e H ::= rewrite (unsigned_lit_wrap e) in H.
#[local] Ltac zs_idioms ::=
  match goal with
  | |- context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e)
  | |- context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) by (first [lia | zrange_nonneg])
  end.
#[local] Ltac zs_idioms_in H ::=
  match type of H with
  | context [Z_to_bv 64 (?e mod 18446744073709551616)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z_to_bv 64 (?e mod 2^64)%Z] => rewrite (Z_to_bv_mod64 e) in H
  | context [Z.shiftr ((Z.shiftl ?x ?k) mod 2^64) ?k] =>
      rewrite (zb_shl_shr x k) in H by (first [lia | zrange_nonneg])
  end.

#[local] Abbreviation mem := (word -> option byte).

Local Ltac brc :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) =>
      let H := fresh "C" in
      first [assert (H : c = true) by (vm_compute; reflexivity) | assert (H : c = false) by (vm_compute; reflexivity)];
      rewrite H; cbv iota; clear H
  end.
Local Ltac to_evtP :=
  match goal with |- implM ?segs ?C ?s ?Q _ => refine (implM_evt segs C s Q (fun ms => implM segs C s Q ms) _ _ (fun ms' H => H)) end.

 
Local Ltac dlia := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end); lia | lia ].

Local Ltac brboth K :=
  lazymatch goal with
  | |- evt _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:K
  end.

 
Lemma frU_land7 : forall p, GzHandleSU.gz_ptrU p -> Z.land p 7 = 0.
Proof. intros p (_ & HM8). change 7 with (Z.ones 3). rewrite Z.land_ones by lia. exact HM8. Qed.

 
Lemma frU_word_of : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. rewrite <- H. symmetry. apply Z_to_bv_bv_unsigned. Qed.

 
Lemma frU_eqb0_lit : forall p, 0 < p < 2^64 -> bv_eqb (Z_to_bv 64 p) (Z_to_bv 64 0) = false.
Proof.
  intros p Hp. rewrite bv_eqb_Z, !unsigned_lit_wrap. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. rewrite Z.mod_0_l by lia. rewrite Z.mod_small by lia.
  apply Z.eqb_neq. lia.
Qed.

 
Lemma fr_hi_ltb : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  (0 <? Z.shiftr (x * y) 64 mod 18446744073709551616) = (18446744073709551616 <=? x * y).
Proof.
  intros x y Hx Hy. rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 64) with 18446744073709551616 in *.
  assert (B : 0 <= x * y / 18446744073709551616 < 18446744073709551616).
  { split; [apply Z.div_pos; nia|]. apply Z.div_lt_upper_bound; nia. }
  rewrite (Z.mod_small _ _ B).
  destruct (Z.ltb_spec 0 (x * y / 18446744073709551616)) as [H1|H1];
    destruct (Z.leb_spec 18446744073709551616 (x * y)) as [H2|H2]; try reflexivity; exfalso.
  - assert (x * y / 18446744073709551616 = 0) by (apply Z.div_small; nia). lia.
  - assert (1 <= x * y / 18446744073709551616) by (apply Z.div_le_lower_bound; lia). lia.
Qed.

 
Lemma frU_hi_val : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  0 <= Z.shiftr (x * y) 64 < 2^64 /\ (Z.shiftr (x * y) 64 = 0 <-> x * y < 2^64).
Proof.
  intros x y Hx Hy. rewrite Z.shiftr_div_pow2 by lia.
  split; [split; [apply Z.div_pos; nia | apply Z.div_lt_upper_bound; nia]|].
  split.
  - intros E. destruct (Z_lt_le_dec (x * y) (2^64)) as [L|L]; [exact L|].
    assert (1 <= x * y / 2^64) by (apply Z.div_le_lower_bound; lia). lia.
  - intros L. apply Z.div_small. nia.
Qed.

 
Lemma frU_hi_eqb : forall x y, 0 <= x < 2^64 -> 0 <= y < 2^64 ->
  bv_eqb (Z_to_bv 64 (Z.shiftr (x * y) 64)) (Z_to_bv 64 0) = (x * y <? 2^64).
Proof.
  intros x y Hx Hy. destruct (frU_hi_val x y Hx Hy) as (HB & HE).
  rewrite bv_eqb_Z, !unsigned_lit_wrap. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with (2 ^ 64). rewrite Z.mod_0_l by lia. rewrite (Z.mod_small _ _ HB).
  destruct (Z.eqb_spec (Z.shiftr (x * y) 64) 0) as [E|E]; destruct (Z.ltb_spec (x * y) (2^64)) as [L|L];
    try reflexivity; exfalso; [apply HE in E | apply HE in L]; lia.
Qed.

 
Lemma fr_eqb_lit0 : forall z, 0 < z < 2^64 -> bv_eqb (Z_to_bv 64 z) (Z_to_bv 64 0) = false.
Proof.
  intros z Hz. apply GzRdOpsWalkKitP.rdk_eqb0_false. rewrite unsigned_lit_wrap. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ 64) with 18446744073709551616 in Hz.
  rewrite Z.mod_small by lia. lia.
Qed.

 
Local Ltac brhi_lt x y H :=
  rewrite (frU_hi_eqb x y ltac:(lia) ltac:(lia)), (proj2 (Z.ltb_lt (x * y) (2^64)) H); cbv iota.
Local Ltac brhi_ge x y H :=
  rewrite (frU_hi_eqb x y ltac:(lia) ltac:(lia)), (proj2 (Z.ltb_ge (x * y) (2^64)) H); cbv iota.

 
Local Ltac bralign p HA7 :=
  try rewrite (Z.mod_small p 18446744073709551616) by lia; rewrite HA7; brc.



Lemma gzfreadU_early : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a3 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 -> gz_again g = 0 -> gz_have g = 0 ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk PS m lo q -> lo <= q - 48 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv PS m ->
  (forall (m' : mem) (a0' a4' a5' : word), a0' = Z_to_bv 64 0 ->
     munch [(q - 48, q)] m m' -> wmono PS m m' -> mem_inv PS m' -> stk PS m' lo q ->
     rw_cells PS m' p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1 a2 a3 a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m' (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gzfread) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Ha3 HPU Hmode Herr Hne0 Hne5 Hag Hh Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HP.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  pose proof HPU as HPU0. destruct HPU0 as (Hp0 & _).
  pose proof (frU_land7 _ HPU) as HA7.
  pose proof (frU_word_of a3 p Ha3) as EA3. subst a3.
  pose proof (munch_refl [(q - 48, q)] m) as MU. pose proof (wmono_refl PS m) as WM.
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
  try (replace (q + -48) with (q - 48) in * by lia).
  zstep. rewrite (frU_eqb0_lit p ltac:(lia)). cbv iota.
  zstep. zstep. bralign p HA7.
  zstep. zstep. zstep. zstep. brc.
  zstep. zstep. zstep. rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_err g) (-5) Herr ltac:(lia) Hne5). cbv iota.
  zstep. rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_err g) 0 Herr ltac:(lia) Hne0). cbv iota.
  zstep. zstep. rewrite Hag. brc.
  zstep. zstep. rewrite Hh. brc.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST q. zstep.
  try (replace (q - 48 + 48) with q by lia).
  apply evt_done. eapply HP; [reflexivity | exact MU | exact WM | exact MI | exact ST |].
  unfold gz_cells, c4, c8. rewrite Hmode. unfold GZ_READ. exact Hc.
Qed.



Lemma gzfreadU_prefix : forall (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a3 = p -> GzHandleSU.gz_ptrU p -> gz_mode g = GZ_READ ->
  -2^31 <= gz_err g < 2^31 -> (gz_again g = 0 \/ gz_again g = 1) -> 0 <= gz_have g < 2^31 ->
  (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  stk PS m lo q -> lo <= q - 48 -> 0 <= q < 2^64 -> p + 248 <= lo -> mem_inv PS m ->
  (forall (m1 : mem) (jk1 : list byte) (a4' a5' : word),
     munch [(q - 48, q)] m m1 -> wmono PS m m1 -> mem_inv PS m1 -> stk PS m1 lo (q - 48) ->
     rw_cells PS m1 (q - 48) [CB 8 jk1; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
     rw_cells PS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
     evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 84)) fc None m1 (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                    t3 t4 t5 t6) F (Z_to_bv 64 AddrUS.f_gzfread) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Ha3 HPU Hmode Herr Hag Hhv EA Hc L1 L2 L3 L4 ST LOq Q64 HAP MI HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode in Hc. unfold GZ_READ in Hc.
  pose proof HPU as HPU0. destruct HPU0 as (Hp0 & _).
  pose proof (frU_land7 _ HPU) as HA7.
  pose proof (frU_word_of a3 p Ha3) as EA3. subst a3.
  pose proof (munch_refl [(q - 48, q)] m) as MU. pose proof (wmono_refl PS m) as WM.
  zstep. carve_frame 48%nat ST. zstep. zstep. zstep. zstep. zstep.
  try (replace (q + -48) with (q - 48) in * by lia).
  zstep. rewrite (frU_eqb0_lit p ltac:(lia)). cbv iota.
  zstep. zstep. bralign p HA7.
  zstep. zstep. zstep. zstep. brc.
  assert (FIN : forall m1 jk1, munch [(q - 48, q)] m m1 -> wmono PS m m1 -> mem_inv PS m1 ->
            stk PS m1 lo (q - 48) -> rw_cells PS m1 (q - 48) [CB 8 jk1; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
            rw_cells PS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
            forall a4' a5', evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 (Z_to_bv 64 p)
                              a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                              F (Z_to_bv 64 (AddrUS.f_gzfread + 84)) fc None m1 (seg_rom PS)))
    by (intros mm jj M1 W1 I1 S1 F1 C1 a4' a5'; exact (HK mm jj a4' a5' M1 W1 I1 S1 F1 C1)).
  destruct (Z.eq_dec (gz_err g) (-5)) as [E5|N5].
  { zstep. zstep. zstep. rewrite E5. brc.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc]. }
  destruct (Z.eq_dec (gz_err g) 0) as [E0|N0].
  { zstep. zstep. zstep. rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
    zstep. rewrite E0. brc.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc]. }
  rewrite (GzRdOpsWalkKitP.rdk_serious_of g N0 N5) in EA. cbn [andb] in EA.
  zstep. zstep. zstep. rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). cbv iota.
  zstep. rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_err g) 0 Herr ltac:(lia) N0). cbv iota.
  destruct Hag as [Ag|Ag].
  - rewrite Ag in EA. cbn [Z.eqb andb] in EA. apply Z.eqb_neq in EA.
    zstep. zstep. rewrite Ag. brc.
    zstep. zstep. rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_have g) 0 ltac:(lia) ltac:(lia) EA). cbv iota.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc].
  - zstep. zstep. rewrite Ag. brc.
    eapply FIN; [exact MU | exact WM | exact MI | exact ST | exact FR | unfold gz_cells, c4, c8; rewrite Hmode; unfold GZ_READ; exact Hc].
Qed.

 
Lemma gzfreadU_again0 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a3 = p -> gz_mode g = GZ_READ -> gz_again g = 0 ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a4', evt PS P
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzfread + 84)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Ha3 Hmode Hag Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, Hag in Hc. unfold GZ_READ in Hc. subst p.
  zstep. zstep. brc. apply HK.
Qed.

 
Lemma gzfreadU_again1 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst) (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z)
    (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a3 = p -> gz_mode g = GZ_READ -> gz_again g = 1 ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (forall a4', evt PS P
     (MS (mkR (Z_to_bv 64 (AddrUS.f_gzfread + 124)) sp gp tp t0 t1 t2 a0 a1 a3 (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4' a5 a6
              a7 a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzfread + 84)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Ha3 Hmode Hag Hc L1 L2 L3 L4 HK.
  unfold gz_cells, c4, c8 in Hc. rewrite Hmode, Hag in Hc. unfold GZ_READ in Hc. subst p.
  zstep. zstep. brc.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  apply HK.
Qed.

 
Lemma gzfreadU_after_b1 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  evt PS P
     (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 s0 s1 s2 s3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS)) ->
  evt PS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                      F (Z_to_bv 64 (AddrUS.f_gzfread + 124)) fc None m (seg_rom PS)).
Proof. intros until P. intros HK. zstep. zstep. zstep. zstep. exact HK. Qed.

 
Lemma gzfreadU_T0 : forall (RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (junk : list byte) (P : machine_state -> Prop),
  bv_unsigned a1 * bv_unsigned a2 = 0 ->
  rw_cells PS m (q - 48) [CB 8 junk; C8 S3; C8 S2; C8 S1; C8 S0; C8 RA] ->
  stk PS m lo (q - 48) -> lo <= q - 48 -> 0 <= q < 2^64 ->
  (forall a0' a1' a2' a4', a0' = Z_to_bv 64 0 -> stk PS m lo q ->
     P (MS (mkR RA (Z_to_bv 64 q) gp tp t0 t1 t2 S0 S1 a0' a1' a2' a3 a4' a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc RA) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros H0 FR ST LOq Q64 HK.
  pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R.
  pose proof (bv_unsigned_in_range _ a2) as A2R. unfold bv_modulus in A2R. cbn in A2R.
  zstep. zstep. try rewrite H0. brc.
  zstep. zstep. try rewrite H0. brc.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST q.
  zstep.
  try (replace (q - 48 + 48) with q by lia).
  apply evt_done. apply HK; [reflexivity | exact ST].
Qed.

 
Lemma gzfreadU_T1 : forall (RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (junk : list byte) (P : machine_state -> Prop),
  bv_unsigned a1 = 0 ->
  rw_cells PS m (q - 48) [CB 8 junk; C8 S3; C8 S2; C8 S1; C8 S0; C8 RA] ->
  stk PS m lo (q - 48) -> lo <= q - 48 -> 0 <= q < 2^64 ->
  (forall a0' a1' a2' a4', a0' = Z_to_bv 64 0 -> stk PS m lo q ->
     P (MS (mkR RA (Z_to_bv 64 q) gp tp t0 t1 t2 S0 S1 a0' a1' a2' a3 a4' a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc RA) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros A1 FR ST LOq Q64 HK.
  apply (gzfreadU_T0 RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m q lo junk P ltac:(rewrite A1; reflexivity) FR ST LOq Q64 HK).
Qed.

Lemma gzfreadU_T4 : forall (RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (junk : list byte) (P : machine_state -> Prop),
  0 < bv_unsigned a1 -> bv_unsigned a1 * bv_unsigned a2 = 0 ->
  rw_cells PS m (q - 48) [CB 8 junk; C8 S3; C8 S2; C8 S1; C8 S0; C8 RA] ->
  stk PS m lo (q - 48) -> lo <= q - 48 -> 0 <= q < 2^64 ->
  (forall a0' a1' a2' a4', a0' = Z_to_bv 64 0 -> stk PS m lo q ->
     P (MS (mkR RA (Z_to_bv 64 q) gp tp t0 t1 t2 S0 S1 a0' a1' a2' a3 a4' a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc RA) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros _ H0 FR ST LOq Q64 HK.
  exact (gzfreadU_T0 RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           t3 t4 t5 t6 F fc m q lo junk P H0 FR ST LOq Q64 HK).
Qed.

 
Lemma gzfreadU_T2 : forall (RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo p : Z) (junk : list byte) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a3 = p ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  -2^31 <= gz_err g < 2^31 -> gz_err g <> 0 -> gz_err g <> -5 ->
  0 < bv_unsigned a1 -> 2^64 <= bv_unsigned a1 * bv_unsigned a2 ->
  rw_cells PS m (q - 48) [CB 8 junk; C8 S3; C8 S2; C8 S1; C8 S0; C8 RA] ->
  stk PS m lo (q - 48) -> lo <= q - 48 -> 0 <= q < 2^64 ->
  (forall a0' a1' a2' a4', a0' = Z_to_bv 64 0 -> stk PS m lo q ->
     P (MS (mkR RA (Z_to_bv 64 q) gp tp t0 t1 t2 S0 S1 a0' a1' a2' a3 a4' a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc RA) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Ha3 Hc L1 L2 L3 L4 Herr N0 N5 Hs Hov FR ST LOq Q64 HK.
  unfold gz_cells, c4, c8 in Hc. subst p.
  pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R.
  pose proof (bv_unsigned_in_range _ a2) as A2R. unfold bv_modulus in A2R. cbn in A2R.
  zstep. zstep. brhi_ge (bv_unsigned a1) (bv_unsigned a2) Hov.
  zstep. zstep.
  rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_err g) 0 Herr ltac:(lia) N0). cbv iota.
  zstep. zstep.
  rewrite (GzRdOpsWalkKitP.rdk_eqb_s32 (gz_err g) (-5) Herr ltac:(lia) N5). change (negb false) with true. cbv iota.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST q.
  zstep.
  try (replace (q - 48 + 48) with q by lia).
  apply evt_done. apply HK; [reflexivity | exact ST].
Qed.



Lemma gzfreadU_T3 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (p : Z) (g : gzst)
    (pa ma ia oa nx st0 jk hw ef rs fn ni no ao : Z) (pad1 pad2 zr1 zr2 : list byte) (P : machine_state -> Prop),
  bv_unsigned a3 = p ->
  rw_cells PS m p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  (gz_err g = 0 \/ gz_err g = -5) ->
  0 < bv_unsigned a1 -> 2^64 <= bv_unsigned a1 * bv_unsigned a2 ->
  (forall a4', evt PS P
     (MS (mkR (Z_to_bv 64 (AddrUS.f_gzfread + 184)) sp gp tp t0 t1 t2 s0 s1 a3 (Z_to_bv 64 (-2))
              (Z_to_bv 64 AddrUS.a_gzfread_1) a3 a4' a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 AddrUS.f_gz_error) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Ha3 Hc L1 L2 L3 L4 E05 Hs Hov HK.
  unfold gz_cells, c4, c8 in Hc. subst p.
  pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R.
  pose proof (bv_unsigned_in_range _ a2) as A2R. unfold bv_modulus in A2R. cbn in A2R.
  zstep. zstep. brhi_ge (bv_unsigned a1) (bv_unsigned a2) Hov.
  destruct E05 as [E0|E5].
  - rewrite E0 in Hc. zstep. zstep. brc.
    zstep. zstep. zstep. zstep. zstep. apply HK.
  - rewrite E5 in Hc. zstep. zstep. brc. zstep. zstep. brc.
    zstep. zstep. zstep. zstep. zstep. apply HK.
Qed.

 
Lemma gzfreadU_T5 : forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (P : machine_state -> Prop),
  0 < bv_unsigned a1 -> 0 < bv_unsigned a1 * bv_unsigned a2 < 2^64 ->
  evt PS P
     (MS (mkR (Z_to_bv 64 (AddrUS.f_gzfread + 216)) sp gp tp t0 t1 t2 a1 s1 a3 a0
              (Z_to_bv 64 (bv_unsigned a1 * bv_unsigned a2)) a3 a0 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
         F (Z_to_bv 64 AddrUS.f_gz_read) fc None m (seg_rom PS)) ->
  evt PS P (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 140)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Hs Hn HK.
  pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R.
  pose proof (bv_unsigned_in_range _ a2) as A2R. unfold bv_modulus in A2R. cbn in A2R.
  zstep. zstep. brhi_lt (bv_unsigned a1) (bv_unsigned a2) (proj2 Hn).
  zstep. zstep.
  rewrite (fr_eqb_lit0 _ Hn). cbv iota.
  zstep. zstep. zstep. zstep. zstep.
  exact HK.
Qed.

 
Lemma gzfreadU_after_b2 : forall (RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (junk : list byte) (P : machine_state -> Prop),
  rw_cells PS m (q - 48) [CB 8 junk; C8 S3; C8 S2; C8 S1; C8 S0; C8 RA] ->
  stk PS m lo (q - 48) -> lo <= q - 48 -> 0 <= q < 2^64 ->
  (forall a0', a0' = Z_to_bv 64 0 -> stk PS m lo q ->
     P (MS (mkR RA (Z_to_bv 64 q) gp tp t0 t1 t2 S0 S1 a0' a1 a2 a3 a4 a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (ret_pc RA) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 184)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros FR ST LOq Q64 HK.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST q.
  zstep.
  try (replace (q - 48 + 48) with q by lia).
  apply evt_done. apply HK; [reflexivity | exact ST].
Qed.



Lemma gzfreadU_after_b3 : forall (RA S0 S1 S2 S3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (q lo : Z) (junk : list byte) (P : machine_state -> Prop),
  0 < bv_unsigned s0 ->
  rw_cells PS m (q - 48) [CB 8 junk; C8 S3; C8 S2; C8 S1; C8 S0; C8 RA] ->
  stk PS m lo (q - 48) -> lo <= q - 48 -> 0 <= q < 2^64 ->
  (stk PS m lo q ->
     P (MS (mkR RA (Z_to_bv 64 q) gp tp t0 t1 t2 S0 S1 (mul_div M_DIVU a0 s0) a1 a2 a3 a4 a5 a6 a7 S2 S3 s4 s5 s6 s7 s8 s9
              s10 s11 t3 t4 t5 t6) F (ret_pc RA) fc None m (seg_rom PS))) ->
  evt PS P (MS (mkR ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                            s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 (AddrUS.f_gzfread + 216)) fc None m (seg_rom PS)).
Proof.
  intros until P. intros Hs0 FR ST LOq Q64 HK.
  zstep. rewrite (GzRdOpsWalkKitP.rdk_eqb0_false s0 Hs0). cbv iota.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
  release_frame FR ST q.
  zstep.
  try (replace (q - 48 + 48) with q by lia).
  apply evt_done. apply HK. exact ST.
Qed.



Lemma frU_fread_lit : forall m : mem, Mem.mem_inv PS m ->
  exists slack : list byte,
    let a := AddrUS.a_gzfread_1 in let s := GzRdOpsM.msg_fread_ovf in
    0 < a /\ a + Z.of_nat (length s) + 8 <= 2^47
    /\ Mem.bytes_at PS m a (zbytes (s ++ [0])) /\ Forall (fun c => 0 < c < 256) s /\ Z.of_nat (length s) <= 40
    /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr PS (Z_to_bv 64 x) = true)
    /\ Mem.bytes_at PS m (a + Z.of_nat (length s) + 1) slack
    /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7.
Proof.
  intros m MI.
  assert (ES : GzRdOpsM.msg_fread_ovf = RoLitU.GzMsg.size_t_ovf) by (vm_compute; reflexivity).
  rewrite ES.
  pose proof (RoLitU.gz_ro_lits_ok AddrUS.a_gzfread_1 RoLitU.GzMsg.size_t_ovf
                ltac:(repeat (first [left; reflexivity | right]))) as (RO & BY & BR).
  set (b := AddrUS.a_gzfread_1 + Z.of_nat (length RoLitU.GzMsg.size_t_ovf) + 1).
  exists (GzMsgRoKitP.rom_slack PS b (Z.to_nat ((- b) mod 8))).
  cbv zeta. fold b.
  assert (LS : Z.of_nat (length RoLitU.GzMsg.size_t_ovf) = 32) by reflexivity.
  split; [lia|]. split; [lia|].
  split; [exact (BY m MI)|]. split; [exact BR|]. split; [lia|]. split; [exact RO|].
  split.
  - apply GzMsgRoKitP.rom_slack_at; [exact MI| unfold b; lia| unfold b; rewrite LS; apply Z.leb_le; vm_compute; reflexivity|].
    unfold b. vm_compute. reflexivity.
  - rewrite GzMsgRoKitP.rom_slack_length. unfold b. rewrite LS. split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

 
Lemma fr_CB0 : forall (m : mem) a, 0 <= a <= 2^64 -> rw_cells PS m a [CB 0 []].
Proof.
  intros m a H. split; [split|].
  - cbn. split; [reflexivity | exact I].
  - cbn [cells_bytes cbytes]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - cbn [cells_size csize]. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
Qed.

Lemma fread_len_nonneg : forall size nitems, 0 <= size -> 0 <= nitems -> 0 <= GzRdOpsP.fread_len size nitems.
Proof. intros s n Hs Hn. unfold GzRdOpsP.fread_len. destruct (_ || _); [nia | lia]. Qed.

 
Lemma fr_zliftS_run_eq : forall {A} (m m' : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState) Q ms,
  m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H. unfold ZHooksS.zliftS in *.
  apply ZcLift.implMD_get_l. apply ZcLift.implMD_get_r in H. cbv beta in *. rewrite E. exact H.
Qed.

 
Lemma fr_divu_wz : forall a b, 0 <= a < 2^64 -> 0 < b < 2^64 ->
  mul_div M_DIVU (Z_to_bv 64 a) (Z_to_bv 64 b) = Z_to_bv 64 (a / b).
Proof.
  intros a b Ha Hb. rewrite SeqExec.m_divu by (rewrite unsigned_lit by lia; lia).
  unfold SeqExec.v_divu. rewrite !unsigned_lit by lia. reflexivity.
Qed.

 
Lemma fr_sbind_ret : forall {G A B : Type} (a : A) (k : A -> ZIface.SM G B), ZIface.sbind (ZIface.sret a) k = k a.
Proof. reflexivity. Qed.

 
Lemma fr_munch1_word : forall (m m' : mem) l h (x : word), Frame.munch [(l, h)] m m' ->
  (bv_unsigned x < l \/ h <= bv_unsigned x) -> m' x = m x.
Proof. intros m m' l h x MU Hx. apply MU. cbn [Frame.outside]. split; [lia | exact I]. Qed.

Lemma fr_magree_of_munch1 : forall (m m' : mem) l h,
  Frame.munch [(l, h)] m m' -> Frame.wmono PS m m' ->
  DrvAgree.magree PS (fun a => a < l \/ h <= a) m m'.
Proof.
  intros m m' l h MU WM a Ha Hp. split.
  - apply MU. rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | exact I].
  - apply WM.
Qed.

 
Lemma fr_gz_cells_size : forall g pa ma ia oa nx st0 jk hw ef rs fn ni no ao (pad1 pad2 zr1 zr2 : list byte),
  length pad1 = 4%nat -> length pad2 = 4%nat -> length zr1 = 12%nat -> length zr2 = 76%nat ->
  Z.of_nat (cells_size (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)) = 248.
Proof.
  intros g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L1 L2 L3 L4.
  unfold gz_cells, c4, c8. cbn [cells_size csize]. rewrite ?L1, ?L2, ?L3, ?L4. reflexivity.
Qed.

 
Lemma fr_err_x_nomsg : forall L p g a, gz_msg g = GzNoMsg -> GzOpenS.gz_error_x L p g a -> p <= a < p + 248.
Proof.
  intros L p g a HM [Ha|[Ha|(bb & Hfb & _)]]; [lia| lia|].
  unfold gz_msg_freed in Hfb. rewrite HM in Hfb. discriminate.
Qed.



Definition fr_keep (P : Prop) : Prop := P.

 
Lemma fr_err_none_sys : forall g err gh a gh',
  GzErrorS.gz_error_h (ZHooksS.hooksS ZHooksD.G0) g err None gh = Prog.MRet (a, gh') ->
  ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh /\ ZHooksS.gs_errno gh' = ZHooksS.gs_errno gh.
Proof.
  intros g err gh a gh' E. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|];
    cbv beta iota delta [ZIface.sbind ZIface.sret ZHooksS.hooksS ZHooksS.gh_free ZHooksS.tramp_free ZHooksS.gs_with] in E;
    injection E as _ Eg; subst gh'; split; reflexivity.
Qed.

 
Lemma fr_nr_implM : forall (A : Type) (model : ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS A) (r : A)
    (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (st : PState)
    (Q : A * DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> PState -> machine_state -> Prop) (ms : machine_state),
  model (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = Prog.MRet (r, ZHooksS.gs0 d) ->
  evt PS (Q (r, d) st) ms ->
  implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 model d) st Q ms.
Proof.
  intros A model r d st Q ms HR HE.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free PS A ZHooksD.G0 model d r (ZHooksS.gs0 d) st Q ms HR)).
  cbn [ZHooksS.gs_log ZHooksS.gs0 rev ZHooksD.replayD].
  change (implM PS (DslMonad.bindD (DslMonad.modifyD (ZliftSKitP.zexit (ZHooksS.gs0 d)))
                                (fun _ => DslMonad.retD r) d) st Q ms).
  apply ZcLift.implMD_modify_l. rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

Section GzFreadWRKU.
  Context {rc : runConstT}.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable sched_rep : mem -> DState.dstate bptr DslZlibS.zt DslZlibS.zobj -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable GZFREAD_DEPTH_SU : Z.
  Variable rclientS : list block -> Z -> Z -> Prop.
   
  Variable str_out : Z -> Z -> Prop.
  Variables GZREAD_DEPTH_SU GZERROR_DEPTH_SU : Z.
  Hypothesis RPRES_REFL : forall LB sp X m, rpresS LB sp X m m.
  Hypothesis BMAPIN : GzCallP.BMAP_IN bmapS.
   
  Hypothesis GZ_RHEAP_FRAME : @GzCallP.GZ_RHEAP_FRAME rc PS RHEAP.
  Hypothesis GZ_RHEAP_BELOW : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis GZ_RPRES_STK : @GzCallP.GZ_RPRES_STK rc PS rpresS.
  Hypothesis GZ_RAUXV_FRAME : @GzCallP.GZ_RAUXV_FRAME rc PS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GzCallP.GZ_SCHED_FRAME PS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_PRELRO_FRAME : @GzCallP.GZ_PRELRO_FRAME rc PS prelro0S.
  Hypothesis GZ_TLS_BELOW : @GzCallP.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RHEAP_HSTORE : @GzCallP.GZ_RHEAP_HSTORE rc PS RHEAP.
  Hypothesis GZ_RPRES_X : @GzCallP.GZ_RPRES_X rc PS rpresS.
  Hypothesis GZ_RAUXV_HSTORE : @GzCallP.GZ_RAUXV_HSTORE rc PS RHEAP rauxv_okS.
  Hypothesis GZ_HEAP_APART_XSYS : GzCallP.GZ_HEAP_APART_XSYS SB RHEAP sched_fp RATPS.
  Hypothesis GZ_RPRES_CLIENT : GzCallP.GZ_RPRES_CLIENT PS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME PS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME PS gz_infrep.
   
  Hypothesis GZ_RHEAP_NOTRO : forall st LB m k x, RHEAP st LB m -> In k LB -> blk_addr k <= x < blk_addr k + blk_size k ->
    Mem.ro_addr PS (Z_to_bv 64 x) = false.
   
  Hypothesis READ : @GzReadSUW.gz_read_stmtSUW2 rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
    rclientS bmapS gz_defrep gz_infrep GZREAD_DEPTH_SU.
  Hypothesis ERR : @GzOpenSU.gz_error_spec_sU_stmtD rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
    rauxv_okS str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_DEPTH_SU.
   
  Hypothesis STR_FREAD : str_out AddrUS.a_gzfread_1 33.
   
  Hypothesis GZ_RCLIENT_MONO : GzCallP.GZ_RCLIENT_MONO rclientS.
   
  Hypothesis GZ_PRELRO_RPRES : GzCallP.GZ_PRELRO_RPRES SB RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GzCallP.GZ_TLS_CLIENT SB sched_fp RATPS rclientS.
  Hypothesis GZ_RHEAP_TLS : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_BMAP_KEEP : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Hypothesis RUNW2 : GzReadRunW2.gz_read_runW2_stmt.
   
  Hypothesis DEPTH : 0 <= GZREAD_DEPTH_SU /\ 0 <= GZERROR_DEPTH_SU
    /\ 48 + GZREAD_DEPTH_SU <= GZFREAD_DEPTH_SU /\ 48 + GZERROR_DEPTH_SU <= GZFREAD_DEPTH_SU.

   
  Lemma fr_nr_post : forall (D TICKS : Z) (m : mem) (st : PState) (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj)
      (LB LBL : list block) (ra sp tp : word) (fc : bv 32) (lo B : Z) (X : Z -> Prop),
    @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B ->
    GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp tp LB LBL X lo m st d
      m LBL fc B.
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B X Hpre.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & _ & (HSYS & HSTK & _ & HMI & _) & (HERR & _) & HSCH & _ & HBRK).
    destruct Hxpre as (_ & _ & _ & HFRM & _ & _ & _ & _ & _ & _ & _ & HIDS).
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    exact (conj (conj HMI (conj HSTK (conj HAUX (conj HR (conj HL (conj (RPRES_REFL _ _ _ _) (conj HSYS (conj HERR
                  (conj HSCH (fun k Hk => or_introl Hk)))))))))) (conj (conj HFRM HBRK) (conj HND HIDS))).
  Qed.

   
  Lemma fr_magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree PS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof. intros LB sp X m m' RP a Ha [Hc Hx]. exact (GZ_RPRES_CLIENT LB sp X m m' a RP Ha Hc Hx). Qed.

   
  Lemma fr_keep_frame : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z)
      (cs : list cell),
    GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp' tp LB LBL X lo m1
      st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys SB sched_fp tp a) ->
    rw_cells PS m1 S cs -> rw_cells PS m2 S cs.
  Proof.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree PS _ m1 m2 S cs (fr_magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply GZ_RCLIENT_ABOVE; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma fr_keep_client : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B A : Z)
      (cs : list cell),
    GzCallP.gz_call_post PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS sp' tp LB LBL X lo m1
      st2 d2 m2 LBL2 fc2 B ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) ->
       rclientS (LB ++ LBL) (bv_unsigned sp') a /\ ~ X a /\ ~ GzCallP.gz_xsys SB sched_fp tp a) ->
    rw_cells PS m1 A cs -> rw_cells PS m2 A cs.
  Proof.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B A cs ((_ & _ & _ & _ & _ & RP & _) & _) HX C.
    apply (DrvAgree.rw_cells_magree PS _ m1 m2 A cs (fr_magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. destruct (HX a Ha) as (H1 & H2 & H3). split; [exact H1|].
    intros [H|H]; [exact (H2 H)| exact (H3 H)].
  Qed.

   
  Lemma fr_in_heap_lbl : forall bl LB LBL g, GzStateP.gz_in_heap (bmapS bl LBL) g (LB ++ LBL) ->
    GzStateP.gz_in_heap (bmapS bl LBL) g LBL.
  Proof.
    intros bl LB LBL g (ND & IN & ID). split; [exact ND|]. split; [|exact ID].
    intros bb Hb. destruct (IN bb Hb) as (k & Hk & _). exists k. split; [exact Hk| exact (BMAPIN _ _ _ _ Hk)].
  Qed.

   
  Lemma fr_in_heap_app : forall L g LB LBL, GzStateP.gz_in_heap L g LBL -> GzStateP.gz_in_heap L g (LB ++ LBL).
  Proof.
    intros L g LB LBL (ND & IN & ID). split; [exact ND|]. split; [|exact ID].
    intros bb Hb. destruct (IN bb Hb) as (k & Hk & Hin). exists k. split; [exact Hk| apply in_or_app; right; exact Hin].
  Qed.

   
  Lemma fr_err_x_fp : forall L p g a, gz_apart L g p -> blk_is L (gz_self g) p 248 ->
    GzOpenS.gz_error_x L p g a -> gzfp L p g a.
  Proof.
    intros L p g a AP BS [Ha|[Ha|(bb & Hfb & Hbfp)]]; [left; lia| left; lia|].
    unfold gz_msg_freed in Hfb. destruct (gz_msg g) as [|b0 s0] eqn:EM; [discriminate|].
    destruct (_ =? _); [discriminate|]. injection Hfb as Eb. subst b0.
    pose proof (in_owned_msg g bb s0 EM) as IO.
    destruct Hbfp as (b1 & k & [<-|[]] & Lk & Hk). right. exists bb, k.
    split; [change (gz_blks g) with (gz_self g :: gz_owned g); right; exact IO|].
    split; [exact (owned_not_self L g p bb AP BS IO)|]. split; [exact Lk| exact Hk].
  Qed.

   
  Lemma fr_fp_in_blks : forall bl LB LBL p g a, blk_is (bmapS bl LBL) (gz_self g) p 248 ->
    gzfp (bmapS bl LBL) p g a -> GzCallP.gz_in_blks (LB ++ LBL) a.
  Proof.
    intros bl LB LBL p g a (k & Hk & Ha & Hs) [Hp|(bb & k' & _ & _ & Hk' & Hr)].
    - exists k. split; [apply in_or_app; right; exact (BMAPIN _ _ _ _ Hk)| lia].
    - exists k'. split; [apply in_or_app; right; exact (BMAPIN _ _ _ _ Hk')| first [exact Hr | lia]].
  Qed.

   
  Lemma fr_frame_not_xsys48 : forall (D TICKS : Z) (m : mem) (st : PState)
      (d : DState.dstate bptr DslZlibS.zt DslZlibS.zobj) (LB LBL : list block) (ra sp tp : word) (fc : bv 32) (lo B : Z),
    48 <= D ->
    @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S D TICKS m st d LB LBL
      ra sp tp fc lo B ->
    forall a, bv_unsigned sp - 48 <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys SB sched_fp tp a.
  Proof.
    intros D TICKS m st d LB LBL ra sp tp fc lo B HD
      ((_ & _ & _ & _ & _ & (_ & _ & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (GZ_SCHED_BELOW _ H). lia.
  Qed.

  

  Definition frU_contract (p : Z) (g : gzst) (b size nitems : Z) (f sf : nat) : Prop :=
    @GzRdOpsP.rdo_contractKB rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep rclientS _ (GzRdOpsP.rd_file_ok g) GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W AddrUS.f_gzfread
      (fun hk => GzRdOpsM.gzfread_m StrError.strerror_m (@GzErrorS.gz_error_h) (@GzReadFuel.rd_look StrError.strerror_m)
                   (@GzReadFuel.rd_decomp StrError.strerror_m f) hk f sf f size nitems g)
      (fun r => fst (fst r)) p g
      (fun a0 a1 a2 a3 => bv_unsigned a0 = b /\ bv_unsigned a1 = size /\ bv_unsigned a2 = nitems /\ bv_unsigned a3 = p
         /\ 0 < p /\ 0 < b)
      (fun g => GzHandleSU.gz_ptrU p /\ GzReadM.gz_rhinv g /\ GzReadRun.gz_rdW g /\ GzReadRun.gz_msgok g
         /\ (GzStateS.gz_how g = GzStateS.COPY -> GzStateS.gz_avail_in g = 0)
         /\ (GzStateS.gz_how g <> GzStateS.COPY -> GzStateS.gz_eof g <> 0 -> GzStateS.gz_again g = 0 \/ GzStateS.gz_avail_in g = 0)
         /\ (GzStateS.gz_size g = 0 -> GzStateS.gz_how g = GzStateS.LOOK /\ GzStateS.gz_again g = 0)
         /\ GzBoundS.gz_bndU g)
      (fun m L tp => errno_addr tp mod 4 = 0
         /\ GzRdOpsP.buf_pre_nl PS SB sched_fp p g b (GzRdOpsP.fread_len size nitems) m L tp
         /\ (forall m1 m2 : mem, prelro0S m1
               -> (forall x : word, ~ GzReadP.in_buf b (GzRdOpsP.fread_len size nitems) (bv_unsigned x) -> m2 x = m1 x)
               -> prelro0S m2))
      (GzReadP.in_buf b (GzRdOpsP.fread_len size nitems))
      (fun r _ _ m' L' => let '(_, bytes, g') := r in
         GzReadP.rep PS gz_defrep gz_infrep m' L' p g' /\ GzReadM.gz_rhinv g' /\ GzReadRun.gz_rdW g'
         /\ (GzStateS.gz_how g' = GzStateS.COPY -> GzStateS.gz_avail_in g' = 0)
         /\ GzReadP.buf_bytes PS b bytes m'
         /\ (exists junk', rw_cells PS m' b [CB (Z.to_nat (GzRdOpsP.fread_len size nitems)) junk'])
         /\ Z.of_nat (length bytes) <= GzRdOpsP.fread_len size nitems).

   
  Lemma frU_caseA :
    forall p g b size nitems f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      (size * nitems <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
      (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = true ->
      frU_contract p g b size nitems f sf.
  Proof.
    intros p g b size nitems f sf Hf Hsf Hlen EA.
    unfold frU_contract, GzRdOpsP.rdo_contractKB, GzRdOpsP.rdo_contractBX.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hh Hd Hx HW1 HW2.
    destruct Hh as (HPU & Hrh & Hrdw & Hmsg & Hcopy & Hea & Hsz0 & Hbnd).
    let T := type of Hsz0 in change (fr_keep T) in Hsz0.
    let T := type of Hbnd in change (fr_keep T) in Hbnd.
    let T := type of Hcopy in change (fr_keep T) in Hcopy.
    let T := type of Hea in change (fr_keep T) in Hea.
    let T := type of Hlen in change (fr_keep T) in Hlen.
    destruct Hx as (HEA4 & Hx).
    destruct Hargs as (Ha0 & Ha1 & Ha2 & Ha3 & Hp & Hb).
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Ha0 in A0R.
    pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R. rewrite Ha1 in A1R.
    pose proof (bv_unsigned_in_range _ a2) as A2R. unfold bv_modulus in A2R. cbn in A2R. rewrite Ha2 in A2R.
     
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & _ & _ & Hh0 & Hnx & _ & _ & _ & Ag01 & _ & _ & _ & _ & _ & Hsz & _).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & _ & _ & _ & HAP).
    pose proof (GzRdOpsWalkKitP.rdk_ranges_err g Hrg) as Herr.
    pose proof Hself as Hself0.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct DEPTH as (DR0 & DE0 & DR48 & DE48).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
     
    assert (HPB : p + 248 <= ATOP).
    { pose proof HIH as HIH0. destruct HIH0 as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hksz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia. }
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    assert (LOq : lo <= q - 48) by lia.
    assert (HAPL : p + 248 <= lo) by (clear - HPB HATOP; lia).
     
    assert (UFPm : forall m0 : mem, (forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m0 x = m x) ->
              forall a, gzfp L p g a -> m0 (wa a) = m (wa a)).
    { intros m0 Uq a Ha. apply Uq. rewrite wa_unsigned.
      + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
        pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
        destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia.
      + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
        pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
        destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk). lia. }
      apply andb_prop in EA. destruct EA as [EA Eh]. apply andb_prop in EA. destruct EA as [Es Eg].
      apply Z.eqb_eq in Eg. apply Z.eqb_eq in Eh.
      pose proof (GzRdOpsWalkKitP.rdk_serious_ne g Es) as [N0 N5].
      apply fr_nr_implM with (r := (0, [], g)).
      { unfold GzRdOpsM.gzfread_m. rewrite Hm, Z.eqb_refl, Es, Eg, Eh. reflexivity. }
      rewrite Esp.
      apply (gzfreadU_early ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha3 HPU Hm Herr N0 N5 Eg Eh
               Hc L1 L2 L3 L4 HSTK LOq SPR HAPL HMI).
      intros m0 a0' a4' a5' E0 MU WM MI0 STq _.
      assert (Uq : forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m0 x = m x)
        by (intros x Hxx; exact (fr_munch1_word m m0 (q - 48) q x MU Hxx)).
      assert (MA : DrvAgree.magree PS (fun a => a < q - 48 \/ q <= a) m m0)
        by exact (fr_magree_of_munch1 m m0 (q - 48) q MU WM).
      assert (Hrep0 : GzReadP.rep PS gz_defrep gz_infrep m0 L p g)
        by exact (gzrep_agree PS gz_defrep gz_infrep m m0 L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) (UFPm m0 Uq)).
      cbv beta iota.
      exists t0, t1, t2, a1, a2, a3, a4', a5', a6, a7, t3, t4, t5, t6, F, fc, m0, LBL.
      split; [subst a0'; reflexivity|].
      split.
      { apply (@GzDpostSeqP.gz_call_post_frame rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                 rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                 GZ_SCHED_BELOW GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) tp fc lo B
                 (q - 48) m0).
        - rewrite <- Esp. exact Hpre.
        - rewrite unsigned_lit by lia. lia.
        - rewrite unsigned_lit by lia. exact MU.
        - exact WM.
        - exact MI0.
        - rewrite unsigned_lit by lia. exact STq. }
      split; [unfold GzCallP.gz_lkeep; intros x e k _ _ Hk; exact (BMAPIN _ _ _ _ Hk)|].
      split; [exact Hrep0|].
      split; [exact Hrh|]. split; [exact Hrdw|]. split; [exact Hcopy|].
      split; [unfold GzReadP.buf_bytes; cbn [length map]; apply fr_CB0; lia|].
      split.
      { destruct Hx as ((((junkb & Hwin) & _) & _) & _). exists junkb.
        apply (DrvAgree.rw_cells_magree PS _ m m0 _ _ MA Hwin). intros a Ha.
        cbn [cells_size csize] in Ha.
        assert (FL0 : 0 <= GzRdOpsP.fread_len size nitems) by (apply fread_len_nonneg; lia).
        destruct (HW1 a ltac:(unfold GzReadP.in_buf; lia)) as [HWa _]. lia. }
      cbn [length Z.of_nat]. apply fread_len_nonneg; lia.
  Qed.

   
  Lemma frU_caseB0 :
    forall p g b size nitems f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      (size * nitems <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
      (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false -> gz_again g = 0 ->
      frU_contract p g b size nitems f sf.
  Proof.
    intros p g b size nitems f sf Hf Hsf Hlen EA Ag0.
    unfold frU_contract, GzRdOpsP.rdo_contractKB, GzRdOpsP.rdo_contractBX.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hh Hd Hx HW1 HW2.
    destruct Hh as (HPU & Hrh & Hrdw & Hmsg & Hcopy & Hea & Hsz0 & Hbnd).
    let T := type of Hsz0 in change (fr_keep T) in Hsz0.
    let T := type of Hbnd in change (fr_keep T) in Hbnd.
    let T := type of Hcopy in change (fr_keep T) in Hcopy.
    let T := type of Hea in change (fr_keep T) in Hea.
    let T := type of Hlen in change (fr_keep T) in Hlen.
    destruct Hx as (HEA4 & Hx).
    destruct Hargs as (Ha0 & Ha1 & Ha2 & Ha3 & Hp & Hb).
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Ha0 in A0R.
    pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R. rewrite Ha1 in A1R.
    pose proof (bv_unsigned_in_range _ a2) as A2R. unfold bv_modulus in A2R. cbn in A2R. rewrite Ha2 in A2R.
     
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & _ & _ & Hh0 & Hnx & _ & _ & _ & Ag01 & _ & _ & _ & _ & _ & Hsz & _).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & _ & _ & _ & HAP).
    pose proof (GzRdOpsWalkKitP.rdk_ranges_err g Hrg) as Herr.
    pose proof Hself as Hself0.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct DEPTH as (DR0 & DE0 & DR48 & DE48).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
     
    assert (HPB : p + 248 <= ATOP).
    { pose proof HIH as HIH0. destruct HIH0 as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hksz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia. }
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    assert (LOq : lo <= q - 48) by lia.
    assert (HAPL : p + 248 <= lo) by (clear - HPB HATOP; lia).
     
    assert (UFPm : forall m0 : mem, (forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m0 x = m x) ->
              forall a, gzfp L p g a -> m0 (wa a) = m (wa a)).
    { intros m0 Uq a Ha. apply Uq. rewrite wa_unsigned.
      + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
        pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
        destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia.
      + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
        pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
        destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk). lia. }
      assert (Hhv : 0 <= gz_have g < 2^31).
      { split; [exact Hh0|]. destruct (Z.eq_dec (gz_have g) 0) as [E|E]; [lia|].
        destruct (Hnx ltac:(lia)) as [N0' N1']. lia. }
        assert (Uq0 : ATOP <= lo) by exact HATOP.
        to_evtP.
        rewrite Esp.
        apply (gzfreadU_prefix ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha3 HPU Hm Herr (or_introl Ag0)
                 Hhv EA Hc L1 L2 L3 L4 HSTK LOq SPR HAPL HMI).
        intros m0 junk a4' a5' MU WM MI0 ST0 FR Hc0.
        assert (Uq : forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m0 x = m x)
          by (intros x Hxx; exact (fr_munch1_word m m0 (q - 48) q x MU Hxx)).
        assert (MA : DrvAgree.magree PS (fun a => a < q - 48 \/ q <= a) m m0)
          by exact (fr_magree_of_munch1 m m0 (q - 48) q MU WM).
        apply (gzfreadU_again0 ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m0 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha3 Hm Ag0
                 Hc0 L1 L2 L3 L4).

        intros a4''.
        apply evt_done.
         
        assert (UFP : forall a, gzfp L p g a -> m0 (wa a) = m (wa a)).
        { intros a Ha. apply Uq. rewrite wa_unsigned.
          + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
            pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
            destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia.
          + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
            pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
            destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk). lia. }
        assert (Hrep0 : GzReadP.rep PS gz_defrep gz_infrep m0 L p g)
          by exact (gzrep_agree PS gz_defrep gz_infrep m m0 L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
        assert (Hpath : GzPathS.gz_path_ok g)
          by (destruct Hrh as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&HP); exact HP).
        pose proof Hd as Hd0. destruct Hd0 as (Hfile & Hswf & Herrno).
        let T := type of Hfile in change (fr_keep T) in Hfile.
        let T := type of Herrno in change (fr_keep T) in Herrno.
        assert (HNOTRO : forall bb k x, L bb = Some k -> blk_addr k <= x < blk_addr k + blk_size k ->
                           Mem.ro_addr PS (Z_to_bv 64 x) = false).
        { intros bb k x Hk Hxk. apply (GZ_RHEAP_NOTRO st (LB ++ LBL) m k x HR); [|exact Hxk].
          apply in_or_app. right. exact (BMAPIN _ _ _ _ Hk). }
        match goal with |- implM _ _ _ ?Q _ => set (QQ := Q) end.
         
        assert (KR : forall a0' a1' a2' a4x, a0' = Z_to_bv 64 0 -> stk PS m0 lo q ->
                  QQ ((0, [], g), d) st
                    (MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0 s1 a0' a1' a2' a3 a4x a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                             s10 s11 t3 t4 t5 t6) F (ret_pc ra) fc None m0 (seg_rom PS))).
        { intros a0' a1' a2' a4x E0 STq. subst QQ. cbv beta iota.
          exists t0, t1, t2, a1', a2', a3, a4x, a5', a6, a7, t3, t4, t5, t6, F, fc, m0, LBL.
          split; [subst a0'; reflexivity|].
          split.
          { apply (@GzDpostSeqP.gz_call_post_frame rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                     rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RPRES_STK GZ_RAUXV_FRAME GZ_SCHED_FRAME
                     GZ_SCHED_BELOW GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) tp fc lo B
                     (q - 48) m0).
            - rewrite <- Esp. exact Hpre.
            - rewrite unsigned_lit by lia. lia.
            - rewrite unsigned_lit by lia. exact MU.
            - exact WM.
            - exact MI0.
            - rewrite unsigned_lit by lia. exact STq. }
          split; [unfold GzCallP.gz_lkeep; intros x e k _ _ Hk; exact (BMAPIN _ _ _ _ Hk)|].
          split; [exact Hrep0|].
          split; [exact Hrh|]. split; [exact Hrdw|]. split; [exact Hcopy|].
          split; [unfold GzReadP.buf_bytes; cbn [length map]; apply fr_CB0; lia|].
          split.
          { destruct Hx as ((((junkb & Hwin) & _) & _) & _). exists junkb.
            apply (DrvAgree.rw_cells_magree PS _ m m0 _ _ MA Hwin). intros a Ha.
            cbn [cells_size csize] in Ha.
            assert (FL0 : 0 <= GzRdOpsP.fread_len size nitems) by (apply fread_len_nonneg; lia).
            destruct (HW1 a ltac:(unfold GzReadP.in_buf; lia)) as [HWa _]. lia. }
          cbn [length Z.of_nat]. apply fread_len_nonneg; lia. }
        destruct (Z.eq_dec size 0) as [S0|S0].
        {  
          apply fr_nr_implM with (r := (0, [], g)).
          { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, EA, Ag0, Z.eqb_refl.
            cbn [negb]. rewrite fr_sbind_ret. cbv beta. rewrite S0. reflexivity. }
          apply (gzfreadU_T1 ra s0 s1 s2 s3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4'' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                   s11 t3 t4 t5 t6 F fc m0 q lo _ _ ltac:(rewrite Ha1; exact S0) FR ST0 LOq SPR).
          intros a0' a1' a2' a4x E0 STq. exact (KR a0' a1' a2' a4x E0 STq). }
        destruct (Z_le_gt_dec (2^64) (size * nitems)) as [Ov|Nov].
        {  
          destruct (GzReadM.gz_serious g) eqn:Es.
          {  
            pose proof (GzRdOpsWalkKitP.rdk_serious_ne g Es) as [N0 N5].
            apply fr_nr_implM with (r := (0, [], g)).
            { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, Es, EA, Ag0, Z.eqb_refl.
              cbn [negb]. rewrite fr_sbind_ret. cbv beta.
              rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.leb_le _ _) Ov), Es. reflexivity. }
            apply (gzfreadU_T2 ra s0 s1 s2 s3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4'' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                     s10 s11 t3 t4 t5 t6 F fc m0 q lo p junk g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1
                     zr2 _ Ha3 Hc0 L1 L2 L3 L4 Herr N0 N5 ltac:(lia) ltac:(rewrite Ha1, Ha2; exact Ov) FR ST0 LOq SPR).
            intros a0' a1' a2' a4x E0 STq. exact (KR a0' a1' a2' a4x E0 STq). }
          {  
            assert (E05 : gz_err g = 0 \/ gz_err g = -5).
            { unfold GzReadM.gz_serious in Es.
              destruct (Z.eqb_spec (gz_err g) ZIface.Z_OK) as [E|E]; [left; exact E|].
              destruct (Z.eqb_spec (gz_err g) ZIface.Z_BUF_ERROR) as [E'|E']; [right; exact E'|]. discriminate. }
            apply (fr_zliftS_run_eq _ (fun hk => ZIface.sbind
                     (GzErrorS.gz_error_h hk g ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf))
                     (fun g2 => ZIface.sret (0, @nil Z, g2)))).
            { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, Es, EA, Ag0, Z.eqb_refl.
              cbn [negb]. rewrite fr_sbind_ret. cbv beta.
              rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.leb_le _ _) Ov), Es. reflexivity. }
            assert (REQ : forall s, Some GzRdOpsM.msg_fread_ovf = Some s -> forall b0,
                            ZLiftFacts.req_okT (ZHooksD.ZA b0 (gz_msg_size g s))).
            { intros s Hs b0. injection Hs as <-. apply GzCompRunPf.msg_req_ok; [exact Hpath | cbn; lia]. }
            pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf)
                          (gz_blks g) Hmsg (Permutation.Permutation_refl _) REQ) as RUN2.
            destruct (RUN2 (ZHooksS.gs0 d) Hswf)
              as (a2r & gh2 & es2 & Erun2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & (_ & alloc2 & Ea2)).
            eapply (@GzLiftSeqP.gzl_seq PState bptr raw_malloc raw_free PS gzst (Z * list Z * gzst) ZHooksD.G0
                      (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf))
                      (fun g2 _ => ZIface.sret (0, @nil Z, g2)) d 1 1 0 0 (gz_blks g) _ (fun _ => [])
                      (fun _ _ _ => True)).
            - exact Hswf.
            - exact RUN2.
            - intros x1 kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
            - intros x1. apply GzRunFacts.gz_lfr_ret.
            - eapply (GzLiftSeqP.gzl_implM_leaves PS _
                        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                           (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf)))
                        d st).
              2: { exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d a2r gh2 Erun2). }
              to_evtP.
              apply (gzfreadU_T3 ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4'' a5' a6 a7 s2 s3 s4 s5 s6 s7
                       s8 s9 s10 s11 t3 t4 t5 t6 F fc m0 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _
                       Ha3 Hc0 L1 L2 L3 L4 E05 ltac:(lia) ltac:(rewrite Ha1, Ha2; exact Ov)).
              intros a4x. apply evt_done.
              apply (ERR (Z_to_bv 64 (AddrUS.f_gzfread + 184)) (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a3
                       (Z_to_bv 64 (-2)) (Z_to_bv 64 AddrUS.a_gzfread_1) a3 a4x a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                       s10 s11 t3 t4 t5 t6 F fc m0 st d LB LBL p g ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf)
                       lo B).
              + exact Ha3.
              + exact HPU.
              + vm_compute. reflexivity.
              + unfold gz_s32, ZIface.Z_STREAM_ERROR. lia.
              + rewrite unsigned_lit by lia.
                destruct (frU_fread_lit m0 MI0) as (slk & A0 & AE & BY & BR & LEN & RO & SL & SLB).
                eapply GzMsgRoKitP.gz_msg_some_ok;
                  [exact A0 | exact AE | exact BY | exact BR | exact LEN | exact RO | exact SL | exact SLB
                  | exact STR_FREAD |].
                intros x Hxa.
                eapply GzMsgRoKitP.gz_error_x_not_ro;
                  [exact GZ_RHEAP_NOTRO | exact HMI | exact Hrep | exact (fr_in_heap_lbl _ LB LBL g HIH) | exact HR
                  | exact Hxa].
              + exact Hpath.
              + exact Hrep0.
              + exact (fr_in_heap_lbl _ LB LBL g HIH).
              + apply (@GzDpostSeqP.gz_call_pre_push rc PS SB RHEAP lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                         GZ_PRELRO_FRAME GZ_TLS_BELOW GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W GZERROR_DEPTH_SU
                         GzOpenS.GZERROR_TICKS m m0 st d LB LBL ra (Z_to_bv 64 (AddrUS.f_gzfread + 184)) sp tp fc
                         (q - 48) lo B Hpre DE0).
                * lia.
                * lia.
                * exact LOq.
                * replace (q - (q - 48)) with 48 by lia. reflexivity.
                * vm_compute. discriminate.
                * rewrite unsigned_lit by lia. reflexivity.
                * exact MU.
                * exact WM.
                * exact MI0.
                * exact ST0.
            -  
              intros x1 d1 st1 ms1 (HQ1 & HL1). cbn [fst snd] in HL1. destruct HL1 as (Ex1 & _). subst x1.
              destruct HQ1 as (F1 & fc1 & _ & HQ1' & _). cbv beta iota in HQ1'.
              destruct HQ1' as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                                & m2 & LBL1 & E1 & CP1 & _ & LK1 & REP1 & _).
              subst ms1.
              match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
                replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity])
              end.
              assert (FR2 : rw_cells PS m2 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
              { apply (fr_keep_frame LB LBL (Z_to_bv 64 (q - 48)) tp _ lo m0 st1 d1 m2 LBL1 fc1 B (q - 48) _ CP1).
                - rewrite unsigned_lit by lia. reflexivity.
                - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
                  + intros Hxa. apply (fr_err_x_fp L p g a HAP Hself0) in Hxa.
                    destruct Hxa as [Hxa|(bb & k & Hbb & _ & Hk & Hxa)]; [lia|].
                    pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
                    destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
                    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia.
                  + apply (fr_frame_not_xsys48 GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra sp tp fc lo B
                             ltac:(lia) Hpre). lia.
                - exact FR. }
              pose proof CP1 as CP1'. destruct CP1' as ((MI2 & ST2 & _) & _).
              rewrite unsigned_lit in ST2 by lia.
              to_evtP.
              apply (gzfreadU_after_b2 ra s0 s1 s2 s3 (Z_to_bv 64 (AddrUS.f_gzfread + 184)) gp tp t0a t1a t2a s0 s1 a0a a1a
                       a2a a3a a4a a5a a6a a7a s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 q lo junk _ FR2 ST2
                       LOq SPR).
              intros a0' E0 STq.
              apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (0, @nil Z, a2r) d1 st1 _ _)).
              apply evt_done.
              subst QQ. cbv beta iota.
              exists t0a, t1a, t2a, a1a, a2a, a3a, a4a, a5a, a6a, a7a, t3a, t4a, t5a, t6a, F1, fc1, m2, LBL1.
              split; [subst a0'; reflexivity|].
              split.
              { apply (@GzDpostSeqP.gz_call_post_seq_w rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                         GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZFREAD_DEPTH_SU
                         GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 48)) tp fc fc1 lo B
                         m0 m2 m2 (GzOpenS.gz_error_x L p g) _ st1 d1 LBL1).
                - rewrite <- Esp. exact Hpre.
                - rewrite !unsigned_lit by lia. lia.
                - intros x Hx1 _. apply Uq. rewrite !unsigned_lit in Hx1 by lia. lia.
                - exact WM.
                - exact CP1.
                - intros x _ _. reflexivity.
                - apply wmono_refl.
                - exact MI2.
                - rewrite !unsigned_lit by lia. pose proof (Frame.stk_of_rw_cells PS _ _ _ FR2) as SK.
                  cbn [cells_size csize Nat.add] in SK. replace (q - 48 + Z.of_nat 48) with q in SK by lia. exact SK.
                - intros a Ha. left. exact (fr_err_x_fp L p g a HAP Hself0 Ha). }
              split; [exact LK1|].
              assert (FL0 : GzRdOpsP.fread_len size nitems = 0).
              { unfold GzRdOpsP.fread_len. rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.ltb_ge _ _) Ov). reflexivity. }
              rewrite Ea2 in REP1 |- *.
              destruct (GzFreadAuxP.fread_err_ok g ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf) alloc2 Hrh Hrdw
                          Hcopy ltac:(cbn; auto 10)) as (RH2 & RW2 & CPY2).
              split; [exact REP1|]. split; [exact RH2|]. split; [exact RW2|]. split; [exact CPY2|].
              split; [unfold GzReadP.buf_bytes; cbn [length map]; apply fr_CB0; lia|].
              split; [rewrite FL0; exists []; apply fr_CB0; lia|].
              rewrite FL0. cbn [length Z.of_nat]. lia. }
          }
        destruct (Z.eq_dec (size * nitems) 0) as [P0|P0].
        {  
          apply fr_nr_implM with (r := (0, [], g)).
          { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, EA, Ag0, Z.eqb_refl.
            cbn [negb]. rewrite fr_sbind_ret. cbv beta.
            rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.leb_gt (2 ^ 64) (size * nitems)) ltac:(lia)), P0.
            reflexivity. }
          apply (gzfreadU_T4 ra s0 s1 s2 s3 ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4'' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10
                   s11 t3 t4 t5 t6 F fc m0 q lo _ _ ltac:(lia) ltac:(rewrite Ha1, Ha2; exact P0) FR ST0 LOq SPR).
          intros a0' a1' a2' a4x E0 STq. exact (KR a0' a1' a2' a4x E0 STq). }
        {  
          assert (Hn : 0 < size * nitems < 2^64) by nia.
          assert (HLM : size * nitems <= GzReadM.GZ_RD_LEN_MAX) by (destruct Hlen; lia).
          assert (FLE : GzRdOpsP.fread_len size nitems = size * nitems).
          { unfold GzRdOpsP.fread_len. rewrite (proj2 (Z.ltb_lt _ _) (proj2 Hn)), orb_true_r. reflexivity. }
          set (hR := fun r : list Z * gzst => (Z.of_nat (length (fst r)) / size, fst r, snd r)).
          set (mR := fun hk : ZHooksS.gzhooks ZHooksS.zgS => GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h)
                                 (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                                 hk f sf f (size * nitems) g).
          apply (fr_zliftS_run_eq _ (fun hk => ZIface.sbind (mR hk) (fun r => ZIface.sret (hR r)))).
          { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, EA, Ag0, Z.eqb_refl.
            cbn [negb]. rewrite fr_sbind_ret. cbv beta.
            rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.leb_gt (2 ^ 64) (size * nitems)) ltac:(lia)),
              (proj2 (Z.eqb_neq _ _) P0).
            reflexivity. }
          pose proof (RUNW2 g f sf (size * nitems) ltac:(lia) (conj Hrh Hmsg) Hrdw) as RUN3.
          destruct (RUN3 (ZHooksS.gs0 d) Hswf) as (r3 & gh3 & es3 & Erun3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & HR3).
          eapply (@GzLiftSeqP.gzl_seq PState bptr raw_malloc raw_free PS (list Z * gzst) (Z * list Z * gzst)
                    ZHooksD.G0 mR (fun r _ => ZIface.sret (hR r)) d 8 8 0 0 (gz_blks g) _ (fun _ => [])
                    (fun _ _ _ => True)).
          - exact Hswf.
          - exact RUN3.
          - intros x1 kept _. apply GzRunFacts.gz_runL_ret; [lia | lia | exact I].
          - intros x1. apply GzRunFacts.gz_lfr_ret.
          - eapply (GzLiftSeqP.gzl_implM_leaves PS _ (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 mR) d st).
            2: { exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d r3 gh3 Erun3). }
            to_evtP.
            apply (gzfreadU_T5 ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4'' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8
                     s9 s10 s11 t3 t4 t5 t6 F fc m0 _ ltac:(lia) ltac:(rewrite Ha1, Ha2; lia)).
            apply evt_done.
            pose proof (READ p g a0 (Z_to_bv 64 (bv_unsigned a1 * bv_unsigned a2)) b (size * nitems) Ha0
                          ltac:(rewrite unsigned_lit by lia; rewrite Ha1, Ha2; reflexivity) ltac:(lia) f sf Hf Hsf) as RD.
            unfold GzReadPW2.rd_contractBKDB in RD. apply GzReadPW2.rdo_contractBKDB_BKD in RD.
            unfold GzReadPW2.rdo_contractBKD in RD.
            apply (RD d st LB LBL m0 (Z_to_bv 64 (AddrUS.f_gzfread + 216)) (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 a1 s1 a3 a0
                     (Z_to_bv 64 (bv_unsigned a1 * bv_unsigned a2)) a3 a0 a5' a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
                     t6 F fc lo B).
            + split; [exact Ha3| split; reflexivity].
            + apply (@GzDpostSeqP.gz_call_pre_push rc PS SB RHEAP lbl_relS sched_rep sched_fp
                       rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                       GZ_PRELRO_FRAME GZ_TLS_BELOW GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W GZREAD_DEPTH_SU
                       GzReadPW2.GZREAD_TICKS_W m m0 st d LB LBL ra (Z_to_bv 64 (AddrUS.f_gzfread + 216)) sp tp fc
                       (q - 48) lo B Hpre DR0).
              * lia.
              * lia.
              * exact LOq.
              * replace (q - (q - 48)) with 48 by lia. reflexivity.
              * vm_compute. discriminate.
              * rewrite unsigned_lit by lia. reflexivity.
              * exact MU.
              * exact WM.
              * exact MI0.
              * exact ST0.
            + exact Hrep0.
            + exact HIH.
            + destruct Hrdw as (HWB & HWQ & HUI).
              exact (conj HPU (conj Hrh (conj HWQ (conj HUI (conj Hmsg (conj HWB (conj Hcopy (conj Hea
                       (conj Hbnd Hsz0))))))))).
            + exact Hd.
            + destruct Hx as ((((junkb & Hwin) & HBP) & HNL) & HPRW).
              rewrite FLE in Hwin, HBP, HNL, HPRW.
              split; [exact HEA4|].
              split; [split|].
              * exists junkb. apply (DrvAgree.rw_cells_magree PS _ m m0 _ _ MA Hwin). intros a Ha.
                cbn [cells_size csize] in Ha.
                destruct (HW1 a ltac:(unfold GzReadP.in_buf; rewrite FLE; lia)) as [HWa _]. lia.
              * exact HBP.
              * split; [exact HNL| split; [exact Hb | exact HPRW]].
            + intros a Ha. rewrite unsigned_lit by lia.
              destruct (HW1 a ltac:(rewrite FLE; exact Ha)) as [HWa HWb]. split; [lia | exact HWb].
            + intros a Ha. rewrite unsigned_lit by lia.
              apply (GZ_RCLIENT_MONO (LB ++ LBL) (LB ++ LBL) q (q - 48) a); [| lia | tauto].
              apply HW2. rewrite FLE. exact Ha.
          -  
            intros x1 d1 st1 ms1 (HQ1 & HL1). cbn [fst snd] in HL1. destruct HL1 as (Ex1 & _). subst x1.
            cbv beta iota in HQ1.
            destruct HQ1 as (t0a & t1a & t2a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                             & F1 & fc1 & m2 & LBL1 & E1 & CP1 & LK1
                             & (((REP3 & RH3) & WQ3 & UI3 & CPY3) & BB3 & _ & WIN3 & LEN3)).
            subst ms1.
            match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
              replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [lia| reflexivity])
            end.
            assert (FR2 : rw_cells PS m2 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
            { apply (fr_keep_frame LB LBL (Z_to_bv 64 (q - 48)) tp _ lo m0 st1 d1 m2 LBL1 fc1 B (q - 48) _ CP1).
              - rewrite unsigned_lit by lia. reflexivity.
              - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
                + intros [Hxa|Hxa].
                  * destruct Hxa as [Hxa|(bb & k & Hbb & _ & Hk & Hxa)]; [lia|].
                    pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
                    destruct (HIN bb Hbb) as (k' & Hk' & Hin). fold L in Hk. rewrite Hk in Hk'. injection Hk' as <-.
                    pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia.
                  * destruct (HW1 a ltac:(unfold GzReadP.in_buf in *; rewrite FLE; lia)) as [HWa _]. lia.
                + apply (fr_frame_not_xsys48 GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra sp tp fc lo B
                           ltac:(lia) Hpre). lia.
              - exact FR. }
            pose proof CP1 as CP1'. destruct CP1' as ((MI2 & ST2 & _) & _).
            rewrite unsigned_lit in ST2 by lia.
            to_evtP.
            apply (gzfreadU_after_b3 ra s0 s1 s2 s3 (Z_to_bv 64 (AddrUS.f_gzfread + 216)) gp tp t0a t1a t2a a1 s1
                     (GzReadP.wz (Z.of_nat (length (fst r3)))) a1a a2a a3a a4a a5a a6a a7a s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                     t3a t4a t5a t6a F1 fc1 m2 q lo junk _ ltac:(rewrite Ha1; clear - A1R S0; lia) FR2 ST2 LOq SPR).
            intros STq.
            apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (hR r3) d1 st1 _ _)).
            apply evt_done.
            subst QQ. unfold hR. cbv beta iota.
            exists t0a, t1a, t2a, a1a, a2a, a3a, a4a, a5a, a6a, a7a, t3a, t4a, t5a, t6a, F1, fc1, m2, LBL1.
            assert (EA1 : a1 = Z_to_bv 64 size) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
            split.
            { rewrite EA1. unfold GzReadP.wz. rewrite fr_divu_wz by lia. reflexivity. }
            split.
            { apply (@GzDpostSeqP.gz_call_post_seq_w rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                       rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                       GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZFREAD_DEPTH_SU
                       GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 48)) tp fc fc1 lo B
                       m0 m2 m2 (fun a => gzfp L p g a \/ GzReadP.in_buf b (size * nitems) a) _ st1 d1 LBL1).
              - rewrite <- Esp. exact Hpre.
              - rewrite !unsigned_lit by lia. lia.
              - intros x Hx1 _. apply Uq. rewrite !unsigned_lit in Hx1 by lia. lia.
              - exact WM.
              - exact CP1.
              - intros x _ _. reflexivity.
              - apply wmono_refl.
              - exact MI2.
              - rewrite !unsigned_lit by lia. pose proof (Frame.stk_of_rw_cells PS _ _ _ FR2) as SK.
                cbn [cells_size csize Nat.add] in SK. replace (q - 48 + Z.of_nat 48) with q in SK by lia. exact SK.
              - intros a Ha. rewrite FLE. exact Ha. }
            split; [exact LK1|].
            destruct HR3 as (_ & RW3).
            split; [exact REP3|]. split; [exact RH3|]. split; [exact RW3|]. split; [exact CPY3|].
            split; [exact BB3|].
            split; [rewrite FLE; exact WIN3|].
            rewrite FLE. exact LEN3. }
  Qed.

   
  Lemma frU_caseB1 :
    forall p g b size nitems f sf, (GzReadM.GZ_RD_FUEL <= f)%nat -> (GzRdSFuel.GZ_RD_SFUEL g <= sf)%nat ->
      (size * nitems <= GzReadM.GZ_RD_LEN_MAX \/ 2 ^ 64 <= size * nitems) ->
      (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) = false -> gz_again g <> 0 ->
      frU_contract p g b size nitems f sf.
  Proof.
    intros p g b size nitems f sf Hf Hsf Hlen EA AgN.
    unfold frU_contract, GzRdOpsP.rdo_contractKB, GzRdOpsP.rdo_contractBX.
    intros d st LB LBL m ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc lo B Hargs Hpre Hrep HIH Hh Hd Hx HW1 HW2.
    destruct Hh as (HPU & Hrh & Hrdw & Hmsg & Hcopy & Hea & Hsz0 & Hbnd).
    let T := type of Hsz0 in change (fr_keep T) in Hsz0.
    let T := type of Hbnd in change (fr_keep T) in Hbnd.
    let T := type of Hcopy in change (fr_keep T) in Hcopy.
    let T := type of Hea in change (fr_keep T) in Hea.
    let T := type of Hlen in change (fr_keep T) in Hlen.
    destruct Hx as (HEA4 & Hx).
    destruct Hargs as (Ha0 & Ha1 & Ha2 & Ha3 & Hp & Hb).
    pose proof (bv_unsigned_in_range _ a0) as A0R. unfold bv_modulus in A0R. cbn in A0R. rewrite Ha0 in A0R.
    pose proof (bv_unsigned_in_range _ a1) as A1R. unfold bv_modulus in A1R. cbn in A1R. rewrite Ha1 in A1R.
    pose proof (bv_unsigned_in_range _ a2) as A2R. unfold bv_modulus in A2R. cbn in A2R. rewrite Ha2 in A2R.
     
    pose proof Hrh as Hrh0.
    destruct Hrh0 as (Hm & _ & _ & Hh0 & Hnx & _ & _ & _ & Ag01 & _ & _ & _ & _ & _ & Hsz & _).
    pose proof Hrep as Hrep0. unfold GzReadP.rep, gzrep in Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & Hself & Hc & L1 & L2 & L3 & L4 & Hrg & _ & _ & _ & HAP).
    pose proof (GzRdOpsWalkKitP.rdk_ranges_err g Hrg) as Herr.
    pose proof Hself as Hself0.
    pose proof Hpre as Hpre0. destruct Hpre0 as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct DEPTH as (DR0 & DE0 & DR48 & DE48).
    set (L := bmapS (DState.d_blocks d) LBL) in *.
     
    assert (HPB : p + 248 <= ATOP).
    { pose proof HIH as HIH0. destruct HIH0 as (_ & HIN & _).
      destruct (HIN (gz_self g) ltac:(unfold gz_blks; left; reflexivity)) as (k & Hk & Hin).
      destruct Hself as (k' & Hk' & Ha & Hksz). rewrite Hk in Hk'. injection Hk' as <-.
      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia. }
     
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR. cbn in SPR.
    set (q := bv_unsigned sp) in *.
    assert (Esp : sp = Z_to_bv 64 q) by (subst q; symmetry; apply Z_to_bv_bv_unsigned).
    assert (LOq : lo <= q - 48) by lia.
    assert (HAPL : p + 248 <= lo) by (clear - HPB HATOP; lia).
     
    assert (UFPm : forall m0 : mem, (forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m0 x = m x) ->
              forall a, gzfp L p g a -> m0 (wa a) = m (wa a)).
    { intros m0 Uq a Ha. apply Uq. rewrite wa_unsigned.
      + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
        pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
        destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). lia.
      + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [lia|].
        pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
        destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
        pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk). lia. }
      assert (Hhv : 0 <= gz_have g < 2^31).
      { split; [exact Hh0|]. destruct (Z.eq_dec (gz_have g) 0) as [E|E]; [lia|].
        destruct (Hnx ltac:(lia)) as [N0' N1']. lia. }
      assert (Ag1 : gz_again g = 1) by (destruct Ag01 as [E|E]; [contradiction | exact E]).
        to_evtP.
        rewrite Esp.
        apply (gzfreadU_prefix ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                 F fc m q lo p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha3 HPU Hm Herr (or_intror Ag1)
                 Hhv EA Hc L1 L2 L3 L4 HSTK LOq SPR HAPL HMI).
        intros m0 junk a4' a5' MU WM MI0 ST0 FR Hc0.
        assert (Uq : forall x : word, (bv_unsigned x < q - 48 \/ q <= bv_unsigned x) -> m0 x = m x)
          by (intros x Hxx; exact (fr_munch1_word m m0 (q - 48) q x MU Hxx)).
        assert (MA : DrvAgree.magree PS (fun a => a < q - 48 \/ q <= a) m m0)
          by exact (fr_magree_of_munch1 m m0 (q - 48) q MU WM).
        apply (gzfreadU_again1 ra (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4' a5' a6 a7 s2 s3 s4 s5 s6 s7 s8
                 s9 s10 s11 t3 t4 t5 t6 F fc m0 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ Ha3 Hm Ag1
                 Hc0 L1 L2 L3 L4).
        intros a4''.
        apply evt_done.
        assert (UFP : forall a, gzfp L p g a -> m0 (wa a) = m (wa a)).
        { intros a Ha. apply Uq. rewrite wa_unsigned.
          + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [dlia|].
            pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
            destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk). dlia.
          + destruct Ha as [Ha | (bb & k & Hbb & Hbs & Hk & Ha)]; [dlia|].
            pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
            destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
            pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (HA0 & _ & HBk). dlia. }
        assert (Hrep0 : GzReadP.rep PS gz_defrep gz_infrep m0 L p g)
          by exact (gzrep_agree PS gz_defrep gz_infrep m m0 L L p g FDH FIH Hrep WM (fun _ _ => eq_refl) UFP).
        assert (Hpath : GzPathS.gz_path_ok g)
          by (destruct Hrh as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&HP); exact HP).
        pose proof Hd as Hd0. destruct Hd0 as (Hfile & Hswf & Herrno).
        let T := type of Hfile in change (fr_keep T) in Hfile.
        let T := type of Herrno in change (fr_keep T) in Herrno.
        match goal with |- implM _ _ _ ?Q _ => set (QQ := Q) end.
        assert (QB : 0 <= q < 2 ^ 64) by (clear - SPR; dlia).
        assert (QB48 : 0 <= q - 48 < 2 ^ 64) by dlia.
        pose proof Hxpre as Hxpre0.
        destruct Hxpre0 as (HTPR & _ & _ & _ & _ & _ & _ & _ & HAN0 & HANT & _ & HIDS).
        pose proof (GzFreadAuxP.fread_g1_ok g Hm ltac:(dlia) Hrh Hrdw Hcopy Hea) as G1F. cbv zeta in G1F.
        destruct G1F as (Hm1 & Herr1 & Hag1 & Hhv1 & Hfd1 & Hsf1 & Hrh1 & Hrdw1 & Hcopy1 & Hea1).
        let T := type of Hcopy1 in change (fr_keep T) in Hcopy1.
        let T := type of Hea1 in change (fr_keep T) in Hea1.
         
        assert (NM1 : gz_msg (gz_error_m g ZIface.Z_OK None None) = GzNoMsg) by reflexivity.
        assert (SER1 : GzReadM.gz_serious (gz_error_m g ZIface.Z_OK None None) = false)
          by (unfold GzReadM.gz_serious; rewrite Herr1; reflexivity).
        assert (Hpath1 : GzPathS.gz_path_ok (gz_error_m g ZIface.Z_OK None None))
          by (destruct Hrh1 as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&HP); exact HP).
         
        pose (DM := Z.max GZREAD_DEPTH_SU GZERROR_DEPTH_SU).
        assert (DMR : GZREAD_DEPTH_SU <= DM) by (unfold DM; apply Z.le_max_l).
        assert (DME : GZERROR_DEPTH_SU <= DM) by (unfold DM; apply Z.le_max_r).
        assert (DM48 : 48 + DM <= GZFREAD_DEPTH_SU)
          by (unfold DM; destruct (Z.max_spec GZREAD_DEPTH_SU GZERROR_DEPTH_SU) as [[_ E]|[_ E]]; rewrite E;
              clear - DR48 DE48; dlia).
        clearbody DM.
        assert (PREM : @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S DM 0
                         m0 st d LB LBL (Z_to_bv 64 (AddrUS.f_gzfread + 124)) (Z_to_bv 64 (q - 48)) tp fc lo B).
        { apply (@GzDpostSeqP.gz_call_pre_push rc PS SB RHEAP lbl_relS sched_rep sched_fp
                   rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                   GZ_PRELRO_FRAME GZ_TLS_BELOW GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W DM 0
                   m m0 st d LB LBL ra (Z_to_bv 64 (AddrUS.f_gzfread + 124)) sp tp fc (q - 48) lo B Hpre
                   ltac:(clear - DMR DR0; dlia)).
          + clear - DM48; dlia.
          + clear - LOq; dlia.
          + exact LOq.
          + replace (q - (q - 48)) with 48 by ring. reflexivity.
          + vm_compute. discriminate.
          + rewrite unsigned_lit by (clear - LOq; dlia). reflexivity.
          + exact MU.
          + exact WM.
          + exact MI0.
          + exact ST0. }
        assert (XB1 : forall a, GzOpenS.gz_error_x L p g a -> GzCallP.gz_in_blks (LB ++ LBL) a)
          by (intros a Ha; exact (fr_fp_in_blks _ LB LBL p g a Hself0 (fr_err_x_fp L p g a HAP Hself0 Ha))).
        assert (TLS1 : forall i, 0 <= i < 8 -> ~ GzOpenS.gz_error_x L p g (bv_unsigned tp - 48 + i)).
        { intros i Hi. rewrite HTPR.
          eapply GzDpostSeqP.gz_tls_off_X; [exact GZ_RHEAP_TLS | exact HR | exact XB1 | exact Hi]. }
         
        pose proof (GzErrorRun.gz_error_none_runL ZHooksD.G0 g ZIface.Z_OK (gz_blks g) Hmsg
                      (Permutation.Permutation_refl _)) as RUN1.
        destruct (RUN1 (ZHooksS.gs0 d) Hswf)
          as (a1r & gh1 & es1 & Erun1 & Lg1 & _ & _ & EV1r & T1r & N1r & _ & _ & SW1r & (_ & Ea1r)).
        eassert (CALL1 : implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                           (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) d) st ?[Q1] _).
        { eapply (GzLiftSeqP.gzl_implM_leaves PS _
                    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None))
                    d st).
          2: { apply (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 _ d a1r gh1 (gz_blks g) Erun1).
               - rewrite Lg1. cbn [ZHooksS.gs0 ZHooksS.gs_log]. rewrite app_nil_r, rev_involutive. exact EV1r.
               - exact HAN0.
               - rewrite Lg1. cbn [ZHooksS.gs0 ZHooksS.gs_log]. rewrite app_nil_r, rev_involutive.
                 unfold GzRdOpsP.GZFREAD_TICKS_W in HANT. dlia.
               - exact HND. }
          eapply (GzLiftSeqP.gzl_implM_leaves PS _
                    (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None))
                    d st).
          2: { exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d a1r gh1 Erun1). }
          apply (ERR (Z_to_bv 64 (AddrUS.f_gzfread + 124)) (Z_to_bv 64 (q - 48)) gp tp t0 t1 t2 a0 a1 a3
                   (Z_to_bv 64 0) (Z_to_bv 64 0) a3 a4'' a5' a6 a7 a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                   F fc m0 st d LB LBL p g ZIface.Z_OK None lo B).
          - exact Ha3.
          - exact HPU.
          - vm_compute. reflexivity.
          - unfold gz_s32, ZIface.Z_OK. dlia.
          - rewrite unsigned_lit by dlia. reflexivity.
          - exact Hpath.
          - exact Hrep0.
          - exact (fr_in_heap_lbl _ LB LBL g HIH).
          - apply (@GzDpostSeqP.gz_call_pre_push rc PS SB RHEAP lbl_relS sched_rep sched_fp
                     rauxv_okS RATPS prelro0S GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW
                     GZ_PRELRO_FRAME GZ_TLS_BELOW GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W GZERROR_DEPTH_SU
                     GzOpenS.GZERROR_TICKS m m0 st d LB LBL ra (Z_to_bv 64 (AddrUS.f_gzfread + 124)) sp tp fc
                     (q - 48) lo B Hpre DE0).
            + dlia.
            + dlia.
            + exact LOq.
            + replace (q - (q - 48)) with 48 by dlia. reflexivity.
            + vm_compute. discriminate.
            + rewrite unsigned_lit by dlia. reflexivity.
            + exact MU.
            + exact WM.
            + exact MI0.
            + exact ST0. }
        assert (PATH : (size = 0 \/ (size <> 0 /\ size * nitems < 2^64 /\ size * nitems = 0))
                       \/ (size <> 0 /\ 2^64 <= size * nitems)
                       \/ (size <> 0 /\ size * nitems < 2^64 /\ size * nitems <> 0)).
        { destruct (Z.eq_dec size 0) as [S0|S0]; [left; left; exact S0|].
          destruct (Z_le_gt_dec (2^64) (size * nitems)) as [Ov|Nov]; [right; left; split; [exact S0| exact Ov]|].
          destruct (Z.eq_dec (size * nitems) 0) as [P0|P0]; [left; right; split; [exact S0| split; [dlia| exact P0]]|].
          right; right. split; [exact S0| split; [dlia| exact P0]]. }
        destruct PATH as [R0|[OV|RDP]].
        {  
          apply (fr_zliftS_run_eq _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None)
                                                  (fun g1 => ZIface.sret (0, @nil Z, g1)))).
          { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, EA, Ag1.
            destruct R0 as [S0|(S0 & Nov & P0)].
            - rewrite S0. reflexivity.
            - rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.leb_gt (2 ^ 64) (size * nitems)) ltac:(dlia)), P0.
              reflexivity. }
          eapply (@GzLiftSeqP.gzl_seq PState bptr raw_malloc raw_free PS gzst (Z * list Z * gzst) ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None) (fun g1 _ => ZIface.sret (0, @nil Z, g1)) d
                    0 0 0 0 (gz_blks g) _ (fun _ => []) (fun _ _ _ => True)).
          - exact Hswf.
          - exact RUN1.
          - intros x1 kept _. apply GzRunFacts.gz_runL_ret; [dlia | dlia | exact I].
          - intros x1. apply GzRunFacts.gz_lfr_ret.
          - exact CALL1.
          - intros x1 d1 st1 ms1 ((HQ1 & HL1) & _). clear CALL1 RUN1.
            cbn [fst snd] in HL1. destruct HL1 as (Ex1 & _). subst x1.
            destruct HQ1 as (F1 & fc1 & _ & HQ1' & _). cbv beta iota in HQ1'.
            destruct HQ1' as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                              & m2 & LBL1 & E1 & CP1 & _ & LK1 & REP1 & _).
            subst ms1. rewrite Ea1r in REP1 |- *.
            match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
              replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [dlia| reflexivity])
            end.
            assert (FR2 : rw_cells PS m2 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
            { apply (fr_keep_frame LB LBL (Z_to_bv 64 (q - 48)) tp _ lo m0 st1 d1 m2 LBL1 fc1 B (q - 48) _ CP1).
              - rewrite unsigned_lit by dlia. reflexivity.
              - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
                + intros Hxa. apply (fr_err_x_fp L p g a HAP Hself0) in Hxa.
                  destruct Hxa as [Hxa|(bb & k & Hbb & _ & Hk & Hxa)]; [clear - Hxa Ha HPB HATOP LOq; lia|].
                  pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
                  destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
                  pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk).
                  clear - Hxa Ha HBk HATOP LOq; lia.
                + apply (fr_frame_not_xsys48 GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra sp tp fc lo B
                           ltac:(clear - DR48 DR0; lia) Hpre). fold q. clear - Ha; lia.
              - exact FR. }
            pose proof CP1 as CP1'. destruct CP1' as ((MI2 & ST2 & _) & _).
            rewrite unsigned_lit in ST2 by dlia.
             
            assert (WIN2 : exists junkb, rw_cells PS m2 b
                             [CB (Z.to_nat (GzRdOpsP.fread_len size nitems)) junkb]).
            { destruct Hx as ((((junkb & Hwin) & HBP) & _) & _). exists junkb.
              apply (fr_keep_client LB LBL (Z_to_bv 64 (q - 48)) tp _ lo m0 st1 d1 m2 LBL1 fc1 B b _ CP1).
              - intros a Ha. cbn [cells_size csize] in Ha.
                assert (FL0 : 0 <= GzRdOpsP.fread_len size nitems) by (apply fread_len_nonneg; dlia).
                assert (Wa : GzReadP.in_buf b (GzRdOpsP.fread_len size nitems) a)
                  by (unfold GzReadP.in_buf; clear - Ha FL0; lia).
                destruct (HBP a Wa) as (NFP & NXS). rewrite unsigned_lit by dlia.
                split; [apply (GZ_RCLIENT_MONO (LB ++ LBL) (LB ++ LBL) q (q - 48) a); [exact (HW2 a Wa) | clear - QB; lia | exact (fun H => H)]|].
                split; [intros Hxa; exact (NFP (fr_err_x_fp L p g a HAP Hself0 Hxa))| exact NXS].
              - apply (DrvAgree.rw_cells_magree PS _ m m0 _ _ MA Hwin). intros a Ha.
                cbn [cells_size csize] in Ha.
                assert (FL0 : 0 <= GzRdOpsP.fread_len size nitems) by (apply fread_len_nonneg; dlia).
                destruct (HW1 a ltac:(unfold GzReadP.in_buf; clear - Ha FL0; lia)) as [HWa _]. clear - HWa DR48 DR0; lia. }
            to_evtP.
            apply (gzfreadU_after_b1(Z_to_bv 64 (AddrUS.f_gzfread + 124)) (Z_to_bv 64 (q - 48)) gp tp t0a t1a t2a a0 a1
                     a0a a1a a2a a3a a4a a5a a6a a7a a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 _).
            apply evt_done.
            apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0
                            (0, @nil Z, gz_error_m g ZIface.Z_OK None None) d1 st1 _ _)).
             
            assert (KR1 : forall a0' a1' a2' a4x, a0' = Z_to_bv 64 0 -> stk PS m2 lo q ->
                      QQ ((0, [], gz_error_m g ZIface.Z_OK None None), d1) st1
                        (MS (mkR ra (Z_to_bv 64 q) gp tp t0a t1a t2a s0 s1 a0' a1' a2' a3 a4x a5a a6a a7a s2 s3 s4 s5 s6 s7
                                 s8 s9 s10 s11 t3a t4a t5a t6a) F1 (ret_pc ra) fc1 None m2 (seg_rom PS))).
            { intros a0' a1' a2' a4x E0 STq. subst QQ. cbv beta iota.
              exists t0a, t1a, t2a, a1', a2', a3, a4x, a5a, a6a, a7a, t3a, t4a, t5a, t6a, F1, fc1, m2, LBL1.
              split; [subst a0'; reflexivity|].
              split.
              { apply (@GzDpostSeqP.gz_call_post_seq_w rc PS SB RHEAP rpresS lbl_relS sched_rep
                         sched_fp rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE
                         GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZFREAD_DEPTH_SU
                         GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 48)) tp fc fc1 lo B
                         m0 m2 m2 (GzOpenS.gz_error_x L p g) _ st1 d1 LBL1).
                - rewrite <- Esp. exact Hpre.
                - rewrite !unsigned_lit by dlia. clear - DR48 DR0; lia.
                - intros x Hx1 _. apply Uq. rewrite !unsigned_lit in Hx1 by dlia. dlia.
                - exact WM.
                - exact CP1.
                - intros x _ _. reflexivity.
                - apply wmono_refl.
                - exact MI2.
                - rewrite !unsigned_lit by dlia. pose proof (Frame.stk_of_rw_cells PS _ _ _ FR2) as SK.
                  cbn [cells_size csize Nat.add] in SK. replace (q - 48 + Z.of_nat 48) with q in SK by dlia. exact SK.
                - intros a Ha. left. exact (fr_err_x_fp L p g a HAP Hself0 Ha). }
              split; [exact LK1|].
              split; [exact REP1|]. split; [exact Hrh1|]. split; [exact Hrdw1|]. split; [exact Hcopy1|].
              split; [unfold GzReadP.buf_bytes; cbn [length map]; apply fr_CB0; dlia|].
              split; [exact WIN2|].
              cbn [length Z.of_nat]. apply fread_len_nonneg; dlia. }
            destruct R0 as [S0|(S0 & Nov & P0)].
            + apply (gzfreadU_T1 ra s0 s1 s2 s3 (Z_to_bv 64 (AddrUS.f_gzfread + 124)) gp tp t0a t1a t2a a0 a1 a0 a1 a2 a3
                       a4a a5a a6a a7a a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 q lo junk _
                       ltac:(rewrite Ha1; exact S0) FR2 ST2 LOq SPR).
              intros a0' a1' a2' a4x E0 STq. exact (KR1 a0' a1' a2' a4x E0 STq).
            + apply (gzfreadU_T4 ra s0 s1 s2 s3 (Z_to_bv 64 (AddrUS.f_gzfread + 124)) gp tp t0a t1a t2a a0 a1 a0 a1 a2 a3
                       a4a a5a a6a a7a a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 q lo junk _
                       ltac:(dlia) ltac:(rewrite Ha1, Ha2; exact P0) FR2 ST2 LOq SPR).
              intros a0' a1' a2' a4x E0 STq. exact (KR1 a0' a1' a2' a4x E0 STq). }
        {  
          destruct OV as (S0 & Ov).
          assert (REQ1 : forall s, Some GzRdOpsM.msg_fread_ovf = Some s -> forall b0,
                           ZLiftFacts.req_okT (ZHooksD.ZA b0 (gz_msg_size (gz_error_m g ZIface.Z_OK None None) s))).
          { intros s Hs b0. injection Hs as <-. apply GzCompRunPf.msg_req_ok; [exact Hpath1 | cbn; dlia]. }
          apply (fr_zliftS_run_eq _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None)
                   (fun g1 => if GzReadM.gz_serious g1 then ZIface.sret (0, @nil Z, g1)
                              else ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_STREAM_ERROR
                                                   (Some GzRdOpsM.msg_fread_ovf))
                                     (fun g2 => ZIface.sret (0, @nil Z, g2))))).
          { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, EA, Ag1.
            rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.leb_le _ _) Ov). reflexivity. }
          eapply (@GzLiftSeqP.gzl_seq PState bptr raw_malloc raw_free PS gzst (Z * list Z * gzst) ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None)
                    (fun g1 hk => if GzReadM.gz_serious g1 then ZIface.sret (0, @nil Z, g1)
                                  else ZIface.sbind (GzErrorS.gz_error_h hk g1 ZIface.Z_STREAM_ERROR
                                                       (Some GzRdOpsM.msg_fread_ovf))
                                         (fun g2 => ZIface.sret (0, @nil Z, g2)))
                    d 0 0 (1 + 0) (1 + 0) (gz_blks g) _ (fun g1 => gz_blks g1) (fun _ _ _ => True)).
          - exact Hswf.
          - exact RUN1.
          - intros x1 kept (_ & Ex1). subst x1. cbv beta. rewrite SER1.
            apply (GzRunFacts.gz_runL_bind 1 1 0 0 ZHooksD.G0
                     (fun hk => GzErrorS.gz_error_h hk (gz_error_m g ZIface.Z_OK None None) ZIface.Z_STREAM_ERROR
                                  (Some GzRdOpsM.msg_fread_ovf))
                     (fun g2 _ => ZIface.sret (0, @nil Z, g2)) _ (fun _ _ => True)); [dlia | |].
            + eapply (GzRunFacts.gz_runL_weaken 1 1 1 1); [dlia | dlia | intros a k _; exact I|].
              exact (GzErrorRun.gz_error_runL ZHooksD.G0 _ ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf) _
                       (fun _ => NM1) (Permutation.Permutation_refl _) REQ1).
            + intros x2 kept' _. apply GzRunFacts.gz_runL_ret; [dlia | dlia | exact I].
          - intros x1. cbv beta. destruct (GzReadM.gz_serious x1); [apply GzRunFacts.gz_lfr_ret|].
            apply (GzRunFacts.gz_lfr_bind ZHooksD.G0
                     (fun hk => GzErrorS.gz_error_h hk x1 ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf))
                     (fun g2 _ => ZIface.sret (0, @nil Z, g2))).
            + apply GzWriteRunPf.lfr_error_h.
            + intros x2. apply GzRunFacts.gz_lfr_ret.
          - exact CALL1.
          - intros x1 d1 st1 ms1 ((HQ1 & HL1) & _). clear CALL1 RUN1. cbn [fst snd] in HL1.
            destruct HL1 as (Ex1 & HS1 & HC1 & HA1 & HY1 & _). subst x1.
            destruct HQ1 as (F1 & fc1 & _ & HQ1' & _). cbv beta iota in HQ1'.
            destruct HQ1' as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                              & m2 & LBL1 & E1 & CP1 & _ & LK1 & REP1 & IH1).
            subst ms1. rewrite Ea1r in REP1, IH1 |- *.
            match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
              replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [dlia| reflexivity])
            end.
            apply (fr_zliftS_run_eq _ (fun hk => ZIface.sbind
                     (GzErrorS.gz_error_h hk (gz_error_m g ZIface.Z_OK None None) ZIface.Z_STREAM_ERROR
                        (Some GzRdOpsM.msg_fread_ovf))
                     (fun g2 => ZIface.sret (0, @nil Z, g2)))).
            { cbv beta. rewrite SER1. reflexivity. }
            assert (FR2 : rw_cells PS m2 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
            { apply (fr_keep_frame LB LBL (Z_to_bv 64 (q - 48)) tp _ lo m0 st1 d1 m2 LBL1 fc1 B (q - 48) _ CP1).
              - rewrite unsigned_lit by dlia. reflexivity.
              - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
                + intros Hxa. apply (fr_err_x_fp L p g a HAP Hself0) in Hxa.
                  destruct Hxa as [Hxa|(bb & k & Hbb & _ & Hk & Hxa)]; [clear - Hxa Ha HPB HATOP LOq; lia|].
                  pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
                  destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
                  pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk).
                  clear - Hxa Ha HBk HATOP LOq; lia.
                + apply (fr_frame_not_xsys48 GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra sp tp fc lo B
                           ltac:(clear - DR48 DR0; lia) Hpre). fold q. clear - Ha; lia.
              - exact FR. }
            pose proof CP1 as CP1'.
            destruct CP1' as ((MI2 & ST2 & _ & RH2 & RL1 & _ & _ & _ & _ & DROP1) & _ & ND1 & _).
            rewrite unsigned_lit in ST2 by dlia.
            assert (DA1 : DState.d_alloc_n d1 = DState.d_alloc_n d).
            { rewrite HA1, T1r. unfold GzRunFacts.gz_tick_end. replace (GzRunS.gz_ntick es1) with 0%nat by dlia.
              reflexivity. }
            assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite HY1; exact SW1r).
            assert (HNOTRO1 : forall bb k x, bmapS (DState.d_blocks d1) LBL1 bb = Some k ->
                                blk_addr k <= x < blk_addr k + blk_size k ->
                                Mem.ro_addr PS (Z_to_bv 64 x) = false).
            { intros bb k x Hk Hxk. apply (GZ_RHEAP_NOTRO st1 (LB ++ LBL1) m2 k x RH2); [|exact Hxk].
              apply in_or_app. right. exact (BMAPIN _ _ _ _ Hk). }
             
            assert (PRE2 : @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                             GZERROR_DEPTH_SU GzOpenS.GZERROR_TICKS m2 st1 d1 LB LBL1
                             (Z_to_bv 64 (AddrUS.f_gzfread + 184)) (Z_to_bv 64 (q - 48)) tp fc1 lo B).
            { eapply GzDpostSeqP.gz_call_pre_next;
                [exact GZ_PRELRO_RPRES | exact GZ_RPRES_CLIENT | exact GZ_TLS_CLIENT | exact PREM | exact CP1
                | exact XB1 | exact TLS1 | exact DME | | exact HS1 | exact HC1 | |].
              - rewrite unsigned_lit by dlia. reflexivity.
              - rewrite DA1. dlia.
              - rewrite DA1.
                assert (TK : GzOpenS.GZERROR_TICKS <= GzRdOpsP.GZFREAD_TICKS_W) by (vm_compute; discriminate).
                clear - HANT TK; lia. }
            pose proof REP1 as REP1'. unfold gzrep in REP1'.
            destruct REP1' as (pa1 & ma1 & ia1 & oa1 & nx1 & st01 & jk1 & hw1 & ef1 & rs1 & fn1 & ni1 & no1 & ao1 & pd11
                               & pd21 & zr11 & zr21 & _ & Hc1 & L11 & L21 & L31 & L41 & _).
            to_evtP.
            apply (gzfreadU_after_b1(Z_to_bv 64 (AddrUS.f_gzfread + 124)) (Z_to_bv 64 (q - 48)) gp tp t0a t1a t2a a0 a1
                     a0a a1a a2a a3a a4a a5a a6a a7a a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 _).
            apply evt_done.
             
            pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 (gz_error_m g ZIface.Z_OK None None) ZIface.Z_STREAM_ERROR
                          (Some GzRdOpsM.msg_fread_ovf) (gz_blks (gz_error_m g ZIface.Z_OK None None)) (fun _ => NM1)
                          (Permutation.Permutation_refl _) REQ1) as RUN2.
            destruct (RUN2 (ZHooksS.gs0 d1) SWd1)
              as (a2r & gh2 & es2 & Erun2 & Lg2 & _ & _ & EV2 & _ & N2 & _ & _ & _ & (_ & alloc2 & Ea2)).
            eapply (@GzLiftSeqP.gzl_seq PState bptr raw_malloc raw_free PS gzst (Z * list Z * gzst)
                      ZHooksD.G0
                      (fun hk => GzErrorS.gz_error_h hk (gz_error_m g ZIface.Z_OK None None) ZIface.Z_STREAM_ERROR
                                   (Some GzRdOpsM.msg_fread_ovf))
                      (fun g2 _ => ZIface.sret (0, @nil Z, g2)) d1 1 1 0 0 (gz_blks (gz_error_m g ZIface.Z_OK None None))
                      _ (fun _ => []) (fun _ _ _ => True)).
            + exact SWd1.
            + exact RUN2.
            + intros x2 kept _. apply GzRunFacts.gz_runL_ret; [dlia | dlia | exact I].
            + intros x2. apply GzRunFacts.gz_lfr_ret.
            + eapply (GzLiftSeqP.gzl_implM_leaves PS _
                        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                           (fun hk => GzErrorS.gz_error_h hk (gz_error_m g ZIface.Z_OK None None) ZIface.Z_STREAM_ERROR
                                        (Some GzRdOpsM.msg_fread_ovf))) d1 st1).
              2: { apply (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 _ d1 a2r gh2
                            (gz_blks (gz_error_m g ZIface.Z_OK None None)) Erun2).
                   - rewrite Lg2. cbn [ZHooksS.gs0 ZHooksS.gs_log]. rewrite app_nil_r, rev_involutive. exact EV2.
                   - rewrite DA1. exact HAN0.
                   - rewrite Lg2. cbn [ZHooksS.gs0 ZHooksS.gs_log]. rewrite app_nil_r, rev_involutive, DA1.
                     unfold GzRdOpsP.GZFREAD_TICKS_W in HANT. dlia.
                   - exact ND1. }
              eapply (GzLiftSeqP.gzl_implM_leaves PS _
                        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                           (fun hk => GzErrorS.gz_error_h hk (gz_error_m g ZIface.Z_OK None None) ZIface.Z_STREAM_ERROR
                                        (Some GzRdOpsM.msg_fread_ovf))) d1 st1).
              2: { exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d1 a2r gh2 Erun2). }
              to_evtP.
              apply (gzfreadU_T3(Z_to_bv 64 (AddrUS.f_gzfread + 124)) (Z_to_bv 64 (q - 48)) gp tp t0a t1a t2a a0 a1 a0 a1
                       a2 a3 a4a a5a a6a a7a a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 p _ pa1 ma1 ia1
                       oa1 nx1 st01 jk1 hw1 ef1 rs1 fn1 ni1 no1 ao1 pd11 pd21 zr11 zr21 _ Ha3 Hc1 L11 L21 L31 L41
                       (or_introl Herr1) ltac:(dlia) ltac:(rewrite Ha1, Ha2; exact Ov)).
              intros a4x. apply evt_done.
              apply (ERR (Z_to_bv 64 (AddrUS.f_gzfread + 184)) (Z_to_bv 64 (q - 48)) gp tp t0a t1a t2a a0 a1 a3
                       (Z_to_bv 64 (-2)) (Z_to_bv 64 AddrUS.a_gzfread_1) a3 a4x a5a a6a a7a a2 a3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 st1 d1 LB LBL1 p (gz_error_m g ZIface.Z_OK None None)
                       ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf) lo B).
              * exact Ha3.
              * exact HPU.
              * vm_compute. reflexivity.
              * unfold gz_s32, ZIface.Z_STREAM_ERROR. dlia.
              * rewrite unsigned_lit by lia.
                destruct (frU_fread_lit m2 MI2) as (slk & A0 & AE & BY & BR & LEN & RO & SL & SLB).
                eapply GzMsgRoKitP.gz_msg_some_ok;
                  [exact A0 | exact AE | exact BY | exact BR | exact LEN | exact RO | exact SL | exact SLB
                  | exact STR_FREAD |].
                intros x Hxa.
                eapply GzMsgRoKitP.gz_error_x_not_ro;
                  [exact GZ_RHEAP_NOTRO | exact MI2 | exact REP1 | exact IH1 | exact RH2 | exact Hxa].
              * exact Hpath1.
              * exact REP1.
              * exact IH1.
              * exact PRE2.
            +  
              intros x2 d2 st2 ms2 ((HQ2 & HL2) & HFR2). clear RUN2. cbn [fst snd] in HL2, HFR2.
              destruct HL2 as (Ex2 & _). subst x2.
              destruct HQ2 as (F2 & fc2 & _ & HQ2' & _). cbv beta iota in HQ2'.
              destruct HQ2' as (t0b & t1b & t2b & a0b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                                & m3 & LBL2 & E2 & CP2 & _ & LK2 & REP2 & _).
              subst ms2.
              match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
                replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [dlia| reflexivity])
              end.
              assert (FR3 : rw_cells PS m3 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
              { apply (fr_keep_frame LB LBL1 (Z_to_bv 64 (q - 48)) tp _ lo m2 st2 d2 m3 LBL2 fc2 B (q - 48) _ CP2).
                - rewrite unsigned_lit by dlia. reflexivity.
                - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
                  + intros Hxa. apply (fr_err_x_nomsg _ p _ a NM1) in Hxa. dlia.
                  + apply (fr_frame_not_xsys48 GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra sp tp fc lo B
                             ltac:(clear - DR48 DR0; lia) Hpre). fold q. clear - Ha; lia.
                - exact FR2. }
              pose proof CP2 as CP2'. destruct CP2' as ((MI3 & ST3 & _) & _).
              rewrite unsigned_lit in ST3 by dlia.
              to_evtP.
              apply (gzfreadU_after_b2 ra s0 s1 s2 s3 (Z_to_bv 64 (AddrUS.f_gzfread + 184)) gp tp t0b t1b t2b a0 a1 a0b
                       a1b a2b a3b a4b a5b a6b a7b a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3b t4b t5b t6b F2 fc2 m3 q lo junk _
                       FR3 ST3 LOq SPR).
              intros a0' E0 STq.
              apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (0, @nil Z, a2r) d2 st2
                              _ _)).
              apply evt_done.
              subst QQ. cbv beta iota.
              exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, F2, fc2, m3, LBL2.
              split; [subst a0'; reflexivity|].
              split.
              { apply (@GzDpostSeqP.gz_call_post_seq_w rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                         GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZFREAD_DEPTH_SU
                         GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 48)) tp fc fc2 lo B
                         m0 m3 m3 (fun a => GzOpenS.gz_error_x L p g a
                                            \/ GzOpenS.gz_error_x (bmapS (DState.d_blocks d1) LBL1) p
                                                 (gz_error_m g ZIface.Z_OK None None) a) _ st2 d2 LBL2).
                - rewrite <- Esp. exact Hpre.
                - rewrite !unsigned_lit by dlia. clear - DR48 DR0; lia.
                - intros x Hx1 _. apply Uq. rewrite !unsigned_lit in Hx1 by dlia. dlia.
                - exact WM.
                - split; [|exact (proj2 CP2)].
                  eapply GzDpostSeqP.gz_dpost_trans;
                    [exact GZ_RPRES_TRANS | exact GZ_RPRES_WEAKEN | exact GZ_RPRES_LIST | exact (proj1 CP1)
                    | exact (proj1 CP2) | exact DROP1].
                - intros x _ _. reflexivity.
                - apply wmono_refl.
                - exact MI3.
                - rewrite !unsigned_lit by dlia. pose proof (Frame.stk_of_rw_cells PS _ _ _ FR3) as SK.
                  cbn [cells_size csize Nat.add] in SK. replace (q - 48 + Z.of_nat 48) with q in SK by dlia. exact SK.
                - intros a [Ha|Ha]; left; [exact (fr_err_x_fp L p g a HAP Hself0 Ha)|].
                  left. exact (fr_err_x_nomsg _ p _ a NM1 Ha). }
              split.
              { apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS GZ_BMAP_KEEP GZ_RHEAP_NODUP d d1 d2 LB LBL LBL1
                         LBL2 st1 m2 HL RL1 RH2 LK1 LK2).
                intros x e Ex0 Ex3. destruct (HFR2 x e Ex3) as [E1x|Hge]; [exact E1x|]. exfalso.
                pose proof (GzLiftSeqP.gzl_lookup_in x _ e Ex0) as Hin.
                destruct HIDS as (HFa & _). rewrite Forall_forall in HFa. pose proof (HFa _ Hin) as Hlt.
                cbn [fst] in Hlt. clear - Hge Hlt DA1; lia. }
              rewrite Ea2 in REP2 |- *.
              destruct (GzFreadAuxP.fread_err_ok _ ZIface.Z_STREAM_ERROR (Some GzRdOpsM.msg_fread_ovf) alloc2 Hrh1 Hrdw1
                          Hcopy1 ltac:(cbn; auto 10)) as (RH3 & RW3 & CPY3).
              assert (FL0 : GzRdOpsP.fread_len size nitems = 0).
              { unfold GzRdOpsP.fread_len. rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.ltb_ge _ _) Ov). reflexivity. }
              split; [exact REP2|]. split; [exact RH3|]. split; [exact RW3|]. split; [exact CPY3|].
              split; [unfold GzReadP.buf_bytes; cbn [length map]; apply fr_CB0; dlia|].
              split; [rewrite FL0; exists []; apply fr_CB0; dlia|].
              rewrite FL0. cbn [length Z.of_nat]. dlia. }
        {  
          destruct RDP as (S0 & Nov & P0).
          assert (Hn : 0 < size * nitems < 2^64) by (clear - A1R A2R Nov P0; nia).
          assert (HLM : size * nitems <= GzReadM.GZ_RD_LEN_MAX) by (destruct Hlen; dlia).
          assert (FLE : GzRdOpsP.fread_len size nitems = size * nitems).
          { unfold GzRdOpsP.fread_len. rewrite (proj2 (Z.ltb_lt _ _) (proj2 Hn)), orb_true_r. reflexivity. }
          set (hR := fun r : list Z * gzst => (Z.of_nat (length (fst r)) / size, fst r, snd r)).
          set (mR1 := fun (g1 : gzst) (hk : ZHooksS.gzhooks ZHooksS.zgS) =>
                        GzReadM.gz_read_m StrError.strerror_m (@GzErrorS.gz_error_h)
                          (@GzReadFuel.rd_look StrError.strerror_m) (@GzReadFuel.rd_decomp StrError.strerror_m f)
                          hk f sf f (size * nitems) g1).
          apply (fr_zliftS_run_eq _ (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g ZIface.Z_OK None)
                   (fun g1 => ZIface.sbind (mR1 g1 hk) (fun r => ZIface.sret (hR r))))).
          { unfold GzRdOpsM.gzfread_m, GzRdOpsM.gz_again_clear. rewrite Hm, Z.eqb_refl, EA, Ag1.
            rewrite (proj2 (Z.eqb_neq _ _) S0), (proj2 (Z.leb_gt (2 ^ 64) (size * nitems)) ltac:(dlia)),
              (proj2 (Z.eqb_neq _ _) P0).
            reflexivity. }
          eapply (@GzLiftSeqP.gzl_seq PState bptr raw_malloc raw_free PS gzst (Z * list Z * gzst) ZHooksD.G0
                    (fun hk => GzErrorS.gz_error_h hk g ZIface.Z_OK None)
                    (fun g1 hk => ZIface.sbind (mR1 g1 hk) (fun r => ZIface.sret (hR r)))
                    d 0 0 (8 + 0) (8 + 0) (gz_blks g) _ (fun g1 => gz_blks g1) (fun _ _ _ => True)).
          - exact Hswf.
          - exact RUN1.
          - intros x1 kept (_ & Ex1). subst x1. cbv beta.
            apply (GzRunFacts.gz_runL_bind 8 8 0 0 ZHooksD.G0 (mR1 (gz_error_m g ZIface.Z_OK None None))
                     (fun r _ => ZIface.sret (hR r)) _ (fun _ _ => True)); [dlia | |].
            + eapply (GzRunFacts.gz_runL_weaken 8 8 8 8); [dlia | dlia | intros a k _; exact I|].
              exact (RUNW2 _ f sf (size * nitems) ltac:(dlia) (conj Hrh1 (fun _ => NM1)) Hrdw1).
            + intros r kept' _. apply GzRunFacts.gz_runL_ret; [dlia | dlia | exact I].
          - intros x1. apply (GzRunFacts.gz_lfr_bind ZHooksD.G0 (mR1 x1) (fun r _ => ZIface.sret (hR r))).
            + apply GzReadLfrS.gz_read_m_lfr_rd.
            + intros r. apply GzRunFacts.gz_lfr_ret.
          - exact CALL1.
          - intros x1 d1 st1 ms1 ((HQ1 & HL1) & HF1). clear CALL1 RUN1. cbn [fst snd] in HL1, HF1.
            destruct HL1 as (Ex1 & HS1 & HC1 & HA1 & HY1 & HE1). subst x1.
            destruct HQ1 as (F1 & fc1 & _ & HQ1' & _). cbv beta iota in HQ1'.
            destruct HQ1' as (t0a & t1a & t2a & a0a & a1a & a2a & a3a & a4a & a5a & a6a & a7a & t3a & t4a & t5a & t6a
                              & m2 & LBL1 & E1 & CP1 & _ & LK1 & REP1 & IH1).
            subst ms1. rewrite Ea1r in REP1, IH1 |- *.
            match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
              replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [dlia| reflexivity])
            end.
            apply (fr_zliftS_run_eq _ (fun hk => ZIface.sbind (mR1 (gz_error_m g ZIface.Z_OK None None) hk)
                                                   (fun r => ZIface.sret (hR r)))).
            { reflexivity. }
            assert (FR2 : rw_cells PS m2 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
            { apply (fr_keep_frame LB LBL (Z_to_bv 64 (q - 48)) tp _ lo m0 st1 d1 m2 LBL1 fc1 B (q - 48) _ CP1).
              - rewrite unsigned_lit by dlia. reflexivity.
              - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
                + intros Hxa. apply (fr_err_x_fp L p g a HAP Hself0) in Hxa.
                  destruct Hxa as [Hxa|(bb & k & Hbb & _ & Hk & Hxa)]; [clear - Hxa Ha HPB HATOP LOq; lia|].
                  pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
                  destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
                  pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk).
                  clear - Hxa Ha HBk HATOP LOq; lia.
                + apply (fr_frame_not_xsys48 GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra sp tp fc lo B
                           ltac:(clear - DR48 DR0; lia) Hpre). fold q. clear - Ha; lia.
              - exact FR. }
            pose proof CP1 as CP1'.
            destruct CP1' as ((MI2 & ST2 & _ & RH2 & RL1 & _ & _ & _ & _ & DROP1) & _ & ND1 & _).
            rewrite unsigned_lit in ST2 by dlia.
            assert (DA1 : DState.d_alloc_n d1 = DState.d_alloc_n d).
            { rewrite HA1, T1r. unfold GzRunFacts.gz_tick_end. replace (GzRunS.gz_ntick es1) with 0%nat by dlia.
              reflexivity. }
            assert (SWd1 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d1))) by (rewrite HY1; exact SW1r).
            assert (F2d1 : GzReadPW2.rd_f2s (gz_error_m g ZIface.Z_OK None None) d1).
            { destruct (fr_err_none_sys _ _ _ _ _ Erun1) as (ESY & EER).
              split; [|split; [exact SWd1|]].
              - unfold GzReadPW2.rd_f2. rewrite HY1, ESY, Hfd1. exact Hfile.
              - rewrite HE1, EER. exact Herrno. }
            pose proof (GZ_RHEAP_NODUP _ _ _ RH2) as NDL1. rewrite map_app in NDL1. apply NoDup_app_remove_l in NDL1.
             
            assert (BLK1 : forall bb, In bb (gz_blks (gz_error_m g ZIface.Z_OK None None)) -> In bb (gz_blks g)).
            { intros bb Hbb. pose proof (GzErrorRun.blks_errmsg ZIface.Z_OK GzNoMsg g) as P1.
              pose proof (GzErrorRun.gz_blks_msg g) as P2.
              change (gz_error_m g ZIface.Z_OK None None) with (gz_set_errmsg ZIface.Z_OK GzNoMsg g) in Hbb.
              apply (Permutation.Permutation_in _ P1) in Hbb. cbn [GzErrorRun.msgblk app] in Hbb.
              apply (Permutation.Permutation_in _ (Permutation.Permutation_sym P2)). apply in_or_app. right. exact Hbb. }
            assert (MAP1 : forall bb, In bb (gz_blks (gz_error_m g ZIface.Z_OK None None)) -> forall k1,
                             bmapS (DState.d_blocks d1) LBL1 bb = Some k1 -> L bb = Some k1).
            { intros bb Hbb k1 Hk1.
              pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
              destruct (HIN bb (BLK1 bb Hbb)) as (k & Hk & _).
              pose proof (GZ_BMAP_LOOKUP _ _ _ _ HL Hk) as E0.
              pose proof (GZ_BMAP_LOOKUP _ _ _ _ RL1 Hk1) as E1d.
              destruct (HF1 bb _ E1d) as [E1'|Hge].
              2: { exfalso. pose proof (GzLiftSeqP.gzl_lookup_in bb _ _ E0) as Hin. destruct HIDS as (HFa & _).
                   rewrite Forall_forall in HFa. pose proof (HFa _ Hin) as Hlt. cbn [fst] in Hlt. clear - Hge Hlt DA1; lia. }
              assert (EQ : ZHooksD.blk_lookup bb (DState.d_blocks d1) = ZHooksD.blk_lookup bb (DState.d_blocks d))
                by (rewrite E1d, E1'; reflexivity).
              assert (E1k : ZHooksD.blk_lookup bb (DState.d_blocks d1) = Some (blk_id k, blk_size k))
                by (rewrite EQ; exact E0).
              pose proof (LK1 bb _ k E0 E1k Hk) as Ik.
              pose proof (GZ_BMAP_KEEP _ _ _ _ bb k HL RL1 NDL1 Hk EQ Ik) as Hk1'.
              rewrite Hk1 in Hk1'. injection Hk1' as <-. exact Hk. }
            assert (FP1 : forall a, gzfp (bmapS (DState.d_blocks d1) LBL1) p (gz_error_m g ZIface.Z_OK None None) a ->
                            gzfp L p g a).
            { intros a [Hpp|(bb & k1 & Hbb & Hbs & Hk1 & Ha)]; [left; exact Hpp|].
              right. exists bb, k1. split; [exact (BLK1 bb Hbb)|]. split; [exact Hbs|].
              split; [exact (MAP1 bb Hbb k1 Hk1)| exact Ha]. }
             
            assert (PRE3 : @GzCallP.gz_call_pre rc PS SB RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S
                             GZREAD_DEPTH_SU GzReadPW2.GZREAD_TICKS_W m2 st1 d1 LB LBL1
                             (Z_to_bv 64 (AddrUS.f_gzfread + 216)) (Z_to_bv 64 (q - 48)) tp fc1 lo B).
            { eapply GzDpostSeqP.gz_call_pre_next;
                [exact GZ_PRELRO_RPRES | exact GZ_RPRES_CLIENT | exact GZ_TLS_CLIENT | exact PREM | exact CP1
                | exact XB1 | exact TLS1 | exact DMR | | exact HS1 | exact HC1 | |].
              - rewrite unsigned_lit by dlia. reflexivity.
              - rewrite DA1. dlia.
              - rewrite DA1.
                assert (TK : GzReadPW2.GZREAD_TICKS_W <= GzRdOpsP.GZFREAD_TICKS_W) by (vm_compute; discriminate).
                clear - HANT TK; lia. }
            assert (FL0 : 0 <= GzRdOpsP.fread_len size nitems) by (apply fread_len_nonneg; dlia).
             
            assert (WIN2 : exists junkb, rw_cells PS m2 b
                             [CB (Z.to_nat (GzRdOpsP.fread_len size nitems)) junkb]).
            { destruct Hx as ((((junkb & Hwin) & HBP) & _) & _). exists junkb.
              apply (fr_keep_client LB LBL (Z_to_bv 64 (q - 48)) tp _ lo m0 st1 d1 m2 LBL1 fc1 B b _ CP1).
              - intros a Ha. cbn [cells_size csize] in Ha.
                assert (Wa : GzReadP.in_buf b (GzRdOpsP.fread_len size nitems) a)
                  by (unfold GzReadP.in_buf; clear - Ha FL0; lia).
                destruct (HBP a Wa) as (NFP & NXS). rewrite unsigned_lit by dlia.
                split; [apply (GZ_RCLIENT_MONO (LB ++ LBL) (LB ++ LBL) q (q - 48) a); [exact (HW2 a Wa) | clear - QB; lia | exact (fun H => H)]|].
                split; [intros Hxa; exact (NFP (fr_err_x_fp L p g a HAP Hself0 Hxa))| exact NXS].
              - apply (DrvAgree.rw_cells_magree PS _ m m0 _ _ MA Hwin). intros a Ha.
                cbn [cells_size csize] in Ha.
                destruct (HW1 a ltac:(unfold GzReadP.in_buf; clear - Ha FL0; lia)) as [HWa _]. clear - HWa DR48 DR0; lia. }
            pose proof REP1 as REP1'. unfold gzrep in REP1'.
            to_evtP.
            apply (gzfreadU_after_b1(Z_to_bv 64 (AddrUS.f_gzfread + 124)) (Z_to_bv 64 (q - 48)) gp tp t0a t1a t2a a0 a1
                     a0a a1a a2a a3a a4a a5a a6a a7a a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 _).
            apply evt_done.
             
            pose proof (RUNW2 (gz_error_m g ZIface.Z_OK None None) f sf (size * nitems) ltac:(dlia)
                          (conj Hrh1 (fun _ => NM1)) Hrdw1) as RUN3.
            destruct (RUN3 (ZHooksS.gs0 d1) SWd1) as (r3 & gh3 & es3 & Erun3 & Lg3 & _ & _ & EV3 & _ & N3 & _ & _ & _ & HR3).
            eapply (@GzLiftSeqP.gzl_seq PState bptr raw_malloc raw_free PS (list Z * gzst) (Z * list Z * gzst)
                      ZHooksD.G0 (mR1 (gz_error_m g ZIface.Z_OK None None)) (fun r _ => ZIface.sret (hR r)) d1 8 8 0 0
                      (gz_blks (gz_error_m g ZIface.Z_OK None None)) _ (fun _ => []) (fun _ _ _ => True)).
            + exact SWd1.
            + exact RUN3.
            + intros x2 kept _. apply GzRunFacts.gz_runL_ret; [dlia | dlia | exact I].
            + intros x2. apply GzRunFacts.gz_lfr_ret.
            + eapply (GzLiftSeqP.gzl_implM_leaves PS _
                        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (mR1 (gz_error_m g ZIface.Z_OK None None))) d1 st1).
              2: { apply (GzLiftSeqP.gzl_fresh raw_malloc raw_free _ ZHooksD.G0 _ d1 r3 gh3
                            (gz_blks (gz_error_m g ZIface.Z_OK None None)) Erun3).
                   - rewrite Lg3. cbn [ZHooksS.gs0 ZHooksS.gs_log]. rewrite app_nil_r, rev_involutive. exact EV3.
                   - rewrite DA1. exact HAN0.
                   - rewrite Lg3. cbn [ZHooksS.gs0 ZHooksS.gs_log]. rewrite app_nil_r, rev_involutive, DA1.
                     unfold GzRdOpsP.GZFREAD_TICKS_W in HANT. dlia.
                   - exact ND1. }
              eapply (GzLiftSeqP.gzl_implM_leaves PS _
                        (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (mR1 (gz_error_m g ZIface.Z_OK None None))) d1 st1).
              2: { exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free _ ZHooksD.G0 _ d1 r3 gh3 Erun3). }
              to_evtP.
              apply (gzfreadU_T5(Z_to_bv 64 (AddrUS.f_gzfread + 124)) (Z_to_bv 64 (q - 48)) gp tp t0a t1a t2a a0 a1 a0 a1
                       a2 a3 a4a a5a a6a a7a a2 a3 s4 s5 s6 s7 s8 s9 s10 s11 t3a t4a t5a t6a F1 fc1 m2 _ ltac:(dlia)
                       ltac:(rewrite Ha1, Ha2; dlia)).
              apply evt_done.
              assert (LW : bv_unsigned (Z_to_bv 64 (bv_unsigned a1 * bv_unsigned a2)) = size * nitems)
                by (rewrite Ha1, Ha2; apply unsigned_lit; clear - Hn; lia).
              assert (LR : 0 <= size * nitems <= GzReadM.GZ_RD_LEN_MAX) by (clear - Hn HLM; lia).
              pose proof (READ p (gz_error_m g ZIface.Z_OK None None) a0 (Z_to_bv 64 (bv_unsigned a1 * bv_unsigned a2)) b
                            (size * nitems) Ha0 LW LR f sf Hf ltac:(rewrite Hsf1; exact Hsf)) as RD.
              unfold GzReadPW2.rd_contractBKDB in RD. apply GzReadPW2.rdo_contractBKDB_BKD in RD.
            unfold GzReadPW2.rdo_contractBKD in RD.
              apply (RD d1 st1 LB LBL1 m2 (Z_to_bv 64 (AddrUS.f_gzfread + 216)) (Z_to_bv 64 (q - 48)) gp tp t0a t1a t2a
                       a1 a1 a3 a0 (Z_to_bv 64 (bv_unsigned a1 * bv_unsigned a2)) a3 a0 a5a a6a a7a a2 a3 s4 s5 s6 s7 s8
                       s9 s10 s11 t3a t4a t5a t6a F1 fc1 lo B).
              * split; [exact Ha3| split; reflexivity].
              * exact PRE3.
              * exact REP1.
              * exact (fr_in_heap_app _ _ LB LBL1 IH1).
              * destruct Hrdw1 as (HWB1 & HWQ1 & HUI1).
                exact (conj HPU (conj Hrh1 (conj HWQ1 (conj HUI1 (conj (fun _ => NM1) (conj HWB1 (conj Hcopy1
                         (conj Hea1 (conj Hbnd Hsz0))))))))).
              * exact F2d1.
              * destruct Hx as (((_ & HBP) & HNL) & HPRW). rewrite FLE in HBP, HNL, HPRW, WIN2.
                split; [exact HEA4|].
                split; [split|].
                -- exact WIN2.
                -- intros a Ha. destruct (HBP a Ha) as (NFP & NXS).
                   split; [intros Hfa; exact (NFP (FP1 a Hfa))| exact NXS].
                -- split; [exact HNL | split; [exact Hb | exact HPRW]].
              * intros a Ha. rewrite unsigned_lit by dlia.
                destruct (HW1 a ltac:(rewrite FLE; exact Ha)) as [HWa HWb].
                split; [clear - HWa DR48 DR0; lia | exact HWb].
              * intros a Ha. rewrite unsigned_lit by dlia.
                apply (GZ_RCLIENT_MONO (LB ++ LBL) (LB ++ LBL1) q (q - 48) a);
                  [apply HW2; rewrite FLE; exact Ha | dlia |].
                intros (k & Hk & Hka). apply in_app_or in Hk. destruct Hk as [Hk|Hk].
                { exists k. split; [apply in_or_app; left; exact Hk| exact Hka]. }
                destruct (DROP1 k Hk) as [Hk1|Hall].
                { exists k. split; [apply in_or_app; right; exact Hk1| exact Hka]. }
                exfalso. destruct Hx as (((_ & HBP) & _) & _).
                apply (proj1 (HBP a ltac:(rewrite FLE; exact Ha))). exact (fr_err_x_fp L p g a HAP Hself0 (Hall a Hka)).
            +  
              intros x2 d2 st2 ms2 ((HQ3 & HL3') & HFR3). clear RUN3. cbn [fst snd] in HL3', HFR3.
              destruct HL3' as (Ex2 & _). subst x2. cbv beta iota in HQ3.
              destruct HQ3 as (t0b & t1b & t2b & a1b & a2b & a3b & a4b & a5b & a6b & a7b & t3b & t4b & t5b & t6b
                               & F2 & fc2 & m3 & LBL2 & E2 & CP3 & LK3
                               & (((REP3 & RH3) & WQ3 & UI3 & CPY3) & BB3 & _ & WIN3 & LEN3)).
              subst ms2.
              match goal with |- context [ret_pc (Z_to_bv 64 ?X)] =>
                replace (ret_pc (Z_to_bv 64 X)) with (Z_to_bv 64 X) by (symmetry; apply ret_pc_even; [dlia| reflexivity])
              end.
              assert (FR3 : rw_cells PS m3 (q - 48) [CB 8 junk; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
              { apply (fr_keep_frame LB LBL1 (Z_to_bv 64 (q - 48)) tp _ lo m2 st2 d2 m3 LBL2 fc2 B (q - 48) _ CP3).
                - rewrite unsigned_lit by dlia. reflexivity.
                - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
                  + intros [Hxa|Hxa].
                    * apply FP1 in Hxa.
                      destruct Hxa as [Hxa|(bb & k & Hbb & _ & Hk & Hxa)]; [clear - Hxa Ha HPB HATOP LOq; lia|].
                      pose proof HIH as HIH1. destruct HIH1 as (_ & HIN & _).
                      destruct (HIN bb Hbb) as (k' & Hk' & Hin). rewrite Hk in Hk'. injection Hk' as <-.
                      pose proof (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Hin) as (_ & _ & HBk).
                      clear - Hxa Ha HBk HATOP LOq; lia.
                    * destruct (HW1 a ltac:(unfold GzReadP.in_buf in Hxa |- *; rewrite FLE; clear - Hxa; lia))
                        as [HWa _].
                      clear - HWa Ha DR48 DR0; lia.
                  + apply (fr_frame_not_xsys48 GZFREAD_DEPTH_SU GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra sp tp fc lo B
                             ltac:(clear - DR48 DR0; lia) Hpre). fold q. clear - Ha; lia.
                - exact FR2. }
              pose proof CP3 as CP3'. destruct CP3' as ((MI3 & ST3 & _) & _).
              rewrite unsigned_lit in ST3 by dlia.
              to_evtP.
              apply (gzfreadU_after_b3 ra s0 s1 s2 s3 (Z_to_bv 64 (AddrUS.f_gzfread + 216)) gp tp t0b t1b t2b a1 a1
                       (GzReadP.wz (Z.of_nat (length (fst r3)))) a1b a2b a3b a4b a5b a6b a7b a2 a3 s4 s5 s6 s7 s8 s9 s10
                       s11 t3b t4b t5b t6b F2 fc2 m3 q lo junk _ ltac:(rewrite Ha1; clear - A1R S0; lia) FR3 ST3 LOq SPR).
              intros STq.
              apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free PS _ ZHooksD.G0 (hR r3) d2 st2 _ _)).
              apply evt_done.
              subst QQ. unfold hR. cbv beta iota.
              exists t0b, t1b, t2b, a1b, a2b, a3b, a4b, a5b, a6b, a7b, t3b, t4b, t5b, t6b, F2, fc2, m3, LBL2.
              assert (EA1 : a1 = Z_to_bv 64 size) by (rewrite <- Ha1; symmetry; apply Z_to_bv_bv_unsigned).
              split.
              { rewrite EA1. unfold GzReadP.wz. rewrite fr_divu_wz by (clear - LEN3 Hn A1R S0; lia). reflexivity. }
              split.
              { apply (@GzDpostSeqP.gz_call_post_seq_w rc PS SB RHEAP rpresS lbl_relS sched_rep sched_fp
                         rauxv_okS RATPS prelro0S GZ_RHEAP_HSTORE GZ_RHEAP_BELOW GZ_RPRES_X GZ_RAUXV_HSTORE GZ_SCHED_FRAME
                         GZ_SCHED_BELOW GZ_HEAP_APART_XSYS GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZFREAD_DEPTH_SU
                         GzRdOpsP.GZFREAD_TICKS_W m st d LB LBL ra (Z_to_bv 64 q) (Z_to_bv 64 (q - 48)) tp fc fc2 lo B
                         m0 m3 m3 (fun a => GzOpenS.gz_error_x L p g a
                                            \/ (gzfp (bmapS (DState.d_blocks d1) LBL1) p
                                                  (gz_error_m g ZIface.Z_OK None None) a
                                                \/ GzReadP.in_buf b (size * nitems) a)) _ st2 d2 LBL2).
                - rewrite <- Esp. exact Hpre.
                - rewrite !unsigned_lit by dlia. clear - DR48 DR0; lia.
                - intros x Hx1 _. apply Uq. rewrite !unsigned_lit in Hx1 by dlia. dlia.
                - exact WM.
                - split; [|exact (proj2 CP3)].
                  eapply GzDpostSeqP.gz_dpost_trans;
                    [exact GZ_RPRES_TRANS | exact GZ_RPRES_WEAKEN | exact GZ_RPRES_LIST | exact (proj1 CP1)
                    | exact (proj1 CP3) | exact DROP1].
                - intros x _ _. reflexivity.
                - apply wmono_refl.
                - exact MI3.
                - rewrite !unsigned_lit by dlia. pose proof (Frame.stk_of_rw_cells PS _ _ _ FR3) as SK.
                  cbn [cells_size csize Nat.add] in SK. replace (q - 48 + Z.of_nat 48) with q in SK by dlia. exact SK.
                - intros a [Ha|[Ha|Ha]].
                  + left. exact (fr_err_x_fp L p g a HAP Hself0 Ha).
                  + left. exact (FP1 a Ha).
                  + right. rewrite FLE. exact Ha. }
              split.
              { apply (GzLkeepSeqP.gz_lkeep_trans RHEAP lbl_relS bmapS GZ_BMAP_KEEP GZ_RHEAP_NODUP d d1 d2 LB LBL LBL1
                         LBL2 st1 m2 HL RL1 RH2 LK1 LK3).
                intros x e Ex0 Ex3. destruct (HFR3 x e Ex3) as [E1x|Hge]; [exact E1x|]. exfalso.
                pose proof (GzLiftSeqP.gzl_lookup_in x _ e Ex0) as Hin.
                destruct HIDS as (HFa & _). rewrite Forall_forall in HFa. pose proof (HFa _ Hin) as Hlt.
                cbn [fst] in Hlt. clear - Hge Hlt DA1; lia. }
              destruct HR3 as (_ & RW3).
              split; [exact REP3|]. split; [exact RH3|]. split; [exact RW3|]. split; [exact CPY3|].
              split; [exact BB3|].
              split; [rewrite FLE; exact WIN3|].
              rewrite FLE. exact LEN3. }
  Qed.

  Theorem gzfread_WRKU :
    @GzRdOpsSU.gzfread_stmtW2_U rc RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S bmapS gz_defrep
      gz_infrep GZFREAD_DEPTH_SU rclientS.
  Proof.
    intros p g b size nitems f sf Hf Hsf Hlen.
    change (frU_contract p g b size nitems f sf).
    destruct (GzReadM.gz_serious g && (gz_again g =? 0) && (gz_have g =? 0)) eqn:EA.
    - exact (frU_caseA p g b size nitems f sf Hf Hsf Hlen EA).
    - destruct (Z.eq_dec (gz_again g) 0) as [A0|AN].
      + exact (frU_caseB0 p g b size nitems f sf Hf Hsf Hlen EA A0).
      + exact (frU_caseB1 p g b size nitems f sf Hf Hsf Hlen EA AN).
  Qed.
End GzFreadWRKU.
