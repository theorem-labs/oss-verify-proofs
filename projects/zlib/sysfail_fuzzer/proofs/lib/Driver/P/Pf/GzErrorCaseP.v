(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import STRW_tac Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Exec RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzErrorWalkP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzRepsC GzReadFrameP GzStateRebuildP SysCellsP RMallocRep
  TrampSysStmt GzStateRebuildC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseCalleeS LibBlkMapKeep GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftReplayZF RMallocE RMalloc_ifaceP RDriver_facts SchedRepS ArmStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require MallocKit_B.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

Ltac znat := repeat match goal with |- context [Z.of_nat ?k] =>
  let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v end.

 
 
 
Lemma ge_wz_signed : forall x : word, Z_to_bv 64 (bv_signed x) = x.
Proof.
  intros x. apply bv_eq. rewrite unsigned_lit_wrap, zb_signed.
  pose proof (bv_unsigned_in_range 64 x) as Hr. unfold bv_modulus in Hr. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Hr.
  destruct (Z.ltb_spec0 (bv_unsigned x) (2^63)).
  - apply Z.mod_small. lia.
  - replace (bv_unsigned x - 2^64) with (bv_unsigned x + (-1) * 2^64) by lia. rewrite Z.mod_add by lia.
    apply Z.mod_small. lia.
Qed.

 
Lemma ge_apart : forall lo1 hi1 lo2 hi2, lo1 < hi1 -> lo2 < hi2 ->
  (forall a, lo1 <= a < hi1 -> lo2 <= a < hi2 -> False) -> hi1 <= lo2 \/ hi2 <= lo1.
Proof.
  intros lo1 hi1 lo2 hi2 H1 H2 H. destruct (Z_le_gt_dec hi1 lo2) as [E|E]; [left; exact E|].
  destruct (Z_le_gt_dec hi2 lo1) as [E'|E']; [right; exact E'|].
  exfalso. apply (H (Z.max lo1 lo2)); lia.
Qed.

 
Lemma gz_cells_parts : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  length pad2 = 4%nat ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m p (firstn 23 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2))
  /\ rw_cells psegsS m (p + 120) [c4 (gz_err g)] /\ rw_cells psegsS m (p + 124) [CB 4 pad2]
  /\ rw_cells psegsS m (p + 128) [c8 ma]
  /\ rw_cells psegsS m (p + 136) (skipn 26 (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hc.
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  assert (E : cs = firstn 23 cs ++ [c4 (gz_err g)] ++ [CB 4 pad2] ++ [c8 ma] ++ skipn 26 cs) by reflexivity.
  assert (S1 : cells_size (firstn 23 cs) = 120%nat) by reflexivity.
  rewrite E in Hc.
  apply rw_cells_app in Hc. destruct Hc as [H1 Hc]. rewrite S1 in Hc. znat.
  apply rw_cells_app in Hc. destruct Hc as [H2 Hc]. cbn [cells_size csize c4 Nat.add] in Hc. znat.
  apply rw_cells_app in Hc. destruct Hc as [H3 Hc]. cbn [cells_size csize Nat.add] in Hc. znat.
  apply rw_cells_app in Hc. destruct Hc as [H4 H5]. cbn [cells_size csize c8 Nat.add] in H5. znat.
  replace (p + 120 + 4) with (p + 124) in H3 by lia. replace (p + 120 + 4 + 4) with (p + 128) in H4 by lia.
  replace (p + 120 + 4 + 4 + 8) with (p + 136) in H5 by lia.
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4| exact H5].
Qed.

 
Lemma gz_cells_err_patch : forall (m m' : mem) W p g v pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  length pad2 = 4%nat ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  munch W m m' -> wmono psegsS m m' -> disjoint_from W p 120 -> disjoint_from W (p + 124) 124 ->
  rw_cells psegsS m' (p + 120) [C4 (wz v)] ->
  rw_cells psegsS m' p (gz_cells (gz_set_err v g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m m' W p g v pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hc MU WM D1 D2 Hv.
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  assert (E : cs = firstn 23 cs ++ [c4 (gz_err g)] ++ skipn 24 cs) by reflexivity.
  assert (E' : gz_cells (gz_set_err v g) pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               = firstn 23 cs ++ [C4 (wz v)] ++ skipn 24 cs) by reflexivity.
  assert (S1 : cells_size (firstn 23 cs) = 120%nat) by reflexivity.
  assert (S2 : cells_size (skipn 24 cs) = 124%nat) by reflexivity.
  rewrite E in Hc. apply rw_cells_app in Hc. destruct Hc as [H1 Hc]. rewrite S1 in Hc. znat.
  apply rw_cells_app in Hc. destruct Hc as [_ H3]. cbn [cells_size csize c4 Nat.add] in H3. znat.
  replace (p + 120 + 4) with (p + 124) in H3 by lia.
  rewrite E'. apply rw_cells_app. split.
  - eapply rw_cells_transport; [exact H1| exact MU| exact WM|]. rewrite S1. znat. exact D1.
  - rewrite S1. znat. apply rw_cells_app. split; [exact Hv|]. cbn [cells_size csize Nat.add]. znat.
    replace (p + 120 + 4) with (p + 124) by lia.
    eapply rw_cells_transport; [exact H3| exact MU| exact WM|]. rewrite S2. znat. exact D2.
Qed.

 
 
 
Lemma gzerr_run_A : forall garb g err msg (d : DS),
  gz_msg g = GzNoMsg -> (err = Z_MEM_ERROR \/ msg = None) ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg (ZHooksS.gs0 d)
  = Prog.MRet (gz_error_m g err msg None, ZHooksS.gs0 d).
Proof.
  intros garb g err msg d Em Hc. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h, gz_msg_freed. rewrite Em.
  unfold ZIface.sbind, ZIface.sret. cbn [Prog.mbind fst snd].
  destruct msg as [s|]; [|reflexivity].
  destruct Hc as [E|Hc]; [|discriminate]. subst err. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma gzerr_A_implM : forall (g : gzst) err msg (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms,
  gz_msg g = GzNoMsg -> (err = Z_MEM_ERROR \/ msg = None) ->
  evt psegsS (Q (gz_error_m g err msg None, d) st) ms ->
  implM psegsS (GzOpenS.gz_error_z g err msg d) st Q ms.
Proof.
  intros g err msg d st Q ms Em Hc HE. unfold GzOpenS.gz_error_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g err msg) d (gz_error_m g err msg None) (ZHooksS.gs0 d) st Q ms
                  (gzerr_run_A ZHooksD.G0 g err msg d Em Hc))).
  change (ZHooksS.gs_log (ZHooksS.gs0 d)) with (@nil ZHooksD.zev).
  cbn [rev ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_l.
  rewrite ZliftSKitP.zexit_gs0. exact HE.
Qed.

 
 
 
Lemma ge_walk_A : forall (Q : machine_state -> Prop) (p err q SP lo : Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (w120 : word)
    (x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> (err = -4 \/ q = 0) ->
  mem_inv psegsS m -> stk psegsS m lo SP -> lo <= SP - 48 -> (p + 248 <= lo \/ SP <= p) ->
  rw_cells psegsS m (p + 128) [C8 (wz 0)] -> rw_cells psegsS m (p + 120) [C4 w120] ->
  (forall (m' : mem) (y10 y11 : word),
     munch [(SP + -48, SP); (p + 120, p + 124)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' -> stk psegsS m' lo SP ->
     rw_cells psegsS m' (p + 120) [C4 (wz err)] ->
     evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 y10 y11 (wz q) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
            F (ret_pc x1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (wz SP) x3 x4 x5 x6 x7 x8 x9 (wz p) (wz err) (wz q) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                        x24 x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros P0 PB ER EQ MI ST LO SEP CM CE K.
  apply (ge_pro_nomsg Q p err q SP lo m F fc x1 x3 x4 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
           x26 x27 x28 x29 x30 x31 P0 PB MI ST LO ltac:(lia) CM).
  intros m1 j MU1 WM1 MI1 ST1 FR1.
  assert (CE1 : rw_cells psegsS m1 (p + 120) [C4 w120]).
  { eapply rw_cells_transport; [exact CE| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
    split; [lia| exact I]. }
   
  assert (TAIL : forall (m2 : mem) (y10 y11 : word) (y8 : word),
     munch [(p + 120, p + 124)] m1 m2 -> wmono psegsS m1 m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 (p + 120) [C4 (wz err)] ->
     evt psegsS Q (MS (mkR x1 (wz (SP + -48)) x3 x4 x5 x6 x7 y8 (wz p) y10 y11 (wz q) x13 x14 x15 x16 x17 x18 x19 x20 x21
                           x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (wz GZE_e0) fc None m2 (seg_rom psegsS))).
  { intros m2 y10 y11 y8 MU2 WM2 MI2 CE2.
    assert (FR2 : rw_cells psegsS m2 (SP + -48) [CB 8 j; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]).
    { eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
      split; [lia| exact I]. }
    assert (ST2 : stk psegsS m2 lo (SP + -48)).
    { eapply stk_transport_disjoint; [exact ST1| exact MU2| exact WM2|]. cbn [disjoint_from].
      destruct ST1 as (S0 & _). split; [lia| exact I]. }
    apply (ge_epi Q SP lo j x1 x8 x9 x18 x19 m2 F fc x1 x3 x4 x5 x6 x7 y8 (wz p) y10 y11 (wz q) x13 x14 x15 x16 x17 x18
             x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 MI2 ST2 ltac:(lia) FR2).
    intros ST3. apply (K m2 y10 y11); [| exact (wmono_trans psegsS _ _ _ WM1 WM2)| exact MI2| exact ST3| exact CE2].
    intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
    rewrite (MU2 x ltac:(cbn [outside]; split; [exact H2| exact I])). apply MU1. cbn [outside]. split; [exact H1| exact I]. }
  destruct (Z.eq_dec err (-4)) as [E|E].
  - subst err.
    apply (ge_set_mem Q p w120 m1 F fc x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz q) (wz 0) (wz q) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 P0 PB MI1 CE1).
    intros m2 MU2 WM2 MI2 CE2. exact (TAIL m2 (wz (-4)) (wz (-4)) (wz q) MU2 WM2 MI2 CE2).
  - destruct EQ as [EQ|EQ]; [contradiction|]. subst q.
    apply (ge_set_null Q p err w120 m1 F fc x1 (wz (SP + -48)) x3 x4 x5 x6 x7 (wz 0) (wz 0) x13 x14 x15 x16 x17 x18 x19
             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 P0 PB ER E MI1 CE1).
    intros m2 MU2 WM2 MI2 CE2. exact (TAIL m2 (wz (-4)) (wz err) (wz 0) MU2 WM2 MI2 CE2).
Qed.

 
 
 
Lemma ge_jal_free : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
       : word),
  evt psegsS Q (MS (mkR (wz GZE_3c) x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                        x25 x26 x27 x28 x29 x30 x31)
         F (wz AddrPS.f_free) fc None m (seg_rom psegsS)) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
                        x28 x29 x30 x31)
         F (wz GZE_38) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros K. unfold GZE_38, GZE_3c in *.
  zstep.
  exact K.
Qed.

Lemma ge_walk_B_post : forall (Q : machine_state -> Prop) (p err q SP lo : Z) (j : list byte) (m : mem)
    (F : bvmap 5 word) (fc : bv 32) (w120 w128 : word) (f1 f8 f9 f18 f19 : word)
    (y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  0 < p -> p + 248 <= 2^64 -> -2^31 <= err < 2^31 -> (err = -4 \/ q = 0) ->
  mem_inv psegsS m -> stk psegsS m lo (SP + -48) -> lo <= SP - 48 -> (p + 248 <= lo \/ SP <= p) ->
  rw_cells psegsS m (SP + -48) [CB 8 j; C8 f19; C8 f18; C8 f9; C8 f8; C8 f1] ->
  rw_cells psegsS m (p + 128) [C8 w128] -> rw_cells psegsS m (p + 120) [C4 w120] ->
  (forall (m' : mem) (z10 z11 : word),
     munch [(p + 120, p + 124); (p + 128, p + 136)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     stk psegsS m' lo SP -> rw_cells psegsS m' (p + 120) [C4 (wz err)] -> rw_cells psegsS m' (p + 128) [C8 (wz 0)] ->
     evt psegsS Q (MS (mkR f1 (wz SP) y3 y4 y5 y6 y7 f8 f9 z10 z11 y12 y13 y14 y15 y16 y17 f18 f19 y20 y21 y22 y23 y24
                           y25 y26 y27 y28 y29 y30 y31)
            F (ret_pc f1) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR (wz GZE_3c) (wz (SP + -48)) y3 y4 y5 y6 y7 (wz q) (wz p) y10 y11 y12 y13 y14 y15 y16 y17 (wz err)
                        f19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
         F (wz GZE_3c) fc None m (seg_rom psegsS)).
Proof.
  intros until y31. intros P0 PB ER EQ MI ST LO SEP FR CM CE K.
  apply (ge_afree Q m F fc (wz GZE_3c) (wz (SP + -48)) y3 y4 y5 y6 y7 (wz q) (wz p) y10 y11 y12 y13 y14 y15 y16 y17
           (wz err) f19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31).
  apply (ge_clr Q p w128 m F fc (wz GZE_3c) (wz (SP + -48)) y3 y4 y5 y6 y7 (wz q) y10 (wz err) y12 y13 y14 y15 y16 y17
           (wz err) f19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 P0 PB MI CM).
  intros m1 MU1 WM1 MI1 CM1.
  assert (CE1 : rw_cells psegsS m1 (p + 120) [C4 w120]).
  { eapply rw_cells_transport; [exact CE| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
    split; [lia| exact I]. }
  assert (TAIL : forall (m2 : mem) (z10 z11 : word),
     munch [(p + 120, p + 124)] m1 m2 -> wmono psegsS m1 m2 -> mem_inv psegsS m2 ->
     rw_cells psegsS m2 (p + 120) [C4 (wz err)] ->
     evt psegsS Q (MS (mkR (wz GZE_3c) (wz (SP + -48)) y3 y4 y5 y6 y7 (wz q) (wz p) z10 z11 y12 y13 y14 y15 y16 y17
                           (wz err) f19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31)
            F (wz GZE_e0) fc None m2 (seg_rom psegsS))).
  { intros m2 z10 z11 MU2 WM2 MI2 CE2.
    assert (FR2 : rw_cells psegsS m2 (SP + -48) [CB 8 j; C8 f19; C8 f18; C8 f9; C8 f8; C8 f1]).
    { eapply rw_cells_transport; [| exact MU2| exact WM2|].
      - eapply rw_cells_transport; [exact FR| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
        split; [lia| exact I].
      - cbn [disjoint_from cells_size csize Nat.add]. znat. split; [lia| exact I]. }
    assert (ST2 : stk psegsS m2 lo (SP + -48)).
    { pose proof ST as (S0 & _).
      eapply stk_transport_disjoint; [| exact MU2| exact WM2|].
      - eapply stk_transport_disjoint; [exact ST| exact MU1| exact WM1|]. cbn [disjoint_from]. split; [lia| exact I].
      - cbn [disjoint_from]. split; [lia| exact I]. }
    assert (CM2 : rw_cells psegsS m2 (p + 128) [C8 (wz 0)]).
    { eapply rw_cells_transport; [exact CM1| exact MU2| exact WM2|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
      split; [lia| exact I]. }
    apply (ge_epi Q SP lo j f1 f8 f9 f18 f19 m2 F fc (wz GZE_3c) y3 y4 y5 y6 y7 (wz q) (wz p) z10 z11 y12 y13 y14 y15 y16
             y17 (wz err) f19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 MI2 ST2 ltac:(lia) FR2).
    intros ST3. apply (K m2 z10 z11); [| exact (wmono_trans psegsS _ _ _ WM1 WM2)| exact MI2| exact ST3| exact CE2| exact CM2].
    intros x Hx. cbn [outside] in Hx. destruct Hx as (H1 & H2 & _).
    rewrite (MU2 x ltac:(cbn [outside]; split; [exact H1| exact I])). apply MU1. cbn [outside]. split; [exact H2| exact I]. }
  destruct (Z.eq_dec err (-4)) as [E|E].
  - subst err.
    apply (ge_set_mem Q p w120 m1 F fc (wz GZE_3c) (wz (SP + -48)) y3 y4 y5 y6 y7 (wz q) y10 y12 y13 y14 y15 y16 y17
             (wz (-4)) f19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 P0 PB MI1 CE1).
    intros m2 MU2 WM2 MI2 CE2. exact (TAIL m2 (wz (-4)) (wz (-4)) MU2 WM2 MI2 CE2).
  - destruct EQ as [EQ|EQ]; [contradiction|]. subst q.
    apply (ge_set_null Q p err w120 m1 F fc (wz GZE_3c) (wz (SP + -48)) y3 y4 y5 y6 y7 y10 y12 y13 y14 y15 y16 y17
             (wz err) f19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 P0 PB ER E MI1 CE1).
    intros m2 MU2 WM2 MI2 CE2. exact (TAIL m2 (wz (-4)) (wz err) MU2 WM2 MI2 CE2).
Qed.

 
 
 
Lemma gzerr_m_A : forall g err msg, gz_msg g = GzNoMsg -> (err = Z_MEM_ERROR \/ msg = None) ->
  gz_error_m g err msg None = gz_set_err err g.
Proof.
  intros g err msg Em Hc. unfold gz_error_m.
  assert (E0 : gz_set_errmsg err GzNoMsg g = gz_set_err err g).
  { unfold gz_set_errmsg, gz_set_msg, gz_set_err. cbn [gz_msg gz_err]. rewrite Em. reflexivity. }
  destruct msg as [s|]; [|exact E0].
  destruct Hc as [E|E]; [|discriminate]. subst err. rewrite Z.eqb_refl. exact E0.
Qed.

Section CaseA.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation L0 d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).

  

  Lemma cpost_A : forall (D TK : Z) (ra sp tp : word) (fc : bv 32) (m m' : mem) (st : PState) (d : DS) (LB LBL : list block)
      (X : Z -> Prop) (lo B p : Z) (kS : block),
    48 <= D ->
    GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
      D TK m st d LB LBL ra sp tp fc lo B ->
    In kS (LB ++ LBL) -> blk_addr kS = p -> 248 <= blk_size kS ->
    (forall a, p + 120 <= a < p + 124 -> X a) ->
    munch [(bv_unsigned sp + -48, bv_unsigned sp); (p + 120, p + 124)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
    stk psegsS m' lo (bv_unsigned sp) ->
    GzCallP.gz_call_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
      (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok sp tp LB LBL X lo m st d
      m' LBL fc B.
  Proof.
    intros D TK ra sp tp fc m m' st d LB LBL X lo B p kS HD Hpre HK0 HA1 HN1 HX MU WM MI' ST'.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK) & (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS)).
    subst tp.
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m kS HR HK0) as (B0 & B1 & B2).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (INB : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. exists kS. split; [exact HK0| lia]. }
    assert (AGR : forall x : word, ~ (bv_unsigned sp - 48 <= bv_unsigned x < bv_unsigned sp) ->
                  ~ (p + 120 <= bv_unsigned x < p + 124) -> m' x = m x).
    { intros x H1 H2. apply MU. cbn [outside]. split; [lia| split; [exact H2| exact I]]. }
    unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
    split; [| split; [exact (conj HFRM HBRK)| exact (conj HND HIDS)]].
    split; [exact MI'|]. split; [exact ST'|].
    split.
    { eapply (GzCallConcP.gzc_rauxv_hstore st (LB ++ LBL) m m' B HAUX HR WM).
      intros x [(Hx & Hn)|Hx]; apply AGR.
      - lia.
      - intros Hw. apply Hn. apply INB. lia.
      - lia.
      - lia. }
    split.
    { eapply (GzCallConcP.gzc_rheap_hstore st (LB ++ LBL) m m' HR WM).
      intros x Hx Hn. apply AGR; [lia| intros Hw; apply Hn, INB; lia]. }
    split; [exact HL0|].
    split.
    { eapply (GzCallConcP.gzc_rpres_x (LB ++ LBL) lo (bv_unsigned sp) _ m m' HATL _ WM).
      Unshelve. 2: { intros k Hk. exact (proj2 (proj2 (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HR Hk))). }
      intros x Hlo HXn. apply AGR; [lia|]. intros Hw. apply HXn. left. apply HX. lia. }
    split.
    { eapply SysCellsP.sys_cells_magree; [apply (DrvAgree.magree_of_munch _ _ _ _ MU WM)| | exact HSYS].
      intros a Ha. cbn [outside]. split; [lia|]. split; [|exact I].
      intros Hw. apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a ltac:(lia))). left. exact Ha. }
    split.
    { eapply rw_cells_transport; [exact HERR| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
      split; [lia|]. split; [|exact I].
      apply ge_apart; [lia| lia|]. intros a Ha1' Ha2'.
      apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a ltac:(lia))). right. left. exact Ha1'. }
    split.
    { eapply (GzCallConcP.gzc_sched_frame m m' d HSCH WM).
      intros x Hx. pose proof (GzCallConcP.gzc_sched_below _ Hx) as SB. apply AGR; [lia|].
      intros Hw. apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m (bv_unsigned x) HR
                          (INB (bv_unsigned x) ltac:(lia))).
      right. right. exact Hx. }
    intros k Hk. left. exact Hk.
  Qed.

  Lemma gzerr_caseA :
    forall (D : Z), 48 <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z),
      gz_msg g = GzNoMsg -> (err = Z_MEM_ERROR \/ msg = None) -> (msg = None -> bv_unsigned a2 = 0) ->
      bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
      gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p g ->
      gz_in_heap (L0 d LBL) g LBL ->
      @GzOpenS.cpre rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_error_z g err msg d) st
        (GzOpenS.gz_error_postC psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok LibBlkMap.bmap
           GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (L0 d LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err msg lo B Em Hc Hq Ha0 Ha1 Herr Hrep Hheap Hpre.
    apply (gzerr_A_implM g err msg d st _ _ Em Hc).
    rewrite (gzerr_m_A g err msg Em Hc).
    pose proof Hpre as Hpre0. unfold GzOpenS.cpre in Hpre0.
    unfold GzOpenS.cpre, GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK) & (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS)).
    subst tp.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hcl & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof Hrest as (Hpb & Hpc & Hmsgok & Hbuf & Hstok).
    unfold msg_ok in Hmsgok. rewrite Em in Hmsgok. subst ma.
    pose proof Hheap as (HNDB & HIN & HINJ).
    destruct HS as (k0 & HL1 & HA1 & HN1).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1 & HL2 & HI2).
    rewrite HL1 in HL2. injection HL2 as <-.
    assert (HK0 : In k0 (LB ++ LBL)) by (apply in_or_app; right; exact HI2).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k0 HR HK0) as (B0 & B1 & B2).
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k0 HR HK0) as BP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (P0 : 0 < p) by lia. assert (PB : p + 248 <= ATOP) by lia.
    assert (INB : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. exists k0. split; [exact HK0| lia]. }
    destruct (gz_cells_parts m p g pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hcl)
      as (_ & CE & _ & CM & _).
    set (q := bv_unsigned a2).
    assert (Esp : wz (bv_unsigned sp) = sp) by apply Z_to_bv_bv_unsigned.
    assert (Ea0 : wz p = a0) by (rewrite <- Ha0; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : wz err = a1) by (rewrite <- Ha1; apply ge_wz_signed).
    assert (Ea2 : wz q = a2) by (unfold q; apply Z_to_bv_bv_unsigned).
    assert (ER : -2^31 <= err < 2^31) by (unfold gz_s32 in Herr; lia).
    assert (EQ : err = -4 \/ q = 0).
    { destruct Hc as [E|E]; [left; rewrite E; reflexivity| right; exact (Hq E)]. }
    rewrite <- Ea0, <- Ea1, <- Ea2.
    match goal with |- evt _ ?Q _ => set (QQ := Q) end.
    rewrite <- Esp at 1.
    apply (ge_walk_A QQ p err q (bv_unsigned sp) lo m F fc (wz (gz_err g)) ra gp (wz RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4
             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 P0 ltac:(lia) ER EQ HMI HSTK ltac:(lia)
             ltac:(left; lia) CM CE).
    intros m' y10 y11 MU WM MI' ST' CE'.
     
    assert (AGR : forall x : word, ~ (bv_unsigned sp - 48 <= bv_unsigned x < bv_unsigned sp) ->
                  ~ (p + 120 <= bv_unsigned x < p + 124) -> m' x = m x).
    { intros x H1 H2. apply MU. cbn [outside]. split; [lia| split; [exact H2| exact I]]. }
    apply evt_done. unfold QQ, GzOpenS.gz_error_postC. cbv beta.
     
    split; [| cbn [snd]; intros x e Hx _; exact Hx].
    unfold GzOpenS.gz_error_post. cbv beta iota.
    exists t0, t1, t2, y10, y11, (wz q), a3, a4, a5, a6, a7, t3, t4, t5, t6, m', LBL.
    split; [rewrite Esp; reflexivity|].
    split.
    { unfold GzOpenS.cpost.
      exact (cpost_A D _ ra sp _ fc m m' st d LB LBL _ lo B p k0 HD Hpre0 HK0 HA1 HN1
               (fun a Ha => or_introl Ha) MU WM MI' ST'). }
    split; [intros x e H; left; exact H|].
    split; [intros x e k _ _ Hk; exact (LibBlkMap.bmap_In _ _ _ _ Hk)|].
    split.
    { assert (Hsb : GzStateRebuildP.gz_same_blocks g (gz_set_err err g)).
      { unfold GzStateRebuildP.gz_same_blocks. cbn [gz_self gz_path_blk gz_path gz_in gz_out gz_strm gz_msg gz_set_err].
        repeat split; left; reflexivity. }
      assert (HRG' : gz_ranges (gz_set_err err g)).
      { clear - HRG Herr. revert HRG Herr. unfold gz_ranges. cbn -[gz_u32 gz_s32 gz_s64]. tauto. }
      assert (Hrest' : gzrest psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p (gz_set_err err g) pa 0 ia oa).
      { apply gzrest_set_err; [exact Hrest|]. intros b s E. rewrite Em in E. discriminate. }
      apply (GzStateRebuildP.gzrep_rebuild psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m m' (L0 d LBL) p g
               (gz_set_err err g) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               GzReadFrameP.gz_defrepC_heap_frame GzReadFrameP.gz_infrepC_heap_frame Hrep Hsb Hrest' HRG' Hbf Hmd
               L1 L2 L3 L4 WM).
      - intros a Ha Hw.
        assert (HA : 0 <= a < ATOP).
        { destruct Ha as [Ha|(b & k & Hb & Hk & Hr)]; [lia|].
          assert (Hbg : In b (gz_blks g)) by (change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hb).
          destruct (HIN b Hbg) as (k' & Hk' & Hk'L). rewrite Hk in Hk'. injection Hk' as <-.
          destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Hk'L))) as (C0 & C1 & C2).
          lia. }
        assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; lia).
        apply AGR; rewrite EW; [lia|]. intros Hw'. apply Hw. unfold gz_state_w. lia.
      - apply (gz_cells_err_patch m m' _ p g err pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hcl MU WM).
        + cbn [disjoint_from]. split; [lia| split; [lia| exact I]].
        + cbn [disjoint_from]. split; [lia| split; [lia| exact I]].
        + exact CE'. }
    exact Hheap.
  Qed.

   
   
   
  Lemma gzfree_run_none : forall garb g (d : DS), gz_msg_freed g = None ->
    GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g (ZHooksS.gs0 d) = Prog.MRet (tt, ZHooksS.gs0 d).
  Proof. intros garb g d HF. unfold GzErrorS.gz_msg_free_h. rewrite HF. reflexivity. Qed.

  Lemma gzfree_none_implM : forall (g : gzst) (d : DS) st (Q : unit * DS -> PState -> machine_state -> Prop) ms,
    gz_msg_freed g = None -> evt psegsS (Q (tt, d) st) ms ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st Q ms.
  Proof.
    intros g d st Q ms HF HE.
    apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS _ ZHooksD.G0
                    (fun hk => GzErrorS.gz_msg_free_h hk g) d tt (ZHooksS.gs0 d) st Q ms (gzfree_run_none ZHooksD.G0 g d HF))).
    change (ZHooksS.gs_log (ZHooksS.gs0 d)) with (@nil ZHooksD.zev).
    cbn [rev ZHooksD.replayD].
    apply ZcLift.implMD_modify_l. apply ZcLift.implMD_modify_l.
    rewrite ZliftSKitP.zexit_gs0. exact HE.
  Qed.

  Lemma gzerr_null_A :
    forall (D : Z), 48 <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p ma : Z) (g : gzst)
           (lo B : Z),
      gz_msg g = GzNoMsg ->
      bv_unsigned a0 = p -> bv_unsigned a1 = 0 -> bv_unsigned a2 = 0 ->
      rw_cells psegsS m (p + 120) [c4 (gz_err g)] -> rw_cells psegsS m (p + 128) [c8 ma] ->
      msg_ok psegsS m (L0 d LBL) g ma ->
      (exists kS : block, In kS LBL /\ blk_addr kS = p /\ 248 <= blk_size kS) ->
      GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
        (GzCloseCalleeS.callee_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok LibBlkMap.bmap
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B m d
           (GzOpenS.gz_error_x (L0 d LBL) p g) (GzCloseCalleeS.msg_frees g)
           (fun m' => rw_cells psegsS m' (p + 120) [c4 0] /\ rw_cells psegsS m' (p + 128) [c8 0]))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p ma g lo B Em Ha0 Ha1 Ha2 CE CM Hmsgok (kS & HkS & HA1 & HN1) Hpre.
    assert (HF : gz_msg_freed g = None) by (unfold gz_msg_freed; rewrite Em; reflexivity).
    apply (gzfree_none_implM g d st _ _ HF).
    unfold msg_ok in Hmsgok. rewrite Em in Hmsgok. subst ma.
    pose proof Hpre as Hpre0.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & _ & _ & _ & _ & (_ & HSTK & HLOD & HMI & _ & _) & _ & _ & HATL & _) & (HTPR & _)).
    subst tp.
    assert (HK0 : In kS (LB ++ LBL)) by (apply in_or_app; right; exact HkS).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m kS HR HK0) as (B0 & B1 & B2).
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m kS HR HK0) as BP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (P0 : 0 < p) by lia. assert (PB : p + 248 <= ATOP) by lia.
    assert (Esp : wz (bv_unsigned sp) = sp) by apply Z_to_bv_bv_unsigned.
    assert (Ea0 : wz p = a0) by (rewrite <- Ha0; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : wz 0 = a1) by (rewrite <- Ha1; apply Z_to_bv_bv_unsigned).
    assert (Ea2 : wz 0 = a2) by (rewrite <- Ha2; apply Z_to_bv_bv_unsigned).
    rewrite <- Ea0, <- Ea1, <- Ea2.
    match goal with |- evt _ ?Q _ => set (QQ := Q) end.
    rewrite <- Esp at 1.
    apply (ge_walk_A QQ p 0 0 (bv_unsigned sp) lo m F fc (wz (gz_err g)) ra gp (wz RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4
             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 P0 ltac:(lia) ltac:(lia) (or_intror eq_refl) HMI HSTK
             ltac:(lia) ltac:(left; lia) CM CE).
    intros m' y10 y11 MU WM MI' ST' CE'.
    apply evt_done. unfold QQ, GzCloseCalleeS.callee_post. cbv beta iota.
    exists t0, t1, t2, y10, y11, (wz 0), a3, a4, a5, a6, a7, t3, t4, t5, t6, F, fc, m', LBL.
    split; [rewrite Esp; reflexivity|].
    split.
    { exact (cpost_A D _ ra sp _ fc m m' st d LB LBL _ lo B p kS HD Hpre0 HK0 HA1 HN1
               (fun a Ha => or_introl Ha) MU WM MI' ST'). }
    split.
    { unfold GzCloseCalleeS.freed_post, GzCloseCalleeS.msg_frees. rewrite HF.
      split; [destruct d; reflexivity|]. split; [intros x; reflexivity|].
      split; [intros k Hk _; exact Hk| intros x k _ Hk; exact Hk]. }
    split; [exact CE'|].
    eapply rw_cells_transport; [exact CM| exact MU| exact WM|]. cbn [disjoint_from cells_size csize c8 Nat.add]. znat.
    split; [lia| split; [lia| exact I]].
  Qed.
End CaseA.

 
 
 
Lemma ge_bptr_eqb_true : forall p q : bptr, bptr_eqb p q = true <-> p = q.
Proof.
  intros [a i] [b j]. unfold bptr_eqb. cbn [fst snd]. rewrite andb_true_iff, MallocKit_B.aptr_eqb_eq, Z.eqb_eq.
  split; [intros [-> ->]; reflexivity| intros E; injection E as -> ->; tauto].
Qed.

Lemma ge_In_lb_remove_keep : forall pid l k, In k l -> blk_id k <> pid -> In k (lb_remove pid l).
Proof.
  intros pid l k. unfold lb_remove. induction l as [|b l IH]; intros Hk Hn; [destruct Hk|].
  rewrite filter_cons. destruct Hk as [->|Hk].
  - destruct (decide _) as [Y|N]; [left; reflexivity|].
    exfalso. apply N. destruct (bptr_eqb (blk_id k) pid) eqn:E; [apply ge_bptr_eqb_true in E; contradiction| exact I].
  - destruct (decide _); [right|]; apply IH; assumption.
Qed.

Lemma ge_In_lb_remove_inv : forall pid l k, In k (lb_remove pid l) -> In k l /\ blk_id k <> pid.
Proof.
  intros pid l k. unfold lb_remove. induction l as [|b l IH]; intros Hk; [destruct Hk|].
  rewrite filter_cons in Hk. destruct (decide _) as [Y|N].
  - destruct Hk as [<-|Hk].
    + split; [left; reflexivity|]. intros E. rewrite E in Y.
      assert (R : bptr_eqb pid pid = true) by (apply ge_bptr_eqb_true; reflexivity). rewrite R in Y. exact Y.
    + destruct (IH Hk) as [H1 H2]. split; [right; exact H1| exact H2].
  - destruct (IH Hk) as [H1 H2]. split; [right; exact H1| exact H2].
Qed.

Lemma ge_lb_remove_app_l : forall pid LB LBL, ~ In pid (map blk_id LB) ->
  lb_remove pid (LB ++ LBL) = LB ++ lb_remove pid LBL.
Proof.
  intros pid LB LBL. unfold lb_remove. induction LB as [|b LB IH]; intros H; [reflexivity|].
  cbn [app map] in H |- *. rewrite filter_cons. destruct (decide _) as [Y|N].
  - f_equal. apply IH. intros H'. apply H. right. exact H'.
  - exfalso. apply N. destruct (bptr_eqb (blk_id b) pid) eqn:Eb; [| exact I].
    apply ge_bptr_eqb_true in Eb. apply H. left. exact Eb.
Qed.

Lemma ge_lrem_lb_remove : forall b bl LBL k, LibBlkMap.lbl_rel bl LBL -> List.NoDup (map blk_id LBL) ->
  LibBlkMap.bmap bl LBL b = Some k -> LibBlkMap.lrem b bl LBL = lb_remove (blk_id k) LBL.
Proof.
  induction bl as [|[i [p n]] bl IH]; intros [|blk LBL] k Hr ND Hm; cbn in Hr, Hm; try contradiction; try discriminate.
  cbn [LibBlkMap.lrem]. destruct (i =? b)%N eqn:E.
  - injection Hm as <-. symmetry. exact (RDriver_facts.lb_remove_head blk LBL ND).
  - pose proof (LibBlkMap.bmap_In _ _ _ _ Hm) as Hk.
    cbn [map] in ND. pose proof ND as ND0. apply NoDup_cons_iff in ND0. destruct ND0 as [NI ND'].
    assert (NE : blk_id blk <> blk_id k) by (intros Ex; apply NI; rewrite Ex; apply in_map; exact Hk).
    unfold lb_remove. rewrite filter_cons. destruct (decide _) as [Y|N].
    + f_equal. apply IH; [tauto| exact ND'| exact Hm].
    + exfalso. apply N. destruct (bptr_eqb (blk_id blk) (blk_id k)) eqn:Eb; [apply ge_bptr_eqb_true in Eb; contradiction| exact I].
Qed.

Lemma ge_lookup_notin : forall x (bs : list (N * (bptr * Z))), ~ In x (map fst bs) -> ZHooksD.blk_lookup x bs = None.
Proof.
  intros x bs. induction bs as [|[b' pq] bs IH]; intros H; [reflexivity|].
  cbn [ZHooksD.blk_lookup map fst] in *. destruct (N.eqb_spec b' x) as [E|E]; [exfalso; apply H; left; exact E|].
  apply IH. intros H'. apply H. right. exact H'.
Qed.

Lemma ge_lookup_remove : forall b x (bs : list (N * (bptr * Z))), List.NoDup (map fst bs) ->
  ZHooksD.blk_lookup x (ZHooksD.blk_remove b bs) = if (x =? b)%N then None else ZHooksD.blk_lookup x bs.
Proof.
  intros b x bs. induction bs as [|[b' pq] bs IH]; intros ND.
  - cbn [ZHooksD.blk_remove ZHooksD.blk_lookup]. destruct (x =? b)%N; reflexivity.
  - cbn [map fst] in ND. apply NoDup_cons_iff in ND. destruct ND as [NI ND].
    cbn [ZHooksD.blk_remove]. destruct (N.eqb_spec b' b) as [E|E].
    + subst b'. destruct (N.eqb_spec x b) as [Ex|Ex].
      * subst x. exact (ge_lookup_notin b bs NI).
      * cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec b x) as [E'|E']; [congruence| reflexivity].
    + cbn [ZHooksD.blk_lookup]. destruct (N.eqb_spec b' x) as [E'|E'].
      * subst b'. destruct (N.eqb_spec x b); [contradiction| reflexivity].
      * exact (IH ND).
Qed.

 
Section GeLiftBind.
  Context {St ptr T H : Type} (segs : list Segment).
  Lemma ge_implMD_liftP_bind : forall {A B} (m : Monad.M St A) (f : A -> MD St ptr T H B) (d : dstate ptr T H) s Q ms,
    implM segs m s (fun a s' ms' => implM segs (f a d) s' Q ms') ms ->
    implM segs (bindD (liftP m) f d) s Q ms.
  Proof.
    intros A B m f d s Q ms H0. unfold bindD, liftP.
    refine (implM_bind segs _ _ s (fun p s' ms' => implM segs (f (fst p) (snd p)) s' Q ms') Q ms _ _).
    - refine (implM_bind segs _ _ s (fun a s' ms' => implM segs (f a d) s' Q ms') _ ms H0 _).
      intros a s' ms' Ha. apply implM_ret. apply evt_done. exact Ha.
    - intros p s' ms' Hp. exact Hp.
  Qed.
End GeLiftBind.

 
Definition ge_dexit (d : DS) (b : N) : DS :=
  ZliftSKitP.zexit (ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                      (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b])
    (DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d))).

Lemma ge_dexit_eq : forall d b, ge_dexit d b = DState.sd_blocks d (ZHooksD.blk_remove b (DState.d_blocks d)).
Proof. intros d b. destruct d. destruct d_t. reflexivity. Qed.

Lemma gzfree_run_some : forall garb g (d : DS) b, gz_msg_freed g = Some b ->
  GzErrorS.gz_msg_free_h (ZHooksS.hooksS garb) g (ZHooksS.gs0 d)
  = Prog.MRet (tt, ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                     (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof.
  intros garb g d b HF. unfold GzErrorS.gz_msg_free_h. rewrite HF. cbn [ZHooksS.hooksS ZHooksS.gh_free].
  unfold ZHooksS.tramp_free. reflexivity.
Qed.

Lemma gzfree_some_implM : forall (g : gzst) (d : DS) st (Q : unit * DS -> PState -> machine_state -> Prop) ms b pid n,
  gz_msg_freed g = Some b -> ZHooksD.blk_lookup b (DState.d_blocks d) = Some (pid, n) ->
  implM psegsS (raw_free pid) st (fun _ s1 ms1 => evt psegsS (Q (tt, ge_dexit d b) s1) ms1) ms ->
  implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st Q ms.
Proof.
  intros g d st Q ms b pid n HF Hlk HFR.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_msg_free_h hk g) d tt _ st Q ms (gzfree_run_some ZHooksD.G0 g d b HF))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
  apply (ZliftReplayZF.zliftS_replay_ZF raw_malloc raw_free psegsS b [] _ _ d pid n st Q ms Hlk).
  apply ZcLift.implMD_assoc_l. apply ge_implMD_liftP_bind.
  eapply implM_mono; [exact HFR|]. intros [] s1 ms1 H1. cbv beta.
  apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbn [ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply implM_ret. exact H1.
Qed.

 
Lemma nodup_drop_mid : forall (x y a : N) (l1 l2 : list N),
  List.NoDup (x :: y :: l1 ++ a :: l2) -> In a (y :: l1 ++ l2) -> False.
Proof.
  intros x y a l1 l2 ND H. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
  change (y :: l1 ++ a :: l2) with ((y :: l1) ++ a :: l2) in ND. apply NoDup_remove_2 in ND. apply ND. exact H.
Qed.

Lemma nodup_drop_mid2 : forall (x y a : N) (l1 l2 : list N),
  List.NoDup (x :: y :: l1 ++ a :: l2) -> List.NoDup (x :: y :: l1 ++ l2).
Proof.
  intros x y a l1 l2 ND. change (x :: y :: l1 ++ a :: l2) with ((x :: y :: l1) ++ a :: l2) in ND.
  apply NoDup_remove_1 in ND. exact ND.
Qed.

 
Definition ge_pack (P : Prop) : Prop := P.
Ltac ge_hide H := let H' := fresh H in pose proof (H : ge_pack _) as H'; clear H; rename H' into H.

Lemma ge_ret_3c : ret_pc (wz GZE_3c) = wz GZE_3c.
Proof. unfold GZE_3c. apply ret_pc_even; [lia| reflexivity]. Qed.

 
Lemma gzerr_run_B : forall garb g err msg (d : DS) b,
  gz_msg_freed g = Some b -> (err = Z_MEM_ERROR \/ msg = None) ->
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg (ZHooksS.gs0 d)
  = Prog.MRet (gz_error_m g err msg None,
               ZHooksS.gs_with (ZHooksS.gs0 d) (DState.d_alloc_n d) (DslZlibS.zt_sys (DState.d_t d))
                 (DslZlibS.zt_errno (DState.d_t d)) [ZHooksD.ZF b]).
Proof.
  intros garb g err msg d b HF Hc. unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h. rewrite HF.
  unfold ZIface.sbind, ZIface.sret. cbn [ZHooksS.hooksS ZHooksS.gh_free]. unfold ZHooksS.tramp_free. cbn [Prog.mbind fst snd].
  destruct msg as [s|]; [|reflexivity].
  destruct Hc as [E|Hc]; [|discriminate]. subst err. rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma gzerr_B_implM : forall (g : gzst) err msg (d : DS) st (Q : gzst * DS -> PState -> machine_state -> Prop) ms b pid n,
  gz_msg_freed g = Some b -> (err = Z_MEM_ERROR \/ msg = None) ->
  ZHooksD.blk_lookup b (DState.d_blocks d) = Some (pid, n) ->
  implM psegsS (raw_free pid) st (fun _ s1 ms1 => evt psegsS (Q (gz_error_m g err msg None, ge_dexit d b) s1) ms1) ms ->
  implM psegsS (GzOpenS.gz_error_z g err msg d) st Q ms.
Proof.
  intros g err msg d st Q ms b pid n HF Hc Hlk HFR. unfold GzOpenS.gz_error_z.
  apply (proj2 (ZliftSKitP.zliftS_unfold raw_malloc raw_free psegsS _ ZHooksD.G0
                  (fun hk => GzErrorS.gz_error_h hk g err msg) d (gz_error_m g err msg None) _ st Q ms
                  (gzerr_run_B ZHooksD.G0 g err msg d b HF Hc))).
  cbn [ZHooksS.gs_log ZHooksS.gs_with rev app].
  apply (ZliftReplayZF.zliftS_replay_ZF raw_malloc raw_free psegsS b [] _ _ d pid n st Q ms Hlk).
  apply ZcLift.implMD_assoc_l. apply ge_implMD_liftP_bind.
  eapply implM_mono; [exact HFR|]. intros [] s1 ms1 H1. cbv beta.
  apply ZcLift.implMD_assoc_l. apply ZcLift.implMD_modify_l. cbn [ZHooksD.replayD].
  apply ZcLift.implMD_modify_l. apply implM_ret. exact H1.
Qed.



Lemma gz_cells_errmsg_patch : forall (m m' : mem) p g v pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  length pad2 = 4%nat ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  wmono psegsS m m' ->
  (forall a, (p <= a < p + 120 \/ p + 124 <= a < p + 128 \/ p + 136 <= a < p + 248) -> m' (wa a) = m (wa a)) ->
  rw_cells psegsS m' (p + 120) [C4 (wz v)] -> rw_cells psegsS m' (p + 128) [C8 (wz 0)] ->
  rw_cells psegsS m' p
    (gz_cells (gz_set_msg GzNoMsg (gz_set_err v g)) pa 0 ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
Proof.
  intros m m' p g v pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hc WM AG Hv Hm.
  set (cs := gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in *.
  assert (E : cs = firstn 23 cs ++ [c4 (gz_err g)] ++ [CB 4 pad2] ++ [c8 ma] ++ skipn 26 cs) by reflexivity.
  assert (E' : gz_cells (gz_set_msg GzNoMsg (gz_set_err v g)) pa 0 ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2
               = firstn 23 cs ++ [C4 (wz v)] ++ [CB 4 pad2] ++ [C8 (wz 0)] ++ skipn 26 cs) by reflexivity.
  assert (S1 : cells_size (firstn 23 cs) = 120%nat) by reflexivity.
  assert (S5 : cells_size (skipn 26 cs) = 112%nat) by reflexivity.
  rewrite E in Hc.
  apply rw_cells_app in Hc. destruct Hc as [H1 Hc]. rewrite S1 in Hc. znat.
  apply rw_cells_app in Hc. destruct Hc as [_ Hc]. cbn [cells_size csize c4 Nat.add] in Hc. znat.
  apply rw_cells_app in Hc. destruct Hc as [H3 Hc]. cbn [cells_size csize Nat.add] in Hc. znat.
  apply rw_cells_app in Hc. destruct Hc as [_ H5]. cbn [cells_size csize c8 Nat.add] in H5. znat.
  rewrite E'. apply rw_cells_app. split.
  { apply (rw_cells_agree psegsS m m' p _ H1 WM). rewrite S1. znat. intros a Ha. apply AG. lia. }
  rewrite S1. znat. apply rw_cells_app. split; [exact Hv|]. cbn [cells_size csize Nat.add]. znat.
  apply rw_cells_app. split.
  { replace (p + 120 + 4) with (p + 124) by lia. replace (p + 120 + 4) with (p + 124) in H3 by lia.
    apply (rw_cells_agree psegsS m m' (p + 124) _ H3 WM). cbn [cells_size csize Nat.add]. znat.
    intros a Ha. apply AG. lia. }
  cbn [cells_size csize Nat.add]. znat. apply rw_cells_app. split.
  { replace (p + 120 + 4 + 4) with (p + 128) by lia. exact Hm. }
  cbn [cells_size csize Nat.add]. znat.
  replace (p + 120 + 4 + 4 + 8) with (p + 136) by lia. replace (p + 120 + 4 + 4 + 8) with (p + 136) in H5 by lia.
  apply (rw_cells_agree psegsS m m' (p + 136) _ H5 WM). rewrite S5. znat. intros a Ha. apply AG. lia.
Qed.

 
 
 
Section CaseB.
  Context {rc : runConstT}.
  #[local] Abbreviation block := MallocBlocks.block.
  #[local] Abbreviation L0 d LBL := (LibBlkMap.bmap (DState.d_blocks d) LBL).
   
  Hypothesis HFREE : @RMallocE.rfree_stmt_e rc.

  Lemma gzerr_null_B :
    forall (D : Z), 48 + RMalloc_iface.RFREE_STACK <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p ma : Z) (g : gzst)
           (lo B : Z) (b : N) (sm : list Z),
      gz_msg g = GzMsg b sm ->
      bv_unsigned a0 = p -> bv_unsigned a1 = 0 -> bv_unsigned a2 = 0 ->
      rw_cells psegsS m (p + 120) [c4 (gz_err g)] -> - 2 ^ 31 <= gz_err g < 2 ^ 31 ->
      rw_cells psegsS m (p + 128) [c8 ma] ->
      msg_ok psegsS m (L0 d LBL) g ma ->
      (exists kS : block, In kS LBL /\ blk_addr kS = p /\ 248 <= blk_size kS) ->
      (forall (b0 : N) (s0 : list Z) (k : block), gz_msg g = GzMsg b0 s0 -> L0 d LBL b0 = Some k ->
         blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) ->
      GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => GzErrorS.gz_msg_free_h hk g) d) st
        (GzCloseCalleeS.callee_post psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok LibBlkMap.bmap
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B m d
           (GzOpenS.gz_error_x (L0 d LBL) p g) (GzCloseCalleeS.msg_frees g)
           (fun m' => rw_cells psegsS m' (p + 120) [c4 0] /\ rw_cells psegsS m' (p + 128) [c8 0]))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p ma g lo B b sm Em Ha0 Ha1 Ha2 CE ER CM Hmsgok (kS & HkS & HA1 & HN1) HAP Hpre.
    unfold RMalloc_iface.RFREE_STACK in HD.
    unfold msg_ok in Hmsgok. rewrite Em in Hmsgok. destruct Hmsgok as (Hne & (k & Hk & HkA & HkN) & Hmc).
    assert (HF : gz_msg_freed g = Some b).
    { unfold gz_msg_freed. rewrite Em. destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [contradiction| reflexivity]. }
    pose proof Hpre as Hpre0.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK) & (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS)).
    subst tp.
    pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 Hk) as Hlk.
    apply (gzfree_some_implM g d st _ _ b (blk_id k) (blk_size k) HF Hlk).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as HkL.
    pose proof (HAP b sm k Em Hk) as HAPk.
    assert (HK0 : In kS (LB ++ LBL)) by (apply in_or_app; right; exact HkS).
    assert (HkLB : In k (LB ++ LBL)) by (apply in_or_app; right; exact HkL).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m kS HR HK0) as (B0 & B1 & B2).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HR HkLB) as (K0 & K1 & K2).
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m kS HR HK0) as BP.
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k HR HkLB) as KP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (P0 : 0 < p) by lia. assert (PB : p + 248 <= ATOP) by lia.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR) as NDI.
    assert (Hid : blk_id kS <> blk_id k).
    { intros E. assert (Ek : kS = k)
        by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kS k NDI HK0 HkLB); exact E).
      subst kS. lia. }
    assert (INB : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. exists kS. split; [exact HK0| lia]. }
    set (SPw := bv_unsigned sp).
    assert (SPHI : SPw <= 2^47) by (unfold SPw; lia).
    assert (LOSP : lo <= SPw - D) by (unfold SPw; lia).
    assert (Esp : wz SPw = sp) by (unfold SPw; apply Z_to_bv_bv_unsigned).
    assert (Ea0 : wz p = a0) by (rewrite <- Ha0; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : wz 0 = a1) by (rewrite <- Ha1; apply Z_to_bv_bv_unsigned).
    assert (Ea2 : wz 0 = a2) by (rewrite <- Ha2; apply Z_to_bv_bv_unsigned).
    rewrite <- Ea0, <- Ea1, <- Ea2.
     
    refine (implM_evt psegsS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    match goal with |- evt _ ?P _ => set (PP := P) end.
    rewrite <- Esp at 1.
    assert (CM0 : rw_cells psegsS m (p + 128) [C8 (wz (blk_addr k))]) by (rewrite HkA; exact CM).
    apply (ge_pro_free PP p 0 0 (blk_addr k) (gz_err g) SPw lo m F fc ra gp (wz RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4
             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 P0 ltac:(lia) ltac:(lia) ER Hne HMI HSTK ltac:(lia)
             ltac:(left; lia) CM0 CE).
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    apply ge_jal_free. apply evt_done. unfold PP.
    assert (USP : bv_unsigned (wz (SPw + -48)) = SPw - 48)
      by (rewrite unsigned_lit by (clear - SPHI LOSP HATL AL HD; lia); clear; lia).
    assert (AGM1 : forall x : word, ~ (SPw + -48 <= bv_unsigned x < SPw) -> m1 x = m x).
    { intros x Hx. apply MU1. cbn [outside]. split; [exact Hx| exact I]. }
    eapply implM_mono.
    { apply (HFREE (wz GZE_3c) (wz (SPw + -48)) gp (wz RMallocRep.RATP) t0 t1 t2 (wz 0) (wz p) (wz (blk_addr k)) (wz 0)
               (wz (gz_err g)) (wz (-4)) a4 a5 a6 a7 (wz 0) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st
               (LB ++ LBL) (blk_id k) (blk_addr k) (blk_size k) lo B
               (wz (DslZlibS.zt_errno (DState.d_t d)))).
      - eapply (GzCallConcP.gzc_rheap_frame st (LB ++ LBL) m m1 HR WM1). intros x Hx. apply AGM1.
        clear - Hx HATL LOSP HD; lia.
      - destruct k as [[pid A] n]. exact HkLB.
      - eapply (GzCallConcP.gzc_rauxv_frame m m1 B HAUX WM1). intros x [Hx|Hx]; apply AGM1; clear - Hx HATL LOSP HD HSPB; lia.
      - rewrite USP. lia.
      - rewrite USP. replace (SPw - 48) with (SPw + -48) by lia. exact ST1.
      - exact HATL.
      - rewrite USP. unfold RMalloc_iface.RFREE_STACK in *. lia.
      - eapply rw_cells_transport; [exact HERR| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add].
        znat. split; [lia| exact I].
      - exact MI1.
      - reflexivity.
      - reflexivity. }
    intros [] s1' ms1 [HPOST HBRK'].
    destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                       & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RH3).
    subst ms1. rewrite USP in ST3.
    assert (AG : DrvAgree.magree psegsS (RMalloc_iface.rclient_addr (lb_remove (blk_id k) (LB ++ LBL)) (SPw - 48)) m1 m3)
      by (rewrite <- USP; exact PRES).
    assert (HkS' : In kS (lb_remove (blk_id k) (LB ++ LBL))) by (apply ge_In_lb_remove_keep; [exact HK0| exact Hid]).
    assert (FR3 : rw_cells psegsS m3 (SPw + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply DrvAgree.rw_cells_magree; [exact AG| exact FR1|]. cbn [cells_size csize Nat.add]. znat.
      intros a Ha. left. lia. }
    assert (CM1 : rw_cells psegsS m1 (p + 128) [C8 (wz (blk_addr k))]).
    { eapply rw_cells_transport; [exact CM0| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
      split; [lia| exact I]. }
    assert (CE1 : rw_cells psegsS m1 (p + 120) [C4 (wz (gz_err g))]).
    { eapply rw_cells_transport; [exact CE| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize c4 Nat.add]. znat.
      split; [lia| exact I]. }
    assert (CM3 : rw_cells psegsS m3 (p + 128) [C8 (wz (blk_addr k))]).
    { eapply DrvAgree.rw_cells_magree; [exact AG| exact CM1|]. cbn [cells_size csize Nat.add]. znat.
      intros a Ha. right. right. exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia]. }
    assert (CE3 : rw_cells psegsS m3 (p + 120) [C4 (wz (gz_err g))]).
    { eapply DrvAgree.rw_cells_magree; [exact AG| exact CE1|]. cbn [cells_size csize Nat.add]. znat.
      intros a Ha. right. right. exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia]. }
    rewrite ge_ret_3c.
    match goal with |- evt _ ?P _ => set (QQ := P) end.
    apply (ge_walk_B_post QQ p 0 0 SPw lo j m3 F fc (wz (gz_err g)) (wz (blk_addr k)) ra s0 s1 s2 s3 gp
             (wz RMallocRep.RATP) u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
             P0 ltac:(lia) ltac:(lia) (or_intror eq_refl) MI3 ltac:(replace (SPw + -48) with (SPw - 48) by lia; exact ST3)
             ltac:(lia) ltac:(left; lia) FR3 CM3 CE3).
    intros m' z10 z11 MU WM MI' ST' CE' CM'.
    apply evt_done. unfold QQ, GzCloseCalleeS.callee_post. cbv beta iota.
    exists u0, u1, u2, z10, z11, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, F, fc, m',
      (LibBlkMap.lrem b (DState.d_blocks d) LBL).
    split; [rewrite Esp; reflexivity|].
    rewrite (ge_dexit_eq d b).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR) as NDI2. rewrite map_app in NDI2.
    assert (NDL : List.NoDup (map blk_id LBL)) by exact (NoDup_app_remove_l _ _ NDI2).
    assert (NIB : ~ In (blk_id k) (map blk_id LB)).
    { intros Hin. assert (Hpl : In (blk_id k) (map blk_id LBL)) by (apply in_map; exact HkL).
      clear - NDI2 Hin Hpl. induction LB as [|k' LB IH]; [destruct Hin|]. cbn [map app] in NDI2, Hin.
      apply NoDup_cons_iff in NDI2. destruct NDI2 as [NI ND'].
      destruct Hin as [E|Hin]; [apply NI; rewrite E; apply in_or_app; right; exact Hpl| exact (IH ND' Hin)]. }
    assert (ELBL : LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove (blk_id k) LBL)
      by exact (ge_lrem_lb_remove b _ LBL k HL0 NDL Hk).
    assert (ELB : LB ++ LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove (blk_id k) (LB ++ LBL)).
    { rewrite ELBL. symmetry. exact (ge_lb_remove_app_l (blk_id k) LB LBL NIB). }
    assert (INB3 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (lb_remove (blk_id k) (LB ++ LBL)) a).
    { intros a Ha. exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia]. }
    assert (AGt : forall x : word, ~ (p + 120 <= bv_unsigned x < p + 124) -> ~ (p + 128 <= bv_unsigned x < p + 136) ->
                  m' x = m3 x).
    { intros x H1 H2. apply MU. cbn [outside]. split; [exact H1| split; [exact H2| exact I]]. }
    split.
    {  
      unfold GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM (HBRK' HBRK))|]].
      2: { cbn [DState.d_blocks DState.sd_blocks DState.d_alloc_n].
           pose proof (GzRunFacts.blocks_ids_remove _ _ b HIDS) as HI'. exact (conj (proj2 HI') HI'). }
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { eapply (GzCallConcP.gzc_rauxv_hstore s1' (lb_remove (blk_id k) (LB ++ LBL)) m3 m' B AUX3 RH3 WM).
        intros x [(Hx & Hn)|Hx]; apply AGt; intros Hw.
        all: first [apply Hn, INB3; clear - Hw; lia| clear - Hx Hw HSPB PB HATL LOSP HD; lia]. }
      split.
      { rewrite ELB. eapply (GzCallConcP.gzc_rheap_hstore s1' _ m3 m' RH3 WM).
        intros x Hx Hn. apply AGt; intros Hw; apply Hn, INB3; lia. }
      split; [exact (LibBlkMap.lbl_rel_rem b _ LBL HL0)|].
      split.
      { apply (PSpPres.rpres_trans _ _ _ m m1 m'); [| apply (PSpPres.rpres_trans _ _ _ m1 m3 m')].
        - eapply (GzCallConcP.gzc_rpres_x (LB ++ LBL) lo SPw _ m m1 HATL _ WM1).
          Unshelve. 2: { intros k' Hk'. exact (proj2 (proj2 (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k' HR Hk'))). }
          intros x Hlo _. apply AGM1. clear - Hlo LOSP HD; lia.
        - unfold PSpPres.rpres. intros a Ha Hcl Hx. apply AG; [exact Ha|].
          destruct Hcl as [Hc1|[Hc1|(kb & Hkb & Hr)]]; [left; lia| right; left; exact Hc1|].
          right. right. exists kb. split; [|exact Hr]. apply ge_In_lb_remove_keep; [exact Hkb|].
          intros E. apply Hx. left. right. right. exists b. split; [exact HF|].
          assert (Ek : kb = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kb k NDI Hkb HkLB); exact E).
          subst kb. exists b, k. split; [left; reflexivity|]. split; [exact Hk| exact Hr].
        - eapply (GzCallConcP.gzc_rpres_x (LB ++ LBL) lo SPw _ m3 m' HATL _ WM).
          Unshelve. 2: { intros k' Hk'. exact (proj2 (proj2 (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k' HR Hk'))). }
          intros x Hlo Hn. apply AGt; intros Hw; apply Hn; left; unfold GzOpenS.gz_error_x; lia. }
      split.
      { cbn [DState.d_t DState.sd_blocks].
        eapply SysCellsP.sys_cells_magree; [apply (DrvAgree.magree_of_munch _ _ _ _ MU WM)| |].
        2: { eapply SysCellsP.sys_cells_magree; [exact AG| |].
             2: { eapply SysCellsP.sys_cells_magree; [apply (DrvAgree.magree_of_munch _ _ _ _ MU1 WM1)| | exact HSYS].
                  intros a Ha. cbn [outside]. split; [clear - Ha HSEP2 HD; lia| exact I]. }
             intros a Ha. right. left.
             split; [clear - Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; lia|].
             unfold RMalloc_iface.ralloc_static.
             try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
             try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
             clear - Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; lia. }
        intros a Ha. cbn [outside].
        assert (NX : ~ (p <= a < p + 248)).
        { intros Hw. apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a Hw)). left. exact Ha. }
        split; [lia| split; [lia| exact I]]. }
      split.
      { cbn [DState.d_t DState.sd_blocks].
        eapply rw_cells_transport; [exact ERR3| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
        split; [|split; [|exact I]].
        - apply ge_apart; [lia| lia|]. intros a Ha1' Ha2'.
          apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a ltac:(lia))). right. left. exact Ha1'.
        - apply ge_apart; [lia| lia|]. intros a Ha1' Ha2'.
          apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a ltac:(lia))). right. left. exact Ha1'. }
      split.
      { assert (SCH1 : SchedRepS.sched_repS m1 d).
        { eapply (GzCallConcP.gzc_sched_frame m m1 d HSCH WM1). intros x Hx.
          pose proof (GzCallConcP.gzc_sched_below _ Hx) as SB. apply AGM1. clear - SB HATL LOSP HD; lia. }
        assert (SCH3 : SchedRepS.sched_repS m3 d).
        { eapply SchedRepS.sched_repS_magree; [exact AG| | exact SCH1]. intros a Ha. right. left.
          unfold SchedRepS.sched_fpS in Ha. try unfold DPSImg.PAEF_BLOCK in Ha. try unfold DPSImg.PAEF_EXT in Ha.
          split; [clear - Ha; lia|]. unfold RMalloc_iface.ralloc_static.
          try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
          try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
          clear - Ha; lia. }
        assert (SCHt : SchedRepS.sched_repS m' d).
        { eapply (GzCallConcP.gzc_sched_frame m3 m' d SCH3 WM). intros x Hx. apply AGt; intros Hw;
            apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m (bv_unsigned x) HR (INB (bv_unsigned x) ltac:(lia)));
            right; right; exact Hx. }
        exact (GzCallConcP.gzc_sched_dstate m' d _ SCHt eq_refl eq_refl eq_refl). }
      intros k1 Hk1. destruct (bptr_eqb (blk_id k1) (blk_id k)) eqn:E.
      - apply ge_bptr_eqb_true in E. right.
        assert (Ek : k1 = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 k NDL Hk1 HkL); exact E).
        subst k1. intros a Ha. right. right. exists b. split; [exact HF|]. exists b, k.
        split; [left; reflexivity|]. split; [exact Hk| exact Ha].
      - left. rewrite ELBL. apply ge_In_lb_remove_keep; [exact Hk1|].
        intros E'. rewrite E' in E. assert (R : bptr_eqb (blk_id k) (blk_id k) = true) by (apply ge_bptr_eqb_true; reflexivity).
        congruence. }
    split.
    { unfold GzCloseCalleeS.freed_post, GzCloseCalleeS.msg_frees. rewrite HF.
      split; [reflexivity|].
      split.
      { intros x. cbn [DState.d_blocks DState.sd_blocks existsb]. rewrite orb_false_r. exact (ge_lookup_remove b x _ HND). }
      split.
      { intros k1 Hk1 Hn. rewrite ELBL. apply ge_In_lb_remove_keep; [exact Hk1|]. intros E.
        assert (Ek : k1 = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 k NDL Hk1 HkL); exact E).
        subst k1. exact (Hn b (or_introl eq_refl) Hk). }
      intros x k1 Hx Hk1. cbn [DState.d_blocks DState.sd_blocks].
      rewrite (LibBlkMap.bmap_rem b _ LBL x HND); [exact Hk1| intros E; apply Hx; left; symmetry; exact E| exact HL0]. }
    split; [exact CE'| exact CM'].
  Qed.

   
   
   
  Lemma gzerr_m_B : forall g err msg, (err = Z_MEM_ERROR \/ msg = None) ->
    gz_error_m g err msg None = gz_set_msg GzNoMsg (gz_set_err err g).
  Proof.
    intros g err msg Hc. unfold gz_error_m. destruct msg as [s|]; [|reflexivity].
    destruct Hc as [E|E]; [|discriminate]. subst err. rewrite Z.eqb_refl. reflexivity.
  Qed.

  Lemma gzerr_caseB :
    forall (D : Z), 48 + RMalloc_iface.RFREE_STACK <= D ->
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : gzst)
           (err : Z) (msg : option (list Z)) (lo B : Z) (b : N) (sm : list Z),
      gz_msg g = GzMsg b sm -> (err = Z_MEM_ERROR \/ msg = None) -> (msg = None -> bv_unsigned a2 = 0) ->
      bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
      gzrep psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m (L0 d LBL) p g ->
      gz_in_heap (L0 d LBL) g LBL ->
      GzCallP.gz_call_pre psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP LibBlkMap.lbl_rel
        (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) RMallocTree.rauxv_ok RMallocRep.RATP ArmStmtS.prelro_cells0
        D GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
      implM psegsS (GzOpenS.gz_error_z g err msg d) st
        (GzOpenS.gz_error_postC psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres LibBlkMap.lbl_rel
           (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok LibBlkMap.bmap
           GzRepsC.gz_defrepC GzRepsC.gz_infrepC ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc LB LBL lo B p g
           (L0 d LBL) m d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
  Proof.
    intros D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g err msg lo B b sm Em Hc Hq Ha0 Ha1 Herr Hrep Hheap Hpre.
    unfold RMalloc_iface.RFREE_STACK in HD.
    pose proof Hrep as Hrep0.
    destruct Hrep0 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & HS & Hcl & L1 & L2 & L3 & L4 & HRG & Hrest & Hbf & Hmd & Hap).
    pose proof Hrest as (Hpb & Hpc & Hmsgok & Hbuf & Hstok).
    unfold msg_ok in Hmsgok. rewrite Em in Hmsgok. destruct Hmsgok as (Hne & (k & Hk & HkA & HkN) & Hmc).
    clear Hpb Hpc Hbuf Hstok Hmc HkN.
     
    assert (PK : ge_pack ((gz_bufs g = false -> gz_in g = None /\ gz_out g = None)
                          /\ (gz_mode g = GZ_READ \/ gz_mode g = GZ_WRITE)
                          /\ length pad1 = 4%nat /\ length zr1 = 12%nat /\ length zr2 = 76%nat))
      by exact (conj Hbf (conj Hmd (conj L1 (conj L3 L4)))).
    clear Hbf Hmd L1 L3 L4.
    assert (HF : gz_msg_freed g = Some b).
    { unfold gz_msg_freed. rewrite Em. destruct (Z.eqb_spec (gz_err g) Z_MEM_ERROR); [contradiction| reflexivity]. }
    pose proof Hheap as (HNDB & HIN & HINJ).
    destruct HS as (kS & HL1 & HA1 & HN1).
    destruct (HIN (gz_self g) ltac:(cbn [gz_blks app]; left; reflexivity)) as (k1' & HL2 & HkS).
    rewrite HL1 in HL2. injection HL2 as <-.
    assert (Hbo : In b (gz_owned g)) by exact (in_owned_msg g b sm Em).
    pose proof (Hap b k Hbo Hk) as HAPk.
    destruct (gz_cells_parts m p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hcl)
      as (_ & CE & _ & CM & _).
    ge_hide Hrep. ge_hide Hheap. ge_hide Hrest. ge_hide Hcl. ge_hide HIN. ge_hide HINJ. ge_hide HNDB. ge_hide Hap.
    ge_hide L2.
    pose proof Hpre as Hpre0.
    unfold GzCallP.gz_call_pre, GzCallP.gz_dpre, GzCallP.gz_xpre in Hpre.
    destruct Hpre as ((HR & HL0 & HND & HAUX & HSPB & (HSYS & HSTK & HLOD & HMI & HSEP2 & HTP) & (HERR & HSEP1 & HSEP3)
                       & HSCH & HATL & HBRK) & (HTPR & HSP16 & HRA & HFRM & HB47 & HPRE & HLOC & _ & _ & _ & _ & HIDS)).
    subst tp.
    pose proof (LibBlkMapKeep.bmap_lookup _ _ _ _ HL0 Hk) as Hlk.
    apply (gzerr_B_implM g err msg d st _ _ b (blk_id k) (blk_size k) HF Hc Hlk).
    rewrite (gzerr_m_B g err msg Hc).
    pose proof (LibBlkMap.bmap_In _ _ _ _ Hk) as HkL.
    assert (HK0 : In kS (LB ++ LBL)) by (apply in_or_app; right; exact HkS).
    assert (HkLB : In k (LB ++ LBL)) by (apply in_or_app; right; exact HkL).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m kS HR HK0) as (B0 & B1 & B2).
    destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k HR HkLB) as (K0 & K1 & K2).
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m kS HR HK0) as BP.
    pose proof (GzCallConcP.gzc_rheap_pos st (LB ++ LBL) m k HR HkLB) as KP.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (P0 : 0 < p) by lia. assert (PB : p + 248 <= ATOP) by lia.
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR) as NDI.
    assert (Hid : blk_id kS <> blk_id k).
    { intros E. assert (Ek : kS = k)
        by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kS k NDI HK0 HkLB); exact E).
      subst kS. lia. }
    assert (Hbs : b <> gz_self g).
    { intros E. rewrite E in Hk. rewrite HL1 in Hk. injection Hk as <-. exact (Hid eq_refl). }
    assert (INB : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (LB ++ LBL) a).
    { intros a Ha. exists kS. split; [exact HK0| lia]. }
    set (q := bv_unsigned a2).
    assert (ER : -2^31 <= err < 2^31) by (unfold gz_s32 in Herr; lia).
    assert (EQ : err = -4 \/ q = 0).
    { destruct Hc as [E|E]; [left; rewrite E; reflexivity| right; exact (Hq E)]. }
    set (SPw := bv_unsigned sp).
    assert (SPHI : SPw <= 2^47) by (unfold SPw; lia).
    assert (LOSP : lo <= SPw - D) by (unfold SPw; lia).
    assert (Esp : wz SPw = sp) by (unfold SPw; apply Z_to_bv_bv_unsigned).
    assert (Ea0 : wz p = a0) by (rewrite <- Ha0; apply Z_to_bv_bv_unsigned).
    assert (Ea1 : wz err = a1) by (rewrite <- Ha1; apply ge_wz_signed).
    assert (Ea2 : wz q = a2) by (unfold q; apply Z_to_bv_bv_unsigned).
    rewrite <- Ea0, <- Ea1, <- Ea2.
    refine (implM_evt psegsS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    match goal with |- evt _ ?P _ => set (PP := P) end.
    rewrite <- Esp at 1.
    assert (CM0 : rw_cells psegsS m (p + 128) [C8 (wz (blk_addr k))]) by (rewrite HkA; exact CM).
    assert (PB64 : p + 248 <= 2^64) by (clear - PB AH; lia).
    assert (KR : 0 < blk_addr k < 2^64) by (clear - KP K1 K2 AH; lia).
    assert (ERg : gz_s32 (gz_err g)) by (clear - HRG; unfold gz_ranges in HRG; tauto).
    unfold gz_s32 in ERg.
    assert (LO48 : lo <= SPw - 48) by (clear - LOSP HD; lia).
    assert (SEP : p + 248 <= lo \/ SPw <= p) by (left; clear - PB HATL; lia).
    assert (SEP1 : p + 248 <= SPw - 48 \/ SPw <= p) by (left; clear - PB HATL LO48; lia).
    apply (ge_pro_free PP p err q (blk_addr k) (gz_err g) SPw lo m F fc ra gp (wz RMallocRep.RATP) t0 t1 t2 s0 s1 a3 a4
             a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 P0 PB64 KR ERg Hne HMI HSTK LO48 SEP1 CM0 CE).
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    apply ge_jal_free. apply evt_done. unfold PP.
    assert (USP : bv_unsigned (wz (SPw + -48)) = SPw - 48)
      by (rewrite unsigned_lit by (clear - SPHI LOSP HATL AL HD; lia); clear; lia).
    assert (AGM1 : forall x : word, ~ (SPw + -48 <= bv_unsigned x < SPw) -> m1 x = m x).
    { intros x Hx. apply MU1. cbn [outside]. split; [exact Hx| exact I]. }
    eapply implM_mono.
    { apply (HFREE (wz GZE_3c) (wz (SPw + -48)) gp (wz RMallocRep.RATP) t0 t1 t2 (wz q) (wz p) (wz (blk_addr k)) (wz err)
               (wz (gz_err g)) (wz (-4)) a4 a5 a6 a7 (wz err) s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m1 st
               (LB ++ LBL) (blk_id k) (blk_addr k) (blk_size k) lo B
               (wz (DslZlibS.zt_errno (DState.d_t d)))).
      - eapply (GzCallConcP.gzc_rheap_frame st (LB ++ LBL) m m1 HR WM1). intros x Hx. apply AGM1.
        clear - Hx HATL LOSP HD; lia.
      - destruct k as [[pid A] n]. exact HkLB.
      - eapply (GzCallConcP.gzc_rauxv_frame m m1 B HAUX WM1). intros x [Hx|Hx]; apply AGM1; clear - Hx HATL LOSP HD HSPB; lia.
      - rewrite USP. clear - HSPB; lia.
      - rewrite USP. replace (SPw - 48) with (SPw + -48) by (clear; lia). exact ST1.
      - exact HATL.
      - rewrite USP. unfold RMalloc_iface.RFREE_STACK. clear - LOSP HD; lia.
      - eapply rw_cells_transport; [exact HERR| exact MU1| exact WM1|]. cbn [disjoint_from cells_size csize Nat.add].
        znat. split; [clear - HSEP1 HD; lia| exact I].
      - exact MI1.
      - reflexivity.
      - reflexivity. }
    intros [] s1' ms1 [HPOST HBRK'].
    destruct HPOST as (u0 & u1 & u2 & ua0 & ua1 & ua2 & ua3 & ua4 & ua5 & ua6 & ua7 & u3 & u4 & u5 & u6 & m3 & Ems
                       & MI3 & ST3 & ERR3 & AUX3 & PRES & FA & SO & RH3).
    subst ms1. rewrite USP in ST3.
    assert (AG : DrvAgree.magree psegsS (RMalloc_iface.rclient_addr (lb_remove (blk_id k) (LB ++ LBL)) (SPw - 48)) m1 m3)
      by (rewrite <- USP; exact PRES).
    assert (HkS' : In kS (lb_remove (blk_id k) (LB ++ LBL))) by (apply ge_In_lb_remove_keep; [exact HK0| exact Hid]).
    assert (FR3 : rw_cells psegsS m3 (SPw + -48) [CB 8 j; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { eapply DrvAgree.rw_cells_magree; [exact AG| exact FR1|]. cbn [cells_size csize Nat.add]. znat.
      intros a Ha. left. lia. }
    assert (Hc1 : rw_cells psegsS m1 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply rw_cells_transport; [exact Hcl| exact MU1| exact WM1|].
      pose proof (rw_cells_bound psegsS _ _ _ Hcl) as [_ Bc]. cbn [gz_cells cells_size csize c4 c8] in Bc |- *.
      cbn [disjoint_from]. split; [lia| exact I]. }
    assert (Hc3 : rw_cells psegsS m3 p (gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2)).
    { eapply DrvAgree.rw_cells_magree; [exact AG| exact Hc1|]. cbn [gz_cells cells_size csize c4 c8].
      intros a Ha. right. right. exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia]. }
    destruct (gz_cells_parts m3 p g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hc3)
      as (_ & CE3 & _ & CM3 & _).
    ge_hide Hc1. ge_hide Hc3.
    rewrite <- HkA in CM3.
    rewrite ge_ret_3c.
    match goal with |- evt _ ?P _ => set (QQ := P) end.
    assert (ST3' : stk psegsS m3 lo (SPw + -48)) by (replace (SPw + -48) with (SPw - 48) by (clear; lia); exact ST3).
    apply (ge_walk_B_post QQ p err q SPw lo j m3 F fc (wz (gz_err g)) (wz (blk_addr k)) ra s0 s1 s2 s3 gp
             (wz RMallocRep.RATP) u0 u1 u2 ua0 ua1 ua2 ua3 ua4 ua5 ua6 ua7 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6
             P0 PB64 ER EQ MI3 ST3' LO48 SEP FR3 CM3 CE3).
    intros m' z10 z11 MU WM MI' ST' CE' CM'.
    apply evt_done. unfold QQ, GzOpenS.gz_error_postC. cbv beta.
     
    split; [| cbn [snd]; rewrite (ge_dexit_eq d b); intros x e Hx Hnx;
              cbn [DState.d_blocks DState.sd_blocks]; rewrite (ge_lookup_remove b x _ HND);
              destruct (N.eqb_spec x b) as [Exb|Exb]; [subst x; exfalso; exact (Hnx HF)| exact Hx]].
    unfold GzOpenS.gz_error_post. cbv beta iota.
    exists u0, u1, u2, z10, z11, ua2, ua3, ua4, ua5, ua6, ua7, u3, u4, u5, u6, m',
      (LibBlkMap.lrem b (DState.d_blocks d) LBL).
    split; [rewrite Esp; reflexivity|].
    rewrite (ge_dexit_eq d b).
    pose proof (RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HR) as NDI2. rewrite map_app in NDI2.
    assert (NDL : List.NoDup (map blk_id LBL)) by exact (NoDup_app_remove_l _ _ NDI2).
    assert (NIB : ~ In (blk_id k) (map blk_id LB)).
    { intros Hin. assert (Hpl : In (blk_id k) (map blk_id LBL)) by (apply in_map; exact HkL).
      clear - NDI2 Hin Hpl. induction LB as [|k' LB IH]; [destruct Hin|]. cbn [map app] in NDI2, Hin.
      apply NoDup_cons_iff in NDI2. destruct NDI2 as [NI ND'].
      destruct Hin as [E|Hin]; [apply NI; rewrite E; apply in_or_app; right; exact Hpl| exact (IH ND' Hin)]. }
    assert (ELBL : LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove (blk_id k) LBL)
      by exact (ge_lrem_lb_remove b _ LBL k HL0 NDL Hk).
    assert (ELB : LB ++ LibBlkMap.lrem b (DState.d_blocks d) LBL = lb_remove (blk_id k) (LB ++ LBL)).
    { rewrite ELBL. symmetry. exact (ge_lb_remove_app_l (blk_id k) LB LBL NIB). }
    assert (INB3 : forall a, p <= a < p + 248 -> GzCallP.gz_in_blks (lb_remove (blk_id k) (LB ++ LBL)) a).
    { intros a Ha. exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia]. }
    assert (AGt : forall x : word, ~ (p + 120 <= bv_unsigned x < p + 124) -> ~ (p + 128 <= bv_unsigned x < p + 136) ->
                  m' x = m3 x).
    { intros x H1 H2. apply MU. cbn [outside]. split; [exact H1| split; [exact H2| exact I]]. }
    split.
    {  
      unfold GzOpenS.cpost, GzCallP.gz_call_post, GzCallP.gz_dpost, GzCallP.gz_xpost.
      split; [| split; [exact (conj HFRM (HBRK' HBRK))|]].
      2: { cbn [DState.d_blocks DState.sd_blocks DState.d_alloc_n].
           pose proof (GzRunFacts.blocks_ids_remove _ _ b HIDS) as HI'. exact (conj (proj2 HI') HI'). }
      split; [exact MI'|]. split; [exact ST'|].
      split.
      { eapply (GzCallConcP.gzc_rauxv_hstore s1' (lb_remove (blk_id k) (LB ++ LBL)) m3 m' B AUX3 RH3 WM).
        intros x [(Hx & Hn)|Hx]; apply AGt; intros Hw.
        all: first [apply Hn, INB3; clear - Hw; lia| clear - Hx Hw HSPB PB HATL LOSP HD; lia]. }
      split.
      { rewrite ELB. eapply (GzCallConcP.gzc_rheap_hstore s1' _ m3 m' RH3 WM).
        intros x Hx Hn. apply AGt; intros Hw; apply Hn, INB3; lia. }
      split; [exact (LibBlkMap.lbl_rel_rem b _ LBL HL0)|].
      split.
      { apply (PSpPres.rpres_trans _ _ _ m m1 m'); [| apply (PSpPres.rpres_trans _ _ _ m1 m3 m')].
        - eapply (GzCallConcP.gzc_rpres_x (LB ++ LBL) lo SPw _ m m1 HATL _ WM1).
          Unshelve. 2: { intros k' Hk'. exact (proj2 (proj2 (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k' HR Hk'))). }
          intros x Hlo _. apply AGM1. clear - Hlo LOSP HD; lia.
        - unfold PSpPres.rpres. intros a Ha Hcl2 Hx. apply AG; [exact Ha|].
          destruct Hcl2 as [Hc1'|[Hc1'|(kb & Hkb & Hr)]]; [left; clear - Hc1'; lia| right; left; exact Hc1'|].
          right. right. exists kb. split; [|exact Hr]. apply ge_In_lb_remove_keep; [exact Hkb|].
          intros E. apply Hx. left. right. right. exists b. split; [exact HF|].
          assert (Ek : kb = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id (LB ++ LBL) kb k NDI Hkb HkLB); exact E).
          subst kb. exists b, k. split; [left; reflexivity|]. split; [exact Hk| exact Hr].
        - eapply (GzCallConcP.gzc_rpres_x (LB ++ LBL) lo SPw _ m3 m' HATL _ WM).
          Unshelve. 2: { intros k' Hk'. exact (proj2 (proj2 (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m k' HR Hk'))). }
          intros x Hlo Hn. apply AGt; intros Hw; apply Hn; left; unfold GzOpenS.gz_error_x; lia. }
      split.
      { cbn [DState.d_t DState.sd_blocks].
        eapply SysCellsP.sys_cells_magree; [apply (DrvAgree.magree_of_munch _ _ _ _ MU WM)| |].
        2: { eapply SysCellsP.sys_cells_magree; [exact AG| |].
             2: { eapply SysCellsP.sys_cells_magree; [apply (DrvAgree.magree_of_munch _ _ _ _ MU1 WM1)| | exact HSYS].
                  intros a Ha. cbn [outside]. split; [clear - Ha HSEP2 HD; lia| exact I]. }
             intros a Ha. right. left.
             split; [clear - Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; lia|].
             unfold RMalloc_iface.ralloc_static.
             try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
             try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
             clear - Ha; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha; lia. }
        intros a Ha. cbn [outside].
        assert (NX : ~ (p <= a < p + 248)).
        { intros Hw. apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a Hw)). left. exact Ha. }
        split; [lia| split; [lia| exact I]]. }
      split.
      { cbn [DState.d_t DState.sd_blocks].
        eapply rw_cells_transport; [exact ERR3| exact MU| exact WM|]. cbn [disjoint_from cells_size csize Nat.add]. znat.
        split; [|split; [|exact I]].
        - apply ge_apart; [lia| lia|]. intros a Ha1' Ha2'.
          apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a ltac:(lia))). right. left. exact Ha1'.
        - apply ge_apart; [lia| lia|]. intros a Ha1' Ha2'.
          apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m a HR (INB a ltac:(lia))). right. left. exact Ha1'. }
      split.
      { assert (SCH1 : SchedRepS.sched_repS m1 d).
        { eapply (GzCallConcP.gzc_sched_frame m m1 d HSCH WM1). intros x Hx.
          pose proof (GzCallConcP.gzc_sched_below _ Hx) as SB. apply AGM1. clear - SB HATL LOSP HD; lia. }
        assert (SCH3 : SchedRepS.sched_repS m3 d).
        { eapply SchedRepS.sched_repS_magree; [exact AG| | exact SCH1]. intros a Ha. right. left.
          unfold SchedRepS.sched_fpS in Ha. try unfold DPSImg.PAEF_BLOCK in Ha. try unfold DPSImg.PAEF_EXT in Ha.
          split; [clear - Ha; lia|]. unfold RMalloc_iface.ralloc_static.
          try unfold RMallocRep.RLIBC; try unfold RMallocRep.RCTX; try unfold RMallocRep.RERRNO;
          try unfold RMallocRep.RSSP_GUARD; try unfold RMallocRep.RGOT_SSP.
          clear - Ha; lia. }
        assert (SCHt : SchedRepS.sched_repS m' d).
        { eapply (GzCallConcP.gzc_sched_frame m3 m' d SCH3 WM). intros x Hx. apply AGt; intros Hw;
            apply (GzCallConcP.gzc_heap_apart_xsys st (LB ++ LBL) m (bv_unsigned x) HR (INB (bv_unsigned x) ltac:(lia)));
            right; right; exact Hx. }
        exact (GzCallConcP.gzc_sched_dstate m' d _ SCHt eq_refl eq_refl eq_refl). }
      intros k1 Hk1. destruct (bptr_eqb (blk_id k1) (blk_id k)) eqn:E.
      - apply ge_bptr_eqb_true in E. right.
        assert (Ek : k1 = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 k NDL Hk1 HkL); exact E).
        subst k1. intros a Ha. right. right. exists b. split; [exact HF|]. exists b, k.
        split; [left; reflexivity|]. split; [exact Hk| exact Ha].
      - left. rewrite ELBL. apply ge_In_lb_remove_keep; [exact Hk1|].
        intros E'. rewrite E' in E. assert (R : bptr_eqb (blk_id k) (blk_id k) = true) by (apply ge_bptr_eqb_true; reflexivity).
        congruence. }
    split.
    {  
      intros x e Hx. cbn [DState.d_blocks DState.sd_blocks]. rewrite (ge_lookup_remove b x _ HND).
      destruct (N.eqb_spec x b) as [Exb|Exb]; [|left; exact Hx].
      subst x. rewrite Hlk in Hx. injection Hx as <-. right. intros k1 Hk1 E1 a Ha.
      assert (Ek : k1 = k) by (apply (LibBlkMapKeep.NoDup_map_eq_in _ blk_id LBL k1 k NDL Hk1 HkL); exact E1).
      subst k1. right. right. exists b. split; [exact HF|]. exists b, k. split; [left; reflexivity|].
      split; [exact Hk| exact Ha]. }
    split.
    {  
      intros x e k1 Hx Hx' Hk1. cbn [DState.d_blocks DState.sd_blocks] in Hx'. rewrite (ge_lookup_remove b x _ HND) in Hx'.
      destruct (N.eqb_spec x b) as [Exb|Exb]; [discriminate|].
      assert (Hk1' : LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL) x
                     = Some k1) by (rewrite (LibBlkMap.bmap_rem b _ LBL x HND Exb HL0); exact Hk1).
      exact (LibBlkMap.bmap_In _ _ _ _ Hk1'). }
    split.
    {  
      assert (HNO : ~ In b (gz_owned (gz_set_msg GzNoMsg (gz_set_err err g)))).
      { intros Ho. apply NoDup_ListNoDup in HNDB. unfold gz_owned, gz_blks in Ho, HNDB. rewrite Em in HNDB.
        cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm tl app] in Ho, HNDB.
        rewrite app_assoc in Ho, HNDB. exact (nodup_drop_mid _ _ _ _ _ HNDB Ho). }
      apply (GzStateRebuildC.gzrepC_rebuild_drop m m' (L0 d LBL)
               (LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL))
               p g (gz_set_msg GzNoMsg (gz_set_err err g)) pa 0 ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 Hrep).
      - unfold GzStateRebuildP.gz_same_blocks. cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_path gz_in gz_out gz_strm gz_msg].
        repeat split; right; reflexivity.
      - intros b0 Hb0. apply LibBlkMap.bmap_rem; [exact HND| | exact HL0].
        destruct Hb0 as [->|Hb0]; [intros E; apply Hbs; symmetry; exact E| intros E; subst b0; exact (HNO Hb0)].
      - destruct Hrest as (Hpb' & Hpc' & _ & Hbuf' & Hst').
        exact (conj Hpb' (conj Hpc' (conj eq_refl (conj Hbuf' Hst')))).
      - clear - HRG Herr. revert HRG Herr. unfold gz_ranges, gz_bytes_ok. cbn -[gz_u32 gz_s32 gz_s64 gz_posbound]. tauto.
      - exact (proj1 PK).
      - exact (proj1 (proj2 PK)).
      - exact (proj1 (proj2 (proj2 PK))).
      - exact L2.
      - exact (proj1 (proj2 (proj2 (proj2 PK)))).
      - exact (proj2 (proj2 (proj2 (proj2 PK)))).
      - intros a Ha Hw.
        assert (HIB : GzCallP.gz_in_blks (lb_remove (blk_id k) (LB ++ LBL)) a).
        { destruct Ha as [Ha|(b' & kb & Hb' & Hkb & Hr)].
          - exists kS. split; [exact HkS'| clear - Ha HA1 HN1; lia].
          - exists kb. split; [| exact Hr].
            assert (Hb'g : In b' (gz_blks g)).
            { pose proof (GzStateRebuildP.owned_same_blocks g (gz_set_msg GzNoMsg (gz_set_err err g))
                            ltac:(unfold GzStateRebuildP.gz_same_blocks; cbn; repeat split; right; reflexivity) b' Hb') as Hgo.
              change (gz_blks g) with (gz_self g :: gz_owned g). right. exact Hgo. }
            destruct (HIN b' Hb'g) as (k2 & Hk2 & Hk2L). rewrite Hkb in Hk2. injection Hk2 as <-.
            apply ge_In_lb_remove_keep; [apply in_or_app; right; exact Hk2L|].
            intros E. apply HNO. replace b with b'; [exact Hb'|].
            apply (HINJ b' b kb k Hb'g ltac:(change (gz_blks g) with (gz_self g :: gz_owned g); right; exact Hbo) Hkb Hk E). }
        destruct HIB as (kc & Hkc & Hrc).
        destruct (ge_In_lb_remove_inv _ _ _ Hkc) as [Hkc' _].
        destruct (GzCallConcP.gzc_rheap_below st (LB ++ LBL) m kc HR Hkc') as (C0 & C1 & C2).
        assert (AR : 0 <= a < ATOP) by (clear - C0 C1 C2 Hrc; lia).
        assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - AR AH; lia).
        transitivity (m3 (wa a)).
        { apply AGt; rewrite EW; intros H; apply Hw; unfold gz_state_w; clear - H; lia. }
        transitivity (m1 (wa a)).
        { apply (proj1 (AG a ltac:(clear - AR AH; lia) ltac:(right; right; exists kc; split; [exact Hkc| exact Hrc]))). }
        apply AGM1. rewrite EW. clear - AR LOSP HLOD HATL HD; lia.
      - apply (gz_cells_errmsg_patch m3 m' p g err pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 L2 Hc3 WM).
        + intros a Ha. assert (EW : bv_unsigned (wa a) = a) by (apply wa_unsigned; clear - Ha P0 PB AH; lia).
          apply AGt; rewrite EW; clear - Ha; lia.
        + exact CE'.
        + exact CM'. }
     
    assert (HNO : ~ In b (gz_owned (gz_set_msg GzNoMsg (gz_set_err err g)))).
    { intros Ho. pose proof HNDB as ND. apply NoDup_ListNoDup in ND. unfold gz_owned, gz_blks in Ho, ND. rewrite Em in ND.
      cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm tl app] in Ho, ND.
      rewrite app_assoc in Ho, ND. exact (nodup_drop_mid _ _ _ _ _ ND Ho). }
    assert (BS : forall b0, In b0 (gz_blks (gz_set_msg GzNoMsg (gz_set_err err g))) -> In b0 (gz_blks g) /\ b0 <> b).
    { intros b0 Hb0.
      change (gz_blks (gz_set_msg GzNoMsg (gz_set_err err g)))
        with (gz_self (gz_set_msg GzNoMsg (gz_set_err err g)) :: gz_owned (gz_set_msg GzNoMsg (gz_set_err err g))) in Hb0.
      destruct Hb0 as [E|Ho].
      - cbn [gz_set_msg gz_set_err gz_self] in E. subst b0. split; [unfold gz_blks; left; reflexivity|].
        intros E. apply Hbs. symmetry. exact E.
      - split; [|intros E; subst b0; exact (HNO Ho)].
        pose proof (GzStateRebuildP.owned_same_blocks g (gz_set_msg GzNoMsg (gz_set_err err g))
                      ltac:(unfold GzStateRebuildP.gz_same_blocks; cbn; repeat split; right; reflexivity) b0 Ho) as Hgo.
        change (gz_blks g) with (gz_self g :: gz_owned g). right. exact Hgo. }
    unfold gz_in_heap. split; [| split].
    - apply NoDup_ListNoDup. pose proof HNDB as ND. apply NoDup_ListNoDup in ND.
      unfold gz_blks in ND |- *. rewrite Em in ND.
      cbn [gz_set_msg gz_set_err gz_self gz_path_blk gz_in gz_out gz_msg gz_strm app] in ND |- *.
      rewrite app_assoc in ND. rewrite app_assoc. exact (nodup_drop_mid2 _ _ _ _ _ ND).
    - intros b0 Hb0. destruct (BS b0 Hb0) as [Hg Hne'].
      destruct (HIN b0 Hg) as (k3 & Hk3 & Hk3L). exists k3.
      assert (EL : LibBlkMap.bmap (ZHooksD.blk_remove b (DState.d_blocks d)) (LibBlkMap.lrem b (DState.d_blocks d) LBL) b0
                   = Some k3) by (rewrite LibBlkMap.bmap_rem; [exact Hk3| exact HND| exact Hne'| exact HL0]).
      split; [exact EL| exact (LibBlkMap.bmap_In _ _ _ _ EL)].
    - intros b1 b2 k1' k2' Hb1 Hb2 Hk1' Hk2' E.
      destruct (BS b1 Hb1) as [Hg1 Hne1]. destruct (BS b2 Hb2) as [Hg2 Hne2].
      rewrite (LibBlkMap.bmap_rem b _ LBL b1 HND Hne1 HL0) in Hk1'.
      rewrite (LibBlkMap.bmap_rem b _ LBL b2 HND Hne2 HL0) in Hk2'.
      exact (HINJ b1 b2 k1' k2' Hg1 Hg2 Hk1' Hk2' E).
  Qed.

   
   
   
  Theorem gz_error_null_spec_zS_P : forall (D : Z), 48 + RMalloc_iface.RFREE_STACK <= D ->
    @GzCloseCalleeS.gz_error_null_spec_zS_stmt rc psegsS AddrPS.d_fabsent RMalloc_iface.RHEAP PSpPres.rpres
      LibBlkMap.lbl_rel (@SchedRepS.sched_repS DslZlibS.zt DslZlibS.zobj) SchedRepS.sched_fpS RMallocTree.rauxv_ok
      RMallocRep.RATP ArmStmtS.prelro_cells0 LibBlkMap.bmap AddrPS.f_gz_error D (fun p => 0 < p).
  Proof.
    intros D HD. unfold GzCloseCalleeS.gz_error_null_spec_zS_stmt.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p ma g lo B Ha0 Hptr Ha1 Ha2 CE ER CM Hmsgok HkS HAP Hids Hpre.
    destruct (gz_msg g) as [|b sm] eqn:Em.
    - assert (HD' : 48 <= D) by (unfold RMalloc_iface.RFREE_STACK in HD; lia).
      exact (gzerr_null_A D HD' ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m st d LB LBL p ma g lo B Em Ha0 Ha1 Ha2 CE CM Hmsgok HkS Hpre).
    - exact (gzerr_null_B D HD ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4
               t5 t6 F fc m st d LB LBL p ma g lo B b sm Em Ha0 Ha1 Ha2 CE ER CM Hmsgok HkS
               (fun b0 s0 k E => HAP b0 s0 k (eq_trans (eq_sym Em) E)) Hpre).
  Qed.
End CaseB.
