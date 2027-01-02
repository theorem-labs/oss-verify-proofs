(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState DeflateApi2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require GzHeader DeflateGz DeflateHdrpDef DeflInvBk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require SpinePure.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BlkDef BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdRdiBlkDefU ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU Require ZtKeepD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require A4_bk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdRdiDefU ZdRdiStmtU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require blk_params_pm_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites Require Import LibRepDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZdStmtDU ZdStmt2DU P_infpush_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import PA_fr_lib PA_minv PA_supd PA_supdS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require HdNewTU dsethdr_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import LibRepCurDef_r2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import deflateParams_siteOSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Import ListNotations.
Module DSH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites.dsethdr_siteOSU_proof.
Module LBMU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.LibBlkMap.
Module LIDU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.
Module ZD2U := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmt2DU.
Module ZDU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZdStmtDU.
Module RMIU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.
Module ZTIU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.ZtInvU.
Module BPMU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DP.Tr2.Sites.blk_params_pm_r2.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
Lemma params_def_blksU : forall gzh ds zc l st ds' zr,
  DeflateGz.deflateParams_pm gzh ds zc l st = (ds', zr) -> LIDU.def_blks ds' = LIDU.def_blks ds.
Proof.
  intros gzh ds zc l st ds' zr E. pose proof (A4_bk.params_bk _ _ _ _ _ _ _ E) as B.
  unfold DeflInvBk.bk in B. injection B as E1 E2 E3 E4 E5 _ _ _. unfold LIDU.def_blks. rewrite E1, E2, E3, E4, E5. reflexivity.
Qed.

 
Lemma gz_run_dpar_setU : forall (d : DS) (i : N) (z : zstrm) (ds : deflate_state) (n : Z),
  (forall j g0, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) = Some (ZO_gz g0) ->
     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps d) g0) ->
  forall j g0, (j < 16)%N -> h_p (nthN j (d_h (def_slot_set d i z ds n)) h_empty) = Some (ZO_gz g0) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzBoundS.gz_runU (d_steps (def_slot_set d i z ds n)) g0.
Proof.
  intros d i z ds n G j g0 J H. unfold def_slot_set in H |- *. cbn [sd_h d_h d_steps] in H |- *.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BudKeepD.nthN_set_nthN_cases (d_h d) i j
              {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} h_empty) as [E|E];
    rewrite E in H; [cbn in H; discriminate H| exact (G j g0 J H)].
Qed.

 
Lemma ztinv_def_refileU : forall (d : DS) (i : N) z ds z' ds' n,
  ZTIU.ztinv d -> nthN i (d_h d) h_empty = {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} ->
  (N.to_nat i < length (d_h d))%nat ->
  ds_gzhead ds' = ds_gzhead ds -> ZTIU.def_hdr_ok (DState.d_t d) n ds' ->
  ZTIU.ztinv (def_slot_set d i z' ds' n).
Proof.
  intros d i z ds z' ds' n ZT NTH LEN EG DH.
  assert (IN0 : In {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := n |} (d_h d))
    by (rewrite <- NTH, nthN_nth; apply nth_In; exact LEN).
  assert (INV : forall x, In x (d_h (def_slot_set d i z' ds' n)) ->
                  x = {| h_kind := K_DEF; h_p := Some (ZO_def z' ds'); h_n := n |} \/ In x (d_h d)).
  { intros x Hx. unfold def_slot_set in Hx. cbn in Hx. rewrite set_nthN_set_nth in Hx. exact (DSH.In_set_nthS _ _ _ _ Hx). }
  destruct ZT as (Z1 & Z2 & Z3 & Z4 & Z5 & Z6 & Z7 & Z8 & Z9 & Z10 & Z11 & Z12 & Z13).
  unfold ZTIU.ztinv, ZTIU.HDR_IDS_FRESH, ZTIU.IBUF_IDS, ZTIU.DEF_GZHEAD_NUL, ZTIU.INF_HEAD_IDS, ZTIU.IHDR_VIEW,
    ZTIU.INF_HEAD_FIT, ZTIU.DEF_GZHEAD_XLEN, ZTIU.HEAD_ROLES, ZTIU.INF_CAR, ZTIU.WIN_BYTES, ZTIU.DEF_HDRP,
    ZTIU.GZ_SLOT_MODE, ZTIU.ZT_ERRNO_RANGE in *.
  assert (ET : DState.d_t (def_slot_set d i z' ds' n) = DState.d_t d) by reflexivity. rewrite ET.
  split; [exact Z1|]. split; [exact Z2|].
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. rewrite EG. exact (Z3 _ z ds IN0 eq_refl).
    - exact (Z3 x z0 ds0 Hx' Hp). }
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z4 x z0 st0 Hx' Hp)]. }
  split; [exact Z5|].
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z6 x z0 st0 Hx' Hp)]. }
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn in Hp. injection Hp as <- <-. rewrite EG. intros NZ. exact (Z7 _ z ds IN0 eq_refl NZ).
    - exact (Z7 x z0 ds0 Hx' Hp). }
  split.
  { destruct Z8 as [Z8a Z8b]. split.
    - intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
      + cbn in Hp. injection Hp as <- <-. rewrite EG. exact (Z8a _ z ds IN0 eq_refl).
      + exact (Z8a x z0 ds0 Hx' Hp).
    - intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z8b x z0 st0 Hx' Hp)]. }
  split. { intros x z0 st0 Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z9 x z0 st0 Hx' Hp)]. }
  split; [exact Z10|].
  split.
  { intros x z0 ds0 Hx Hp. destruct (INV x Hx) as [->|Hx'].
    - cbn [DslState.h_p] in Hp. injection Hp as <- <-. exact DH.
    - exact (Z11 x z0 ds0 Hx' Hp). }
  split. { intros x g Hx Hp. destruct (INV x Hx) as [->|Hx']; [cbn in Hp; discriminate Hp| exact (Z12 x g Hx' Hp)]. }
  exact Z13.
Qed.

 
Lemma scratch_ok_outU : forall m m' (d : DS) LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 W n (bs junk : list byte),
  zt_in_ok (d_t d) = true -> zt_out_ok (d_t d) = true -> zt_dict_ok (d_t d) = true -> zt_win_ok (d_t d) = true ->
  rw_cells psegsUS m (PDSL_STATICS + 8) [C8 (Z_to_bv 64 (A1 + 16)); C8 (Z_to_bv 64 (A2 + 16)); C8 (Z_to_bv 64 (A3 + 16)); C8 (Z_to_bv 64 (A4 + 16))] ->
  rw_cells psegsUS m (A1 + 16) [CB 8192 j1] -> rw_cells psegsUS m (A2 + 16) [CB 16384 j2] -> rw_cells psegsUS m (A3 + 16) [CB 32768 j3] ->
  0 <= n <= 16384 -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W (PDSL_STATICS + 8) 32 -> disjoint_from W (A1 + 16) 8192 -> disjoint_from W (A3 + 16) 32768 ->
  disjoint_from W (A2 + 16 + n) (16384 - n) ->
  rw_cells psegsUS m' (A2 + 16) [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk] -> Z.of_nat (length bs) <= n ->
  scratch_ok m' d (LA0 ++ [(p4, A4, 32784); (p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)]).
Proof.
  intros m m' d LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 W n bs junk T1 T2 T3 T4 SC J1 J2 J3 NR MU WM D1 D2 D3 D4 OUT BL.
  pose proof (rw_cells_split_CB psegsUS m (A2 + 16) [] 16384 j2 [] [Z.to_nat n; Z.to_nat (16384 - n)] J2
                 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia; replace (n + (16384 - n)) with 16384 by lia; reflexivity)) as J2s.
  cbn [mk_CB_cells app] in J2s.
  lazymatch type of J2s with rw_cells _ _ _ (CB _ ?x1 :: CB _ ?x2 :: _) => set (jh := x1) in J2s; set (jt := x2) in J2s end.
  pose proof (proj1 (rw_cells_app psegsUS m (A2 + 16) [CB (Z.to_nat n) jh] [CB (Z.to_nat (16384 - n)) jt]) J2s) as [_ J2t].
  cbn [cells_size csize Nat.add] in J2t. replace (A2 + 16 + Z.of_nat (Z.to_nat n + 0)) with (A2 + 16 + n) in J2t by lia.
  assert (J2t' : rw_cells psegsUS m' (A2 + 16 + n) [CB (Z.to_nat (16384 - n)) jt]).
  { eapply rw_cells_transport; [exact J2t| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. rewrite Nat.add_0_r, Z2Nat.id by lia. exact D4. }
  assert (J2n : rw_cells psegsUS m' (A2 + 16) ([] ++ [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk; CB (Z.to_nat (16384 - n)) jt] ++ [])).
  { cbn [app]. apply (proj2 (rw_cells_app psegsUS m' (A2 + 16) [CB (length bs) bs; CB (Z.to_nat (n - Z.of_nat (length bs))) junk] [CB (Z.to_nat (16384 - n)) jt])).
    split; [exact OUT|]. cbn [cells_size csize Nat.add].
    replace (A2 + 16 + Z.of_nat (length bs + (Z.to_nat (n - Z.of_nat (length bs)) + 0))) with (A2 + 16 + n) by lia. exact J2t'. }
  pose proof (rw_cells_merge psegsUS m' (A2 + 16) [] _ [] J2n) as J2m. cbn [app cells_size csize cells_bytes cbytes] in J2m.
  assert (EN : (length bs + (Z.to_nat (n - Z.of_nat (length bs)) + (Z.to_nat (16384 - n) + 0)))%nat = Z.to_nat 16384).
  { apply Nat2Z.inj. rewrite (Z2Nat.id 16384) by lia. rewrite !Nat2Z.inj_add, !Z2Nat.id by lia. change (Z.of_nat 0) with 0. lia. }
  rewrite EN in J2m. clear EN.
  change (Z.to_nat 16384) with 16384%nat in J2m.
  unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
  do 12 eexists. split; [reflexivity|].
  split; [eapply rw_cells_transport; [exact SC| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D1]|].
  split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D2]|].
  split; [exact J2m|].
  eapply rw_cells_transport; [exact J3| exact MU| exact WM| cbn [cells_size csize Nat.add]; exact D3].
Qed.

 
Lemma outside_dparU : forall (L : N -> option block) ids pv o1 o2 lo hi a,
  (forall b blk, In b ids -> L b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) ->
  ~ (pv <= a < pv + 112) -> ~ (o1 <= a < o2) -> (a < lo \/ hi <= a) ->
  outside ((pv, pv + ZDU.ZSTRM_SIZE) :: ZD2U.blk_ivls L ids ++ [(o1, o2); (lo, hi)]) a.
Proof.
  intros L ids pv o1 o2 lo hi a HB HZ HO HS. cbn [outside]. unfold ZDU.ZSTRM_SIZE. split; [exact HZ|].
  apply DSH.outside_blk_ivlsS; [exact HB|]. cbn. split; [exact HO|]. split; [lia| exact I].
Qed.
Lemma disjoint_dparU : forall (L : N -> option block) ids pv o1 o2 lo hi A n,
  (forall b blk, In b ids -> L b = Some blk -> A + n <= blk_addr blk \/ blk_addr blk + blk_size blk <= A) ->
  (A + n <= pv \/ pv + 112 <= A) -> (A + n <= o1 \/ o2 <= A) -> (A + n <= lo \/ hi <= A) ->
  disjoint_from ((((pv, pv + ZDU.ZSTRM_SIZE) :: ZD2U.blk_ivls L ids) ++ [(o1, o2)]) ++ [(lo, hi)]) A n.
Proof.
  intros L ids pv o1 o2 lo hi A n HB HZ HO HS. rewrite <- app_assoc. cbn [app disjoint_from]. unfold ZDU.ZSTRM_SIZE.
  split; [exact HZ|]. apply DSH.disjoint_blk_ivlsS; [exact HB|]. cbn. split; [exact HO|]. split; [exact HS| exact I].
Qed.

Section DparSiteProofSU.
  Context {rc : runConstT}.
  Hypothesis blk_params_pm_r2 : BPMU.blk_params_pm_r2_stmt.

  Theorem deflateParams_siteOSU_proof : deflateParams_siteOSU_stmt.
  Proof using rc blk_params_pm_r2.
    unfold deflateParams_siteOSU_stmt, deflateParams_siteOSU_body, dpar_postSU.
    intros librep hp srep_def trep tfp LFR LSD TFP TFR LBK LZT LHS LHN LZS ZD2 RDIL R4L BYXL
           F d st m c slot z ds hnv lvl strat oc sout sp frame
           x1 x5 x6 x7 x8 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 FR fc
           AOK MC DI DBLK FRC FSZ S16 SPLE ROOM SLT NTH USED SOC CUR SOR OCR LVR STR ED2 EFL EC1 X1E FRM.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CBK & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & G23).
    lazymatch type of G23 with _ /\ _ => destruct G23 as [G23 ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. pose proof ATOP_hi as AH.
    unfold DEFLATEPARAMS_DEPTH_SU in ROOM.
    assert (SDF : SU_DS_FRAME = 352) by reflexivity.
    assert (LOSP : ac_lo F <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU in ALO; lia).
    assert (HPS : h_p (nthN slot (d_h d) h_empty) = Some (ZO_def z ds)) by (rewrite NTH; reflexivity).
     
    destruct (LSD m d (pws c) LA LBL slot z ds LR SLT HPS (ex_intro _ st (ex_intro _ (ac_lb F) HP)))
      as (HA & SREP & TR & ZSA & CLOSE).
    destruct (LZS m d (pws c) LA LBL slot (ZO_def z ds) LR SLT HPS ltac:(left; exists z, ds; reflexivity))
      as (p & A & t & INA & ZA1 & ZA2).
    set (pv := nthN slot (pws c) 0) in *.
    pose proof (RDIL _ _ _ _ _ _ SREP) as RDI.
    destruct (R4L _ _ _ _ _ _ SREP) as (R4 & TI & TO & DT).
    assert (BLK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds)
      by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.BlkDef.dblk_slot d slot z ds DBLK HPS).
    set (L3 := LBMU.bmap (d_blocks d) LBL) in *.
    set (Lall := ac_lb F ++ LA ++ LBL) in *.
    assert (INL : In (p, A, t) Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; apply In_lib_arena; exact INA).
    pose proof (RMIU.RHEAP_block_range_proof _ _ _ _ HP INL) as (Q1 & Q2 & Q3 & Q4 & Q5).
    cbn [blk_addr blk_size fst snd] in Q1, Q2, Q3, Q4, Q5.
    assert (INB3 : forall b blk, L3 b = Some blk -> In blk LBL) by (intros b blk E; eapply LBMU.bmap_In; exact E).
    assert (INB3L : forall b blk, L3 b = Some blk -> In blk Lall)
      by (intros b blk E; unfold Lall; apply in_or_app; right; apply in_or_app; right; exact (INB3 b blk E)).
    assert (RNG : forall b, In b Lall -> 0 < blk_addr b /\ 0 <= blk_size b /\ blk_addr b + blk_size b <= ATOP
                                          /\ (blk_addr b + blk_size b <= AddrUS.img_lo \/ AddrUS.img_hi <= blk_addr b)).
    { intros b Hb. destruct (RMIU.RHEAP_block_range_proof _ _ _ _ HP Hb) as (R1 & _ & R3 & R4' & R5). exact (conj R1 (conj R3 (conj R4' R5))). }
    pose proof (RMIU.RHEAP_blocks_nodup_proof _ _ _ HP) as NDL.
    assert (NDV : List.NoDup Lall) by exact (NoDup_map_inv _ _ NDL).
    assert (DISJ : forall b1 b2, In b1 Lall -> In b2 Lall -> b1 <> b2 ->
                     blk_addr b1 + blk_size b1 <= blk_addr b2 \/ blk_addr b2 + blk_size b2 <= blk_addr b1).
    { intros b1 b2 H1 H2 NE.
      assert (NI : blk_id b1 <> blk_id b2) by (intros EI; exact (NE (DSH.NoDup_map_eqS blk_id _ b1 b2 NDL H1 H2 EI))).
      destruct (RMIU.RHEAP_blocks_disjoint_proof _ _ _ b1 b2 HP H1 H2 NI) as [D|D]; lia. }
    assert (APART : forall b1 b2 a, In b1 Lall -> In b2 Lall -> b1 <> b2 ->
                      blk_addr b1 <= a < blk_addr b1 + blk_size b1 -> ~ (blk_addr b2 <= a < blk_addr b2 + blk_size b2)).
    { intros b1 b2 a H1 H2 NE R1 R2. destruct (DISJ b1 b2 H1 H2 NE); lia. }
    assert (NDLBL : List.NoDup LBL) by (unfold Lall in NDV; apply NoDup_app_remove_l in NDV; apply NoDup_app_remove_l in NDV; exact NDV).
    assert (NOTLB : forall blk, In blk LBL -> ~ In blk (ac_lb F)).
    { intros blk H1 H2. apply (nodup_app_both (ac_lb F) (LA ++ LBL) blk NDV H2). apply in_or_app; right; exact H1. }
    assert (NOTLA : forall blk, In blk LBL -> ~ In blk LA).
    { intros blk H1 H2. unfold Lall in NDV. apply NoDup_app_remove_l in NDV. exact (nodup_app_both LA LBL blk NDV H2 H1). }
    pose proof (LBK m d (pws c) LA LBL LR) as (PERM & LREL).
    pose proof (proj2 (di_ids _ DI)) as NDB.
    pose proof (LZT m d (pws c) LA LBL LR) as ZT.
     
    pose proof SCR as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCC & J1 & J2 & J3).
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC) as [_ SCC2]. cbn [cells_size csize Nat.add] in SCC2.
    pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) SCC2) as [SOb _]. cbn [cells_size csize Nat.add] in SOb.
    change (Z.of_nat 8) with 8 in SOb.
    replace (PDSL_STATICS + 8 + 8) with (PDSL_STATICS + 16) in SOb by lia.
    clear SCC2.
    assert (TL : forall b, In b [(p3, A3, 32784); (p2, A2, 16400); (p1, A1, 8208)] -> In b (scr_tail LA)).
    { intros b Hb. unfold scr_tail. rewrite ELA, length_app. cbn [length]. replace (length LA0 + 4 - 3)%nat with (length LA0 + 1)%nat by lia.
      rewrite skipn_app, skipn_all2 by lia. replace (length LA0 + 1 - length LA0)%nat with 1%nat by lia. cbn. exact Hb. }
    assert (TLL : forall b, In b (scr_tail LA) -> In b Lall)
      by (intros b Hb; unfold Lall; apply in_or_app; right; apply in_or_app; left; exact (In_scr_tail _ _ Hb)).
    assert (IN1 : In (p1, A1, 8208) Lall) by (apply TLL, TL; right; right; left; reflexivity).
    assert (IN2 : In (p2, A2, 16400) Lall) by (apply TLL, TL; right; left; reflexivity).
    assert (IN3 : In (p3, A3, 32784) Lall) by (apply TLL, TL; left; reflexivity).
    pose proof (RNG _ IN1) as (Y1 & _ & Y4 & _). pose proof (RNG _ IN2) as (W1 & _ & W4 & W5). pose proof (RNG _ IN3) as (U1 & _ & U4 & _).
    cbn [blk_addr blk_size fst snd] in Y1, Y4, W1, W4, W5, U1, U4.
    assert (ESO : sout = A2 + 16).
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.P_infpush_lib.rw_cells_C8_eq20 _ _ _ _ SOC SOb) as EA. apply (f_equal bv_unsigned) in EA.
      rewrite !DSH.unsigned_lit_dtS in EA by lia. exact EA. }
    subst sout. clear SOb.
     
    assert (A2T : In (p2, A2, 16400) (scr_tail LA)) by (apply TL; right; left; reflexivity).
    assert (A2NA : forall b, In b (lib_arena LA) -> b <> (p2, A2, 16400)).
    { intros b Hb E. subst b. exact (lib_arena_not_tail st (ac_lb F) LA LBL m _ HP Hb A2T). }
    assert (A2NL : forall b, In b LBL -> b <> (p2, A2, 16400)).
    { intros b Hb E. subst b. exact (lbl_not_tail st (ac_lb F) LA LBL m _ HP Hb A2T). }
    assert (A2NB : forall b, In b (ac_lb F) -> b <> (p2, A2, 16400)).
    { intros b Hb E. subst b. exact (lb_not_tail st (ac_lb F) LA LBL m _ HP Hb A2T). }
    assert (PANL : forall b, In b LBL -> b <> (p, A, t)).
    { intros b Hb E. subst b. exact (NOTLA _ Hb (In_lib_arena _ _ INA)). }
     
    pose proof (rw_cells_split_CB psegsUS m (A2 + 16) [] 16384 j2 [] [Z.to_nat oc; Z.to_nat (16384 - oc)] J2
                 ltac:(cbn [sum_nat]; rewrite Nat.add_0_r, <- Z2Nat.inj_add by lia; replace (oc + (16384 - oc)) with 16384 by lia; reflexivity)) as J2s.
    cbn [mk_CB_cells app] in J2s.
    lazymatch type of J2s with rw_cells _ _ _ (CB _ ?y1 :: CB _ ?y2 :: _) => set (jh := y1) in J2s; set (jt := y2) in J2s end.
    pose proof (proj1 (rw_cells_app psegsUS m (A2 + 16) [CB (Z.to_nat oc) jh] [CB (Z.to_nat (16384 - oc)) jt]) J2s) as [JO _].
     
    assert (SLTn : (N.to_nat slot < length (d_h d))%nat) by (rewrite (vw_h_len _ (di_wf _ DI)); lia).
    assert (IN0 : In {| h_kind := K_DEF; h_p := Some (ZO_def z ds); h_n := hnv |} (d_h d))
      by (rewrite <- NTH, nthN_nth; apply nth_In; exact SLTn).
    pose proof ZT as (_ & _ & ZG3 & _ & _ & _ & ZG7 & _ & _ & _ & ZG11 & _).
    pose proof (ZG11 _ z ds IN0 eq_refl) as DH. change (ZTIU.def_hdr_ok (DState.d_t d) hnv ds) in DH.
    assert (GZH : ds_gzhead ds <> 0 ->
                  (forall l, GzHeader.gzh_name (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                  /\ (forall l, GzHeader.gzh_comment (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l -> In 0 l)
                  /\ (forall l, GzHeader.gzh_extra (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) = Some l ->
                        Z.land (GzHeader.gzh_extra_len (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds))) 65535 <= zlength l)).
    { intros NZ. destruct (ZG3 _ z ds IN0 eq_refl) as [G0|(_ & N1 & N2)]; [contradiction|].
      exact (conj N1 (conj N2 (ZG7 _ z ds IN0 eq_refl NZ))). }
     
    destruct (DeflateGz.deflateParams_pm (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as [ds' zr] eqn:ESP.
    destruct (stk_split psegsUS m (ac_lo F) sp (ac_sp F) ST ltac:(lia)) as [STL STH].
    assert (SPR : 0 <= sp < 2^64) by (unfold SU_TR_FRAME in AAB; lia).
    assert (ATR : ac_sp F < ac_ab F) by (unfold SU_TR_FRAME in AAB; lia).
    assert (ZSIN : forall a, pv <= a < pv + 112 -> A <= a < A + t) by (intros a Ha; lia).
     
    eapply evt_cut.
    { eapply (ZD2U.zd2_params _ _ ZD2 L3 HA LA (d_t d) m FR fc x1 (wz sp) (wz (ac_gp F)) (wz RATP) x5 x6 x7 x8 x9
                x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
                (ac_lo F) pv lvl strat (A2 + 16) oc z ds jh);
        [ exact SREP | exact TR | | | exact UR | exact CE | | exact CUR | exact JO | lia | lia | lia | | lia | lia
        | exact EFL | exact ED2 | exact EC1 | | | | | | exact (proj1 DH) | exact GZH ].
      - unfold ZD2U.zd_pre. unfold wz. rewrite DSH.unsigned_lit_dtS by exact SPR.
        split; [exact MEMI|]. split; [exact STL|]. split; [unfold ZDU.ZD_STACK_U; lia|].
        split; [exact S16|]. split; [exact X1E| exact FRM].
      - unfold ZD2U.stk_apart, ZD2U.strm_ivls. unfold wz. rewrite DSH.unsigned_lit_dtS by exact SPR.
        constructor.
        + right. cbn [fst snd]. unfold ZDU.ZSTRM_SIZE. lia.
        + apply DSH.blk_ivls_forallS. intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5).
          right. cbn [fst snd]. lia.
      - lia.
      - unfold wz. rewrite DSH.unsigned_lit_dtS by exact SPR. right. lia.
      - intros a Ha. split.
        + intros Fs. hnf in Fs. change (Z.of_N _) with 112 in Fs.
          apply (APART (p, A, t) (p2, A2, 16400) a INL IN2 (A2NA _ INA)); cbn [blk_addr blk_size fst snd]; lia.
        + intros Fb. hnf in Fb. destruct Fb as (b0 & blk0 & Hb0 & Hblk0 & R0).
          apply (APART blk0 (p2, A2, 16400) a (INB3L b0 blk0 Hblk0) IN2 (A2NL blk0 (INB3 b0 blk0 Hblk0)) R0).
          cbn [blk_addr blk_size fst snd]. lia.
      - unfold wz. rewrite DSH.unsigned_lit_dtS by exact SPR. unfold SU_TR_FRAME in AAB. lia.
      - unfold ZDU.ZSTRM_SIZE. lia.
      - lia.
      - intros m2 MU2. apply (TFR _ _ _ _ _ TR). intros a Ha.
        destruct (TFP _ _ _ _ _ TR Ha) as [Hi|(b' & Hb' & Ra)].
        + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range in Hi.
          apply MU2. rewrite (wa_unsigned a) by (unfold PDSL_STATICS in Hi; lia).
          rewrite (wa_unsigned sp) by exact SPR. apply outside_dparU.
          * intros b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). unfold PDSL_STATICS in *. lia.
          * unfold PDSL_STATICS in *. lia.
          * unfold PDSL_STATICS in *. lia.
          * left. unfold PDSL_STATICS in *. lia.
        + pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA).
          destruct (RNG b' Hb'A) as (R1 & R2 & R4' & R5).
          apply MU2. rewrite (wa_unsigned a) by lia.
          rewrite (wa_unsigned sp) by exact SPR. apply outside_dparU.
          * intros b blk Hb E. apply (APART b' blk a Hb'A (INB3L b blk E)); [| exact Ra].
            intros <-. exact (NOTLA b' (INB3 b b' E) Hb'LA).
          * exact (ZSA a Ha).
          * intros Ro. apply (APART b' (p2, A2, 16400) a Hb'A IN2 (A2NA b' Hb') Ra). cbn [blk_addr blk_size fst snd]. lia.
          * left. lia. }
    intros ms' PO. rewrite ESP in PO. cbv beta iota in PO.
    destruct PO as (t0' & t1' & t2' & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3' & t4' & t5' & t6' & fc' & m' & -> & FRM' & RCR
                    & MU & WM & MI' & ST' & SREPQ & CURQ & (junk' & OUTQ) & OLEN & OBY & HDRPQ).
    unfold wz in MU, ST'. rewrite DSH.unsigned_lit_dtS in MU, ST' by exact SPR.
    apply evt_done. cbv beta iota.
     
    pose proof (params_def_blksU _ _ _ _ _ _ _ ESP) as EBLK.
    pose proof (ZtKeepD.dparams_gzhead _ _ _ _ _ _ _ ESP) as EGZ.
     
    assert (DH' : ZTIU.def_hdr_ok (DState.d_t d) hnv ds').
    { pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdHdrpApiU.wr_params_pm
                    (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds (mkZCall [] oc z) lvl strat) as W.
      rewrite ESP in W. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp.A_deffU.dho_used_on _ _ _ _ DH USED HDRPQ EGZ W). }
    assert (BLKQ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd.ZdRdiBlkDefU.dsk_blk ds').
    { pose proof (blk_params_pm_r2 (hd_lookup (zt_heads (d_t d)) (ds_gzhead ds)) ds z oc lvl strat R4 RDI TI TO DT
                    ltac:(clear - OCR; lia) (proj1 DH) GZH (fun _ => BYXL m (d_t d) LA HA (ds_gzhead ds) TR) BLK) as BKQ.
      rewrite ESP in BKQ. exact BKQ. }
    assert (ZT' : ZTIU.ztinv (def_slot_set d slot (zr_strm zr) ds' hnv))
      by exact (ztinv_def_refileU d slot z ds (zr_strm zr) ds' hnv ZT NTH SLTn EGZ DH').
    assert (HNR : 0 <= hnv < 2^64).
    { pose proof (vw_h _ (di_wf _ DI)) as VH. rewrite Forall_forall in VH. pose proof (VH _ IN0) as X. cbn in X. clear - X. lia. }
    

    assert (ZIMG : forall Ad n, AddrUS.img_lo <= Ad -> Ad + n <= AddrUS.img_hi -> 0 <= n -> Ad + n <= pv \/ pv + 112 <= Ad)
      by (clear - Q5 ZA1 ZA2; intros; lia).
    assert (OIMG : forall Ad n, AddrUS.img_lo <= Ad -> Ad + n <= AddrUS.img_hi -> 0 <= n -> Ad + n <= A2 + 16 \/ A2 + 16 + oc <= Ad)
      by (clear - W5 OCR; intros; lia).
    clear DH DH' HDRPQ GZH R4 RDI TI TO DT BLK EGZ ZG3 ZG7 ZG11 EFL ED2 EC1 Q5 W5.
     
    set (XL := fun a => (exists b blk, In b (LIDU.def_blks ds) /\ L3 b = Some blk /\ blk_addr blk <= a < blk_addr blk + blk_size blk)
                        \/ (pv <= a < pv + 112) \/ (A2 + 16 <= a < A2 + 16 + oc)).
    assert (OUTW : forall a, 0 <= a < 2^64 ->
                     (forall b blk, In b (LIDU.def_blks ds) -> L3 b = Some blk -> ~ (blk_addr blk <= a < blk_addr blk + blk_size blk)) ->
                     ~ (pv <= a < pv + 112) -> ~ (A2 + 16 <= a < A2 + 16 + oc) ->
                     (a < ac_lo F \/ sp <= a) -> m' (wa a) = m (wa a)).
    { intros a Ha HB HZ HO HS. apply MU. rewrite wa_unsigned by exact Ha.
      pose proof (outside_dparU L3 (LIDU.def_blks ds) pv (A2 + 16) (A2 + 16 + oc) (ac_lo F) sp a HB HZ HO HS) as O.
      rewrite <- app_assoc. cbn [app]. exact O. }
    assert (IMGK : forall a, AddrUS.img_lo <= a < AddrUS.img_hi -> m' (wa a) = m (wa a)).
    { intros a Ha. apply OUTW; [lia| | | | left; lia].
      - intros b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). lia.
      - intros Rz. destruct (ZIMG a 1 ltac:(lia) ltac:(lia) ltac:(lia)); lia.
      - intros Ro. destruct (OIMG a 1 ltac:(lia) ltac:(lia) ltac:(lia)); lia. }
    assert (BLKK : forall b, In b Lall -> b <> (p, A, t) -> b <> (p2, A2, 16400) ->
                     (forall b0 blk, In b0 (LIDU.def_blks ds) -> L3 b0 = Some blk -> b <> blk) ->
                     forall a, blk_addr b <= a < blk_addr b + blk_size b -> m' (wa a) = m (wa a)).
    { intros b Hb NP N2 NB a Ra. destruct (RNG b Hb) as (R1 & R2 & R4' & R5). apply OUTW; [lia| | | | left; lia].
      - intros b0 blk Hb0 E. exact (APART b blk a Hb (INB3L b0 blk E) (NB b0 blk Hb0 E) Ra).
      - intros Rz. exact (APART b (p, A, t) a Hb INL NP Ra ltac:(cbn [blk_addr blk_size fst snd]; lia)).
      - intros Ro. exact (APART b (p2, A2, 16400) a Hb IN2 N2 Ra ltac:(cbn [blk_addr blk_size fst snd]; lia)). }
     
    assert (LR' : librep m' (def_slot_set d slot (zr_strm zr) ds' hnv) (pws c) LA LBL).
    { eapply (CLOSE m' (def_slot_set d slot (zr_strm zr) ds' hnv) LBL (zr_strm zr) ds' [] [] [] HA).
      - unfold def_slot_set. cbn. rewrite NTH. reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - reflexivity.
      - intros k h0 E. exact E.
      - intros x [].
      - reflexivity.
      - reflexivity.
      - exact I.
      - exact NDB.
      - exact NDB.
      - unfold def_slot_set. cbn [sd_h d_h d_blocks]. rewrite set_nthN_set_nth. rewrite DSH.slots_blks_set_sameS; [exact PERM| exact SLTn|].
        rewrite <- nthN_nth, NTH. cbn. exact EBLK.
      - exact ZT'.
      - exact BLKQ.
      - intros a0 h0 _ E. exact E.
      - change (trep m' (d_t d) LA HA). apply (TFR _ _ _ _ _ TR). intros a Ha.
        destruct (TFP _ _ _ _ _ TR Ha) as [Hi|(b' & Hb' & Ra)].
        + unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.LibRepP.ihdr_range in Hi. apply IMGK. unfold PDSL_STATICS in *. lia.
        + pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA).
          destruct (RNG b' Hb'A) as (R1 & R2 & R4' & R5). apply OUTW; [lia| | exact (ZSA a Ha)| | left; lia].
          * intros b blk Hb E. apply (APART b' blk a Hb'A (INB3L b blk E)); [| exact Ra].
            intros <-. exact (NOTLA b' (INB3 b b' E) Hb'LA).
          * intros Ro. apply (APART b' (p2, A2, 16400) a Hb'A IN2 (A2NA b' Hb') Ra). cbn [blk_addr blk_size fst snd]. lia.
      - exact SREPQ.
      - intros a Ha. left. exact Ha.
      - intros a [Ha|[[Ha HZ]|Ha]].
        + destruct Ha as (b' & Hb' & Ra). pose proof (DSH.lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L).
          apply (BLKK b' Hb'A (PANL b' Hb'L) (A2NL b' Hb'L)); [| exact Ra].
          intros b0 blk Hb0 E <-. exact (DSH.lrems_notinS _ _ _ b0 b' LREL NDB NDLBL Hb0 E Hb').
        + destruct Ha as (b' & Hb' & Ra). pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA).
          destruct (RNG b' Hb'A) as (R1 & R2 & R4' & R5). apply OUTW; [lia| | exact HZ| | left; lia].
          * intros b blk Hb E. apply (APART b' blk a Hb'A (INB3L b blk E)); [| exact Ra].
            intros <-. exact (NOTLA b' (INB3 b b' E) Hb'LA).
          * intros Ro. apply (APART b' (p2, A2, 16400) a Hb'A IN2 (A2NA b' Hb') Ra). cbn [blk_addr blk_size fst snd]. lia.
        + apply IMGK. unfold PDSL_STATICS in *. lia.
      - intros a b k Hb E Ra. rewrite EBLK in Hb. change (LBMU.bmap (d_blocks d) LBL b = Some k) in E. fold L3 in E.
        destruct (RNG k (INB3L b k E)) as (R1 & R2 & R4' & R5).
        split; [| split].
        + intros (b' & Hb' & Rb'). pose proof (DSH.lrems_subS _ _ _ b' LREL Hb') as Hb'L.
          assert (NE : k <> b') by (intros <-; exact (DSH.lrems_notinS _ _ _ b k LREL NDB NDLBL Hb E Hb')).
          apply (APART k b' a (INB3L b k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; right; exact Hb'L) NE Ra). exact Rb'.
        + intros (b' & Hb' & Rb'). pose proof (In_lib_arena _ _ Hb') as Hb'LA.
          assert (NE : k <> b') by (intros <-; exact (NOTLA k (INB3 b k E) Hb'LA)).
          apply (APART k b' a (INB3L b k E) ltac:(unfold Lall; apply in_or_app; right; apply in_or_app; left; exact Hb'LA) NE Ra). exact Rb'.
        + intros Hs. unfold PDSL_STATICS in *. lia. }
     
    assert (XDOM : libdomS LA LBL XL).
    { intros a [(b & blk & Hb & E & R)|[Ra|Ra]].
      - left. exists blk. split; [exact (INB3 b blk E)| exact R].
      - right. left. exists (p, A, t). split; [exact INA| cbn [blk_addr blk_size fst snd]; lia].
      - right. right. exists (p2, A2, 16400). split; [exact A2T| cbn [blk_addr blk_size fst snd]; lia]. }
    assert (PR : rpres Lall (ac_sp F - SU_DS_FRAME) (lupX (ac_lo F) (ac_sp F) XL) m m').
    { eapply (rpres_of_munch st Lall (ac_sp F - SU_DS_FRAME) (ac_lo F) _ _ m m' HP MU WM); [| exact CE| lia].
      rewrite <- app_assoc. cbn [app]. constructor.
      - left. intros a Ha. right. right. left. cbn [fst snd] in Ha. unfold ZDU.ZSTRM_SIZE in Ha. exact Ha.
      - apply Forall_app. split.
        + apply DSH.blk_ivls_forallS. intros b blk Hb E. left. intros a Ha. right. left. exists b, blk. split; [exact Hb| split; [exact E| exact Ha]].
        + constructor; [left; intros a Ha; right; right; right; cbn [fst snd] in Ha; exact Ha|].
          constructor; [right; cbn [fst snd]; lia| constructor]. }
    assert (DJ : forall Ad n, (forall b blk, In b (LIDU.def_blks ds) -> L3 b = Some blk -> Ad + n <= blk_addr blk \/ blk_addr blk + blk_size blk <= Ad) ->
                   (Ad + n <= pv \/ pv + 112 <= Ad) -> (Ad + n <= A2 + 16 \/ A2 + 16 + oc <= Ad) -> (Ad + n <= ac_lo F \/ sp <= Ad) ->
                   disjoint_from (((ZD2U.strm_ivls L3 pv ds) ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, sp)]) Ad n).
    { intros Ad n H1 H2 H3 H4. exact (disjoint_dparU L3 (LIDU.def_blks ds) pv (A2 + 16) (A2 + 16 + oc) (ac_lo F) sp Ad n H1 H2 H3 H4). }
    assert (HIGH : forall Ad n, ac_lo F <= Ad -> sp <= Ad ->
                     disjoint_from (((ZD2U.strm_ivls L3 pv ds) ++ [(A2 + 16, A2 + 16 + oc)]) ++ [(ac_lo F, sp)]) Ad n).
    { intros Ad n H1 H2. apply DJ; [| lia| lia| right; exact H2].
      intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). right. lia. }
    assert (ST2 : stk psegsUS m' (ac_lo F) (ac_sp F)).
    { eapply (stk_merge psegsUS m' (ac_lo F) sp (ac_sp F)); [exact ST'| | lia].
      eapply stk_transport_disjoint; [exact STH| exact MU| exact WM|]. apply HIGH; lia. }
    assert (HP' : RHEAP st Lall m').
    { eapply (RMIU.RHEAP_frame_proof st Lall m m' _ HP MU WM). rewrite <- app_assoc. cbn [app]. constructor.
      - right. right. exists (p, A, t). cbn [fst snd blk_addr blk_size]. unfold ZDU.ZSTRM_SIZE. split; [exact INL| lia].
      - apply Forall_app. split.
        + apply DSH.blk_ivls_forallS. intros b blk Hb E. right. right. exists blk. cbn [fst snd].
          split; [exact (INB3L b blk E)| lia].
        + constructor; [right; right; exists (p2, A2, 16400); cbn [fst snd blk_addr blk_size]; split; [exact IN2| lia]|].
          constructor; [left; cbn [fst]; exact CE| constructor]. }
    assert (ERR' : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [cells_size csize]. apply DJ.
      - intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). unfold RERRNO in *. cbn. lia.
      - apply ZIMG; unfold RERRNO; cbn; lia.
      - apply OIMG; unfold RERRNO; cbn; lia.
      - left. unfold RERRNO in *. cbn. lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { apply (DSH.rauxv_ok_frameS m m' (ac_ab F) AUX). intros a Ha. split; [| intros X; apply WM; exact X].
      destruct Ha as [Ha|Ha].
      - apply OUTW; [lia| | lia| lia| right; unfold SU_TR_FRAME in AAB; lia].
        intros b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). unfold SU_TR_FRAME in AAB. lia.
      - apply IMGK. unfold RAUXV_CELL in *. lia. }
    assert (SCR' : scratch_ok m' d LA).
    { rewrite ELA. eapply (scratch_ok_outU m m' d LA0 p1 p2 p3 p4 A1 A2 A3 A4 j1 j2 j3 _ oc (to_bytes (zr_output zr)) junk');
        [ exact T1 | exact T2 | exact T3 | exact T4 | exact SCC | exact J1 | exact J2 | exact J3 | lia | exact MU | exact WM
        | | | | | | ].
      - apply DJ; [| apply ZIMG; unfold PDSL_STATICS; lia| apply OIMG; unfold PDSL_STATICS; lia| left; unfold PDSL_STATICS in *; lia].
        intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). unfold PDSL_STATICS in *. lia.
      - assert (N1 : (p1, A1, 8208) <> (p2, A2, 16400)) by (intros E; inversion E).
        assert (N1A : (p1, A1, 8208) <> (p, A, t)) by (intros E; rewrite <- E in INA; exact (lib_arena_not_tail st (ac_lb F) LA LBL m _ HP INA ltac:(apply TL; right; right; left; reflexivity))).
        apply DJ; [| | | left; lia].
        + intros b blk Hb E. assert (NE : (p1, A1, 8208) <> blk).
          { intros Eb. apply (lbl_not_tail st (ac_lb F) LA LBL m _ HP (INB3 b blk E)). rewrite <- Eb. apply TL. right; right; left; reflexivity. }
          destruct (DISJ _ _ IN1 (INB3L b blk E) NE) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
        + destruct (DISJ _ _ IN1 INL N1A) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
        + destruct (DISJ _ _ IN1 IN2 N1) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
      - assert (N3 : (p3, A3, 32784) <> (p2, A2, 16400)) by (intros E; inversion E).
        assert (N3A : (p3, A3, 32784) <> (p, A, t)) by (intros E; rewrite <- E in INA; exact (lib_arena_not_tail st (ac_lb F) LA LBL m _ HP INA ltac:(apply TL; left; reflexivity))).
        apply DJ; [| | | left; lia].
        + intros b blk Hb E. assert (NE : (p3, A3, 32784) <> blk).
          { intros Eb. apply (lbl_not_tail st (ac_lb F) LA LBL m _ HP (INB3 b blk E)). rewrite <- Eb. apply TL. left; reflexivity. }
          destruct (DISJ _ _ IN3 (INB3L b blk E) NE) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
        + destruct (DISJ _ _ IN3 INL N3A) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
        + destruct (DISJ _ _ IN3 IN2 N3) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
      - assert (N2A : (p2, A2, 16400) <> (p, A, t)) by (apply A2NA in INA; intros E; exact (INA (eq_sym E))).
        apply DJ; [| | right; lia| left; lia].
        + intros b blk Hb E. assert (NE : (p2, A2, 16400) <> blk) by (intros Eb; exact (A2NL blk (INB3 b blk E) (eq_sym Eb))).
          destruct (DISJ _ _ IN2 (INB3L b blk E) NE) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
        + destruct (DISJ _ _ IN2 INL N2A) as [D|D]; cbn [blk_addr blk_size fst snd] in D; lia.
      - replace (length (to_bytes (zr_output zr))) with (length (zr_output zr)) by (unfold to_bytes; rewrite length_map; reflexivity).
        exact OUTQ.
      - unfold to_bytes. rewrite length_map. unfold zlength in OLEN. lia. }
    assert (V' : VAT psegsUS m' (ac_sp F + SU_V_OFF) c).
    { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. apply HIGH; unfold SU_V_OFF; lia. }
    assert (REL' : vm_rel hp (ac_pay F) (ac_cfg F) (def_slot_set d slot (zr_strm zr) ds' hnv) c).
    { unfold def_slot_set. apply DSH.vm_rel_sd_hS; [exact REL|].
      pose proof REL as (r1 & r2 & r3 & r4 & r5 & r6 & r7 & r8 & r9 & r10 & r11 & r12 & r13 & r14 & r15 & r16 & r17 & r18 & r19 & r20
                         & r21 & r22 & r23 & r24 & r25 & r26 & HSR & r28 & r29).
      rewrite set_nthN_set_nth. eapply DSH.hs_rel_set_hpS; [exact HSR| exact SLTn| rewrite <- nthN_nth; exact NTH| reflexivity| reflexivity|].
      intros pv0 Hp Hr. cbn in Hp |- *. apply LHS. split; [exact (LHN _ _ Hp)| lia]. }
    pose proof (DSH.dinv_def_keepS d slot (zr_strm zr) ds' hnv DI HNR) as DI'.
     
    exists t0', t1', t2', a1, a2, a3, a4, a5, a6, a7, t3', t4', t5', t6', fc', m'.
    split; [reflexivity|]. split; [exact FRM'|]. split; [exact RCR|].
    split.
    { eapply (minvc_close_supdS librep hp F d (def_slot_set d slot (zr_strm zr) ds' hnv) st m m' XL c c LA LBL);
        [ exact V | exact REL | exact WF | exact CH | exact HP | exact AEF | exact PAY | exact CFG | exact IB1 | exact IB2 | exact IB3
        | exact UP | exact UR | exact SO | exact SYS | exact SB | exact AOK | exact PR | exact XDOM
        | exact MI' | exact ST2 | exact HP' | exact CBK | exact ERR' | exact AUX' | exact LR' | exact SCR' | exact V' | exact REL'
        | exact (di_wf _ DI') | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity | reflexivity
        | first [ exact (gz_run_dpar_setU d slot (zr_strm zr) ds' hnv G23)
                | split; [ exact (gz_run_dpar_setU d slot (zr_strm zr) ds' hnv G23) | exact ASTRm ] ] ]. }
    split; [exact DI'|].
    split; [exact CURQ|].
    split; [exact OLEN|]. split; [exact OBY|].
    split.
    { pose proof (proj1 (proj1 (rw_cells_app psegsUS m' (A2 + 16) [_] [_]) OUTQ)) as O1.
      pose proof (rw_cells_bytes_at _ _ _ _ O1) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B. exact B. }
    split.
    { eapply rw_cells_transport; [exact SOC| exact MU| exact WM|]. cbn [cells_size csize]. apply DJ.
      - intros b blk Hb E. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). unfold PDSL_STATICS in *. lia.
      - apply ZIMG; unfold PDSL_STATICS; cbn; lia.
      - apply OIMG; unfold PDSL_STATICS; cbn; lia.
      - left. unfold PDSL_STATICS in *. lia. }
    split.
    { intros a Ha HC. split; [| intros X; apply WM; exact X].
      unfold pclientSU, GLOBALS_TOP, PRELRO_LO in HC. destruct HC as [[HC NW]|[HC|[HC _]]].
      - apply OUTW; [exact Ha| | lia| lia| right; lia].
        intros b blk Hb E R. destruct (RNG blk (INB3L b blk E)) as (R1 & R2 & R4' & R5). lia.
      - destruct HC as (b' & Hb' & Ra).
        assert (Hb'A : In b' Lall) by (unfold Lall; apply in_or_app; left; exact Hb').
        apply (BLKK b' Hb'A); [| exact (A2NB b' Hb')| | exact Ra].
        + intros E. subst b'. apply (nodup_app_both (ac_lb F) (LA ++ LBL) (p, A, t) NDV Hb').
          apply in_or_app. left. exact (In_lib_arena _ _ INA).
        + intros b0 blk Hb0 E <-. exact (NOTLB b' (INB3 b0 b' E) Hb').
      - apply IMGK. lia. }
    eapply rw_cells_transport; [exact FRC| exact MU| exact WM|]. apply HIGH; lia.
  Qed.
End DparSiteProofSU.
