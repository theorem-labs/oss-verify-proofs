(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step CellBridge Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpPresSA ASpKitSA ASpCloseSA ShzArithA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Local Notation wz z := (Z_to_bv 64 z).

 
Lemma rw_cells_to_CB29 : forall (m : mem) A (cl : list cell),
  rw_cells psegsAS m A cl -> rw_cells psegsAS m A [CB (cells_size cl) (cells_bytes cl)].
Proof.
  intros m A cl R. pose proof R as [[WF _] _].
  eapply InitMem.rw_cells_recast; [exact R| | |].
  - cbn [cells_wf cell_wf]. split; [apply cells_bytes_length; exact WF| exact I].
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma rw_cells_CB_split3_29 : forall (m : mem) A (N a b : nat) (bs : list byte),
  (a + b <= N)%nat -> rw_cells psegsAS m A [CB N bs] ->
  rw_cells psegsAS m A [CB a (firstn a bs)]
  /\ rw_cells psegsAS m (A + Z.of_nat a) [CB b (firstn b (skipn a bs))]
  /\ rw_cells psegsAS m (A + Z.of_nat a + Z.of_nat b) [CB (N - a - b) (skipn (a + b) bs)].
Proof.
  intros m A N a b bs H R.
  assert (LB : length bs = N) by (destruct R as [[[W _] _] _]; exact W).
  assert (R3 : rw_cells psegsAS m A [CB a (firstn a bs); CB b (firstn b (skipn a bs)); CB (N - a - b) (skipn (a + b) bs)]).
  { eapply InitMem.rw_cells_recast; [exact R| | |].
    - cbn [cells_wf cell_wf]. rewrite !length_firstn, !length_skipn, LB. repeat split; lia.
    - cbn [cells_bytes cbytes]. rewrite !app_nil_r.
      replace (skipn (a + b) bs) with (skipn b (skipn a bs)) by (rewrite skipn_skipn; f_equal; lia).
      rewrite firstn_skipn, firstn_skipn. reflexivity.
    - cbn [cells_size csize]. lia. }
  apply (proj1 (rw_cells_app psegsAS _ _ [_] _)) in R3. destruct R3 as [R0 R3]. cbn [cells_size csize] in R3.
  apply (proj1 (rw_cells_app psegsAS _ _ [_] _)) in R3. destruct R3 as [R1 R2]. cbn [cells_size csize] in R2.
  repeat rewrite Nat.add_0_r in R1. repeat rewrite Nat.add_0_r in R2.
  split; [exact R0| split; [exact R1| exact R2]].
Qed.

Lemma rw_cells_CB_join3_29 : forall (m : mem) A (a c : nat) (b0 b1 : list byte) (cl : list cell),
  rw_cells psegsAS m A [CB a b0] -> rw_cells psegsAS m (A + Z.of_nat a) cl ->
  rw_cells psegsAS m (A + Z.of_nat a + Z.of_nat (cells_size cl)) [CB c b1] ->
  exists bs, rw_cells psegsAS m A [CB (a + cells_size cl + c) bs].
Proof.
  intros m A a c b0 b1 cl R0 R1 R2.
  pose proof (rw_cells_to_CB29 m _ cl R1) as R1'.
  assert (R3 : rw_cells psegsAS m A [CB a b0; CB (cells_size cl) (cells_bytes cl); CB c b1]).
  { apply (proj2 (rw_cells_app psegsAS _ _ [_] _)). split; [exact R0|]. cbn [cells_size csize]. repeat rewrite Nat.add_0_r.
    apply (proj2 (rw_cells_app psegsAS _ _ [_] _)). split; [exact R1'|]. cbn [cells_size csize]. repeat rewrite Nat.add_0_r.
    exact R2. }
  exists (b0 ++ cells_bytes cl ++ b1). eapply InitMem.rw_cells_recast; [exact R3| | |].
  - pose proof R3 as [[WF _] _]. cbn [cells_wf cell_wf] in WF |- *.
    destruct WF as (W0 & W1 & W2 & _). split; [| exact I]. rewrite !length_app, W0, W1, W2. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. reflexivity.
  - cbn [cells_size csize]. lia.
Qed.

Lemma cs_mapC8_29 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Lemma disj1_29 : forall lo hi A n, A + n <= lo \/ hi <= A -> disjoint_from [(lo, hi)] A n.
Proof.
  intros lo hi A n H. cbn.
  first [split; [exact H| exact I] | split; [lia| exact I] | lia].
Qed.

 
Lemma Z_to_le_bytes_of_le29 : forall bs : list byte, Z_to_le_bytes (length bs) (bytes_le_to_Z bs) = bs.
Proof.
  induction bs as [|b bs IH]; [reflexivity|]. cbn [length Z_to_le_bytes bytes_le_to_Z].
  pose proof (bv_unsigned_in_range 8 b) as Hb. change (bv_modulus 8) with 256 in Hb.
  pose proof (bytes_le_to_Z_nonneg bs) as N0.
  f_equal.
  - apply bv_eq. rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 8) with (2^8).
    apply Z.bits_inj'. intros k Hk. rewrite <- Z.land_ones by lia. rewrite Z.land_spec, Z.lor_spec, Z.shiftl_spec by lia.
    destruct (Z.ltb_spec k 8).
    + rewrite Z.ones_spec_low by lia. rewrite (Z.testbit_neg_r _ (k - 8)) by lia. rewrite orb_false_r, andb_true_r. reflexivity.
    + rewrite (Z.ones_spec_high 8 k) by lia. rewrite andb_false_r.
      rewrite <- (Z.mod_small (bv_unsigned b) (2^8)) by lia. rewrite <- Z.land_ones by lia.
      rewrite Z.land_spec, (Z.ones_spec_high 8 k) by lia.
      rewrite andb_false_r. reflexivity.
  - replace (Z.shiftr (Z.lor (bv_unsigned b) (Z.shiftl (bytes_le_to_Z bs) 8)) 8) with (bytes_le_to_Z bs); [exact IH|].
    rewrite Z.shiftr_lor. rewrite Z.shiftr_shiftl_l by lia. rewrite Z.sub_diag, Z.shiftl_0_r.
    rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_small by lia. rewrite Z.lor_0_l. reflexivity.
Qed.

Lemma rw_cells_CB8_C8_29 : forall m A bs, rw_cells psegsAS m A [CB 8 bs] -> rw_cells psegsAS m A [C8 (le_bytes_to_word bs)].
Proof.
  intros m A bs H. pose proof H as [[Hwf _] _]. cbn in Hwf. destruct Hwf as [HL _].
  eapply InitMem.rw_cells_recast; [exact H| cbn; split; exact I| | reflexivity].
  cbn [cells_bytes cbytes]. rewrite !app_nil_r. unfold le8, word_to_le_bytes, le_bytes_to_word.
  rewrite Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  rewrite Z_to_le_bytes_mod by lia. rewrite <- HL at 1. apply Z_to_le_bytes_of_le29.
Qed.

 
Lemma dframe_cells29 : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m : mem),
  dframeA F FB lo mid sv m ->
  exists u0 u1 : word, rw_cells psegsAS m (ac_s1 F + 104) [C8 u0] /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 u1].
Proof.
  intros F FB lo mid sv m DF. unfold dframeA in DF.
  change (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)
    with ([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 16 mid] ++ map C8 sv) in DF.
  apply (proj1 (rw_cells_app psegsAS _ _ _ _)) in DF. destruct DF as [_ DF].
  apply (proj1 (rw_cells_app psegsAS _ _ _ _)) in DF. destruct DF as [DM _].
  replace (ac_s1 F + Z.of_nat (cells_size [CB 88 lo; C8 (wz FB); C8 (wz FB)])) with (ac_s1 F + 104) in DM
    by (cbn [cells_size csize]; lia).
  destruct (rw_cells_CB_split3_29 m (ac_s1 F + 104) 16 8 8 mid ltac:(lia) DM) as (M0 & M1 & _).
  apply rw_cells_CB8_C8_29 in M0. apply rw_cells_CB8_C8_29 in M1.
  replace (ac_s1 F + 104 + Z.of_nat 8) with (ac_s1 F + 112) in M1 by lia.
  eexists; eexists; split; [exact M0| exact M1].
Qed.

 
Lemma dframe_fcell29 : forall (F : actxA) (FB : Z) (lo mid : list byte) (sv : list word) (m m' : mem) (o : Z) (x : word),
  length sv = 13%nat -> (o = 104 \/ o = 112) -> dframeA F FB lo mid sv m ->
  munch [(ac_s1 F + o, ac_s1 F + o + 8)] m m' -> wmono psegsAS m m' -> rw_cells psegsAS m' (ac_s1 F + o) [C8 x] ->
  exists mid' : list byte, dframeA F FB lo mid' sv m'.
Proof.
  intros F FB lo mid sv m m' o x LSV HO DF MU WM CW. unfold dframeA in *.
  change (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 mid :: map C8 sv)
    with ([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 16 mid] ++ map C8 sv) in DF.
  apply (proj1 (rw_cells_app psegsAS _ _ _ _)) in DF. destruct DF as [DH DF].
  apply (proj1 (rw_cells_app psegsAS _ _ _ _)) in DF. destruct DF as [DM DT].
  replace (ac_s1 F + Z.of_nat (cells_size [CB 88 lo; C8 (wz FB); C8 (wz FB)])) with (ac_s1 F + 104) in DM, DT
    by (cbn [cells_size csize]; lia).
  replace (ac_s1 F + 104 + Z.of_nat (cells_size [CB 16 mid])) with (ac_s1 F + 120) in DT by (cbn [cells_size csize]; lia).
   
  assert (DH' : rw_cells psegsAS m' (ac_s1 F) [CB 88 lo; C8 (wz FB); C8 (wz FB)]).
  { eapply rw_cells_transport; [exact DH| exact MU| exact WM|]. apply disj1_29. cbn [cells_size csize]. lia. }
  assert (DT' : rw_cells psegsAS m' (ac_s1 F + 120) (map C8 sv)).
  { eapply rw_cells_transport; [exact DT| exact MU| exact WM|]. apply disj1_29. rewrite cs_mapC8_29, LSV. lia. }
   
  assert (MID : exists bs, rw_cells psegsAS m' (ac_s1 F + 104) [CB 16 bs]).
  { destruct HO as [-> | ->].
    - destruct (rw_cells_CB_split3_29 m (ac_s1 F + 104) 16 0 8 mid ltac:(lia) DM) as (M0 & _ & M2).
      assert (M0' : rw_cells psegsAS m' (ac_s1 F + 104) [CB 0 (firstn 0 mid)]).
      { eapply rw_cells_transport; [exact M0| exact MU| exact WM|]. apply disj1_29. cbn [cells_size csize]. lia. }
      assert (M2' : rw_cells psegsAS m' (ac_s1 F + 104 + Z.of_nat 0 + Z.of_nat 8) [CB (16 - 0 - 8) (skipn (0 + 8) mid)]).
      { eapply rw_cells_transport; [exact M2| exact MU| exact WM|]. apply disj1_29. cbn [cells_size csize]. lia. }
      assert (CW0 : rw_cells psegsAS m' (ac_s1 F + 104 + Z.of_nat 0) [C8 x])
        by (replace (ac_s1 F + 104 + Z.of_nat 0) with (ac_s1 F + 104) by lia; exact CW).
      destruct (rw_cells_CB_join3_29 m' (ac_s1 F + 104) 0 (16 - 0 - 8) _ _ [C8 x] M0' CW0 M2') as (bs & J).
      exists bs. exact J.
    - destruct (rw_cells_CB_split3_29 m (ac_s1 F + 104) 16 8 8 mid ltac:(lia) DM) as (M0 & _ & M2).
      assert (M0' : rw_cells psegsAS m' (ac_s1 F + 104) [CB 8 (firstn 8 mid)]).
      { eapply rw_cells_transport; [exact M0| exact MU| exact WM|]. apply disj1_29. cbn [cells_size csize]. lia. }
      assert (M2' : rw_cells psegsAS m' (ac_s1 F + 104 + Z.of_nat 8 + Z.of_nat 8) [CB (16 - 8 - 8) (skipn (8 + 8) mid)]).
      { eapply rw_cells_transport; [exact M2| exact MU| exact WM|]. apply disj1_29. cbn [cells_size csize]. lia. }
      assert (CW0 : rw_cells psegsAS m' (ac_s1 F + 104 + Z.of_nat 8) [C8 x])
        by (replace (ac_s1 F + 104 + Z.of_nat 8) with (ac_s1 F + 112) by lia; exact CW).
      destruct (rw_cells_CB_join3_29 m' (ac_s1 F + 104) 8 (16 - 8 - 8) _ _ [C8 x] M0' CW0 M2') as (bs & J).
      exists bs. exact J. }
  destruct MID as (bs & MB). exists bs.
  change (CB 88 lo :: C8 (wz FB) :: C8 (wz FB) :: CB 16 bs :: map C8 sv)
    with ([CB 88 lo; C8 (wz FB); C8 (wz FB)] ++ [CB 16 bs] ++ map C8 sv).
  apply (proj2 (rw_cells_app psegsAS _ _ _ _)). split; [exact DH'|].
  replace (ac_s1 F + Z.of_nat (cells_size [CB 88 lo; C8 (wz FB); C8 (wz FB)])) with (ac_s1 F + 104)
    by (cbn [cells_size csize]; lia).
  apply (proj2 (rw_cells_app psegsAS _ _ _ _)). split; [exact MB|].
  replace (ac_s1 F + 104 + Z.of_nat (cells_size [CB 16 bs])) with (ac_s1 F + 120) by (cbn [cells_size csize]; lia).
  exact DT'.
Qed.

 
Local Ltac img_below29f :=
  match goal with
  | VIM : AddrAS.img_hi <= V_A ?F |- ?a + ?n <= V_A ?F =>
      assert (a + n <= AddrAS.img_hi) by (apply Z.leb_le; vm_compute; reflexivity); lia
  end.

Section FCell29.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis LR_FRAME : forall m m' d ps LA LBL, librep m d ps LA LBL ->
    (forall a, 0 <= a < 2^64 ->
       ((exists b, In b LBL /\ ab3_addr b <= a < ab3_addr b + ab3_size b)
        \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a < ab3_addr b + ab3_size b) \/ (A_DSLC_LO <= a < A_DSLC_HI)
        \/ (exists a', ((exists b, In b LBL /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)
                        \/ (exists b, In b (lib_arenaA LA) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b)) /\ a = shadow_of a')) ->
       m' (Mem.wa a) = m (Mem.wa a) /\ (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None)) ->
    arena_blocks_ofA d LA -> librep m' d ps LA LBL.
  Hypothesis LR_VM : forall m d d' ps LA LBL, librep m d ps LA LBL -> d_h d' = d_h d -> d_t d' = d_t d ->
    d_blocks d' = d_blocks d -> d_arena d' = d_arena d -> librep m d' ps LA LBL.
  Hypothesis GS_FRAME : forall m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (Mem.wa (shadow_of a)) = m (Mem.wa (shadow_of a))
       /\ (wview psegsAS m (Mem.wa (shadow_of a)) <> None -> wview psegsAS m' (Mem.wa (shadow_of a)) <> None)) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.glob_shzSA m'.
  Hypothesis ACI_FILE : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= AddrAS.d___stdout_FILE /\ AddrAS.d___stdout_FILE + 232 <= snd iv.
  Hypothesis ACI_BUF : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                  /\ fst iv <= (addr! (AddrAS.d_stdout__buf + 0x8))
                                  /\ (addr! (AddrAS.d_stdout__buf + 0x8)) + 1024 <= snd iv.

   
  Lemma dfk_fcell29 : forall (F : actxA) (FB : Z) (m m' : mem) (a : Z),
    actx_okA F ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB
      (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    ac_lo F <= a -> dfkA FB m -> munch [(a, a + 8)] m m' -> wmono psegsAS m m' -> dfkA FB m'.
  Proof.
    intros F FB m m' a AOK BK HA DK MU WM.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) with 1024 in BK
      by (vm_compute; reflexivity).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in BK.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ArmFrameKitSA.dfkA_keepSA; [exact DK| exact MU| exact WM| |].
    - apply disj1_29. lia.
    - apply disj1_29. rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.shadow_of_div.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShzArithA.div8_bounds FB).
      unfold SHB, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *. lia.
  Qed.

   
  Lemma minv_fcell29 : forall (G : actxA) (RNG : footprint) (d : DS) (s : PStateA) (m m' : mem) (c : vmc) (a : Z) (x : word),
    actx_siteA G -> MemInvAc librep hp AI G RNG d s m c ->
    ac_lo G + 4096 <= a -> a + 8 <= ac_sp G ->
    munch [(a, a + 8)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> rw_cells psegsAS m' a [C8 x] ->
    MemInvAc librep hp AI G RNG d s m' c.
  Proof.
    intros G RNG d s m m' c a x AOK MC HL HH MU WM MI' CW.
    pose proof MC as MC0. apply MemInvAc_iff in MC0. destruct MC0 as (LA & LBL & errv & MO).
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX
                      & RTC & SZ0 & SW & SHZV & GLOB & VHU & PENA & ERRV & SYSC & SBUF & GZB & _).
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & (cf & INF & VSZ) & UZ2 & UZ1 & RVA & VIMA
                       & VAB).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof (FKA _ INF) as FKF.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size]
      in FKF.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKF.
    assert (VLO : V_A G + SA_V_SIZE <= ac_lo G) by (unfold V_A, SA_V_OFF, SA_V_SIZE in *; lia).
    assert (HW : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs G (ac_lo G + 4096) [(a, a + 8)]).
    { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs.
      apply Forall_cons; [right; cbn [fst snd]; lia| apply Forall_nil]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpCloseSA.warmA_of_vsSA _ _ _ HW ltac:(lia)) as WA.
    assert (SI : scr_ivsA LA []) by (intros iv []).
    assert (HA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_amem [(a, a + 8)]).
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.win_vs_amem;
        [exact HW| exact RVA| unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LayoutA.HIGHMEM_LO in *; unfold ARM_STACK_A in *; lia
        | lia]. }
    assert (DJ : forall A n, A + n <= a -> disjoint_from [(a, a + 8)] A n) by (intros A n H1; apply disj1_29; lia).
    assert (DJI : forall A n, A + n <= V_A G -> disjoint_from [(a, a + 8)] A n) by (intros A n H1; apply DJ; unfold SA_V_SIZE in VLO;lia).
     
    destruct (stk_split psegsAS m (ac_lo G) a (ac_sp G) STK ltac:(lia)) as [STL STH].
    destruct (stk_split psegsAS m a (a + 8) (ac_sp G) STH ltac:(lia)) as [_ STR].
    assert (STL' : stk psegsAS m' (ac_lo G) a).
    { eapply (stk_transport_disjoint psegsAS); [exact STL| exact MU| exact WM|]. apply disj1_29. lia. }
    assert (STR' : stk psegsAS m' (a + 8) (ac_sp G)).
    { eapply (stk_transport_disjoint psegsAS); [exact STR| exact MU| exact WM|]. apply disj1_29. lia. }
    assert (STM' : stk psegsAS m' a (a + 8)).
    { pose proof (stk_of_rw_cells psegsAS m' _ _ CW) as X. cbn [cells_size csize Nat.add] in X.
      replace (a + Z.of_nat 8) with (a + 8) in X by lia. exact X. }
    assert (ST' : stk psegsAS m' (ac_lo G) (ac_sp G)).
    { refine (stk_merge psegsAS m' (ac_lo G) a (ac_sp G) STL'
                (stk_merge psegsAS m' a (a + 8) (ac_sp G) STM' STR' ltac:(lia)) ltac:(lia)). }
     
    assert (V' : VAT psegsAS m' (V_A G) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsAS); [exact V| exact MU| exact WM|].
      rewrite vcells_size. apply DJ. unfold VSIZE, SA_V_SIZE in *. lia. }
    refine (minvc_close_armA librep hp AI LR_FRAME LR_VM GS_FRAME ACI_FILE ACI_BUF G RNG d d s s m m'
              [(a, a + 8)] [] c c LA LBL errv MO AOK MU WM WA SI MI' ST' _ eq_refl _ _ V' REL WF
              eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl _ _ GZB).
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.stdout_file_munchA; [exact SO| exact MU| apply DJI| apply DJI];
        first [ (unfold V_A, SA_V_OFF; lia) | img_below29f ].
    - unfold stk_shz0 in *.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.shz0_munch_band; [exact SZ0| exact MU| exact HA| | |];
        unfold ARM_STACK_A in *; lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpKitSA.scratch_okA_munchD;
        [exact SCR| reflexivity| exact MU| apply DJI; first [ (unfold V_A, SA_V_OFF; lia) | img_below29f ]..|].
      intros b Hb. assert (HbL : In b (ac_lb G ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; exact Hb).
      pose proof (blkA_range AI (ac_L G) RNG (psa_m s) G LA LBL m b HP HbL) as (_ & _ & BR).
      apply DJ. lia.
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sys_cells_imgSA; [exact SYSC| exact MU|].
      apply DJI. first [lia | img_below29f].
    - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ASpPresSA.sbufs_cellsA_img; [exact SBUF| exact MU|].
      apply DJI. first [lia | img_below29f].
  Qed.
End FCell29.
