(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Deflate DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_hsiteS. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA BlkFactsKA LibRepAP KillKitSA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA ZdDeflRepA ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AUB21 Require Ck6aStmtF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require Import deflateTune_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require deflateReset_siteSA deflateTune_calleeSA_contract.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require A_deffU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Zd Require ZdHdrpApiU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DState.dstate aptrA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zt OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).
Lemma dtune_blks5 : forall ds g l n c ds' rc, DeflateApi2.deflateTune_m ds g l n c = (ds', rc) ->
  LibRepA.def_blksA ds' = LibRepA.def_blksA ds.
Proof.
  intros ds g l n c ds' rc E. unfold DeflateApi2.deflateTune_m in E.
  destruct (Deflate.deflateStateCheck ds); injection E as <- _; [reflexivity| destruct ds; reflexivity].
Qed.

Lemma pay_arena_InA5 : forall (b : ablk3) LA, In b (A_hsiteS.pay_arenaA LA) -> In b LA.
Proof.
  intros b LA H. unfold A_hsiteS.pay_arenaA in H.
  rewrite <- (firstn_skipn (length LA - 4) LA). apply in_or_app. left. exact H.
Qed.

Lemma disj_ofF5 : forall W A0 n0, Forall (fun iv : Z * Z => A0 + n0 <= fst iv \/ snd iv <= A0) W -> Frame.disjoint_from W A0 n0.
Proof.
  induction W as [|[l h] W IH]; intros A0 n0 H; cbn [disjoint_from]; [exact I|].
  inversion H as [|? ? H1 H2]; subst. split; [cbn in H1; lia| exact (IH _ _ H2)].
Qed.
Local Notation outside5 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.outside.
Lemma outside_app5 : forall W1 W2 x, outside5 W1 x -> outside5 W2 x -> outside5 (W1 ++ W2) x.
Proof. induction W1 as [|[lo hi] W1 IH]; intros W2 x H1 H2; cbn [app outside] in *; [exact H2| split; [exact (proj1 H1)| exact (IH _ _ (proj2 H1) H2)]]. Qed.
Lemma blk_ivlsA5 : forall L ids (P : Z * Z -> Prop),
  (forall b blk, In b ids -> L b = Some blk -> P (ArmStmtSA.ab3_addr blk, ArmStmtSA.ab3_addr blk + ArmStmtSA.ab3_size blk)) ->
  Forall P (ZdDeflRepA.blk_ivlsA L ids).
Proof.
  intros L ids P. unfold ZdDeflRepA.blk_ivlsA.
  induction ids as [|b ids IH]; intros H; cbn [flat_map]; [constructor|].
  apply Forall_app. split.
  - destruct (L b) as [blk|] eqn:E; [constructor; [exact (H b blk (or_introl eq_refl) E)| constructor]| constructor].
  - apply IH. intros b' blk' Hb' E'. exact (H b' blk' (or_intror Hb') E').
Qed.

Lemma wd_disjoint_from_above : forall W a n B, Forall (fun iv : Z * Z => B <= fst iv) W -> a + n <= B ->
  disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros a n B FW H; cbn [disjoint_from]; [exact I|].
  apply Forall_cons_iff in FW as [F1 F2]. cbn [fst] in F1. split; [lia| exact (IH a n B F2 H)].
Qed.

Lemma wd_aef_cells_munch : forall W m m' (d : DS), aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d -> munch W m m' ->
  wmono psegsAS m m' -> Forall (fun iv : Z * Z => AddrAS.img_hi <= fst iv) W -> aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d.
Proof.
  intros W m m' d (E1 & E2 & E3 & rest & RL & E4) MU WM FW. unfold PAEF_BLOCK, PAEF_EXT in *.
  split; [eapply rw_cells_transport; [exact E1| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E2| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  split; [eapply rw_cells_transport; [exact E3| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)];
          cbn [cells_size csize Nat.add]; lia|].
  exists rest. split; [exact RL|].
  eapply rw_cells_transport; [exact E4| exact MU| exact WM| apply (wd_disjoint_from_above W _ _ _ FW)].
  
  match goal with |- context [Z.of_nat (cells_size ?cs)] => change (Z.of_nat (cells_size cs)) with 4096 end. lia.
Qed.

Section TuneCall.
  Context {rc : runConstT}.
  Variable srep_infA : mem -> (N -> option ablk3) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.
  Variable trepA : mem -> zt -> list ablk3 -> (Z -> option Z) -> Prop.
  Variable tfpA : zt -> list ablk3 -> (Z -> option Z) -> Z -> Prop.
  Variable AI : AMalloc_iface.AMallocIface.
  #[local] Abbreviation LIB := (librepA ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
  #[local] Abbreviation LIBH := (librepAH ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).
  #[local] Abbreviation AHEAPa := (AMalloc_iface.AHEAP AI).
  #[local] Abbreviation CI := (AMalloc_iface.aci AI).
  Lemma callpre5 : forall F RNG (d : DS) s m c LA LBL errv HA (slot : N) z ds hn pv lo sp STK (ra : word) (fc : bv 32),
    ArmStmtSA.actx_siteA F -> ArmStmtSA.fpA F RNG -> A_minvA.MemInvAo (LIBH HA) hpA AI F RNG d s m c LA LBL errv ->
    LibRepA.librepAx ZdRepA.srep_defA srep_infA trepA tfpA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA m d (ArmStmtSA.pws c) LA LBL HA ->
    (slot < 16)%N -> DslBytes.nthN slot (DState.d_h d) DslState.h_empty = {| DslState.h_kind := DslZlib.K_DEF; DslState.h_p := Some (DslZlibS.ZO_def z ds); DslState.h_n := hn |} ->
    DslBytes.nthN slot (ArmStmtSA.pws c) 0 = pv ->
    ArmStmtSA.ac_lo F <= lo -> 16 <= STK -> lo + STK <= sp -> ArmStmtSA.ac_sp F - ArmStmtSA.ARM_STACK_A + STK <= sp -> sp <= ArmStmtSA.ac_sp F - 32 -> sp mod 16 = 0 ->
    bv_unsigned ra mod 2 = 0 -> FP.frm0 fc ->
    ZdRepA.srep_defA m (LibRepA.bmapA (DState.d_blocks d) LBL) HA pv z ds
    /\ deflateTune_calleeSA_contract.zd_preA m lo (wz sp) ra fc STK
    /\ deflateTune_calleeSA_contract.stk_apartA (LibRepA.bmapA (DState.d_blocks d) LBL) pv ds lo (wz sp)
    /\ deflateTune_calleeSA_contract.zd_fpA RNG m (LibRepA.bmapA (DState.d_blocks d) LBL) pv ds (wz sp) STK
    /\ (exists bi, In bi (A_hsiteS.pay_arenaA LA) /\ pv = ArmStmtSA.ab3_addr bi + 16 /\ 16 + 112 <= ArmStmtSA.ab3_size bi).
  Proof.
    intros F RNG d s m c LA LBL errv HA slot z ds hn pv lo sp STK ra fc AOK FP MO LX SLT NTH PWS LO1 S16 LSP SPW SPS SP16 RA FC.
    pose proof MO as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MI & STK0
                      & AUX & RT & SZS & SW & SZV & GS & VH & PEN).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & _).
    pose proof FP as (FSTK & FSTKS & FIMG & FIMGS & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof TOP as TOP0.
    unfold ARM_STACK_A in *.
    pose proof LX as (_ & (_ & SLOTS) & _).
    assert (HI : (N.to_nat slot < 16)%nat) by lia.
    pose proof (SLOTS (N.to_nat slot) HI) as SR. rewrite <- !nthN_nth, NTH, PWS in SR.
    unfold slot_repA in SR. cbn [h_kind h_p h_n kind_ofA] in SR. destruct SR as (_ & _ & ILA & SRD).
    pose proof ILA as (bi & Hbi & Epv & Hni).
    assert (HbiL : In bi (ac_lb F ++ LA ++ LBL))
      by (apply in_or_app; right; apply in_or_app; left; apply pay_arena_InA5; exact Hbi).
    pose proof (blkA_range AI _ _ _ F LA LBL m bi HP HbiL) as (BR1 & BR2 & BR3).
    assert (BLB : forall b blk, In b (def_blksA ds) -> bmapA (d_blocks d) LBL b = Some blk ->
                  In blk (ac_lb F ++ LA ++ LBL)).
    { intros b blk Hb E. apply in_or_app; right; apply in_or_app; right.
      exact (LibRepAP.bmapA_In _ _ _ _ E). }
    assert (SLC : forall b, In b (ac_lb F ++ LA ++ LBL) -> forall P n, ab3_addr b <= P -> P + n <= ab3_addr b + ab3_size b ->
                  0 < n ->
                  shz psegsAS m P n /\ Callee6a.asan_win m P n
                  /\ ExecF.rng RNG P n
                  /\ CalleeF6a.win_shad_rng RNG P n).
    { intros [[pb Ab] kb] Hb P n X1 X2 X3. unfold ab3_addr, ab3_size in X1, X2. cbn [fst snd] in X1, X2.
      exact (BlkFactsKA.blk_factsK AI _ _ _ _ m pb Ab kb P n HP (In_LBa_l _ _ _ _ Hb) X1 X2 X3). }
    split; [exact SRD|].
    split.
    { unfold deflateTune_calleeSA_contract.zd_preA. rewrite unsigned_lit by lia.
      split; [exact MI|]. split; [exact RT|].
      split.
      { destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK0 ltac:(lia)) as [X _].
        exact (proj2 (stk_split psegsAS m (ac_lo F) lo sp X ltac:(lia))). }
      split; [lia|]. split; [lia|]. split; [unfold HIGHMEM_LO in *; lia|]. split; [lia|]. split; [exact SP16|].
      split; [| split; [exact RA| exact FC]].
      unfold stk_shz0 in *. eapply (ShadowKitA.shz0_sub psegsAS m (ac_sp F - ARM_STACK_A) ARM_STACK_A);
        [unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| unfold ARM_STACK_A; lia| exact SZS]. }
    split.
    { unfold deflateTune_calleeSA_contract.stk_apartA, deflateTune_calleeSA_contract.strm_ivlsA.
      rewrite unsigned_lit by lia. constructor.
      - cbn [fst snd]. right. unfold ab3_addr, ab3_size in *. lia.
      - apply blk_ivlsA5. intros b blk Hb E. cbn [fst snd]. right.
        pose proof (blkA_range AI _ _ _ F LA LBL m blk HP (BLB b blk Hb E)) as (_ & _ & X). lia. }
    split.
    { unfold deflateTune_calleeSA_contract.zd_fpA. rewrite unsigned_lit by lia.
      split; [exact FIMG|]. split; [exact FIMGS|].
      split; [eapply ExecF.rng_sub; [exact FSTK| lia| lia]|].
      split.
      - intros P n X1 X2 X3. apply (SLC bi HbiL P n); [unfold ab3_addr, ab3_size in *; lia| unfold ab3_addr, ab3_size in *; lia| exact X3].
      - intros b blk Hb E P n X1 X2 X3. apply (SLC blk (BLB b blk Hb E) P n X1 X2 X3). }
    exact ILA.
  Qed.
  
  Lemma callframe5 : forall F RNG s LA LBL m m' (X : Z -> Prop) (W : list (Z * Z)) lo sp,
    ArmStmtSA.actx_siteA F -> AHEAPa (ArmStmtSA.ac_L F) RNG (ModelA.psa_m s) (A_minvA.LBa F LA LBL) m ->
    Frame.munch (W ++ [(lo, sp)]) m m' -> Frame.wmono DASImg.psegsAS m m' ->
    Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> X a) W -> ArmStmtSA.ac_lo F <= lo -> sp <= ArmStmtSA.ac_sp F ->
    forall a, 0 <= a < 2^64 ->
      AMalloc_iface.aclient_addr CI (A_minvA.LBa F LA LBL) sp a -> ~ X a ->
      m' (Mem.wa a) = m (Mem.wa a) /\ (wview DASImg.psegsAS m (Mem.wa a) <> None -> wview DASImg.psegsAS m' (Mem.wa a) <> None).
  Proof.
    intros F RNG s LA LBL m m' X W lo sp AOK HP MU WM FW LO1 SPS a Ha HC NX.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    split; [| intros Y; exact (WM _ Y)].
    apply MU. rewrite Mem.wa_unsigned by lia. apply outside_app5.
    - clear - FW NX. induction FW as [|[l h] W' H1 _ IH]; cbn [outside]; [exact I|].
      split; [intros R; exact (NX (H1 a R))| exact IH].
    - cbn [outside]. split; [| exact I]. intros R.
      unfold AMalloc_iface.aclient_addr in HC.
      destruct HC as [H|[(iv & Hiv & Hr)|[(b & Hb & Hr)|(a' & Ha' & ->)]]].
      + lia.
      + pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
        unfold ABase.AIMG_HI, HIGHMEM_LO in *. lia.
      + pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hb) as (_ & _ & X1).
        lia.
      + assert (A47 : 0 <= a' < 2^47).
        { destruct Ha' as [X1|[(iv & Hiv & Hr)|(cls & FA & fn & Hin & Hr)]]; [lia| |].
          - pose proof (AMalloc_iface.AI_aci_img AI iv Hiv) as X1.
            pose proof (AMalloc_iface.AI_aci_lo AI iv Hiv) as X2.
            unfold ABase.AIMG_HI in *. lia.
          - pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ HP Hin) as (X1 & _ & X2).
            cbn in X1, X2. unfold ABase.AIMG_HI in *. lia. }
        unfold AsanEmbed.shad, AsanEmbed.ASHOFF in R.
        rewrite Z.shiftr_div_pow2 in R by lia. change (2 ^ 3) with 8 in R. unfold HIGHMEM_LO in *.
        clear - R A47 ALO AL LO1. Z.div_mod_to_equations. lia.
  Qed.
  
  Lemma callheap5 : forall F RNG s LA LBL m m' (W : list (Z * Z)) lo sp,
    ArmStmtSA.actx_siteA F -> AHEAPa (ArmStmtSA.ac_L F) RNG (ModelA.psa_m s) (A_minvA.LBa F LA LBL) m ->
    Frame.munch (W ++ [(lo, sp)]) m m' -> Frame.wmono DASImg.psegsAS m m' ->
    Forall (fun iv : Z * Z => exists b, In b (LA ++ LBL) /\ ArmStmtSA.ab3_addr b <= fst iv /\ snd iv <= ArmStmtSA.ab3_addr b + ArmStmtSA.ab3_size b) W ->
    ArmStmtSA.ac_lo F <= lo <= sp -> sp <= ArmStmtSA.ac_sp F ->
    AHEAPa (ArmStmtSA.ac_L F) RNG (ModelA.psa_m s) (A_minvA.LBa F LA LBL) m'.
  Proof.
    intros F RNG s LA LBL m m' W lo sp AOK HP MU WM FW LO1 SPS.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    eapply (AMalloc_iface.AI_frame AI); [exact HP| exact MU| exact WM|].
    apply Forall_app. split.
    - eapply Forall_impl; [| exact FW]. intros [l h] (b & Hb & B1 & B2). cbn [fst snd] in *.
      unfold AMalloc_iface.aclient_range. right; left.
      exists (to_ablock b). split; [apply In_LBa_l; apply in_or_app; right; exact Hb|].
      destruct b as [[pb Ab] kb]. unfold ab3_addr, ab3_size in *. cbn in *. lia.
    - constructor; [| constructor]. cbn [fst snd].
      unfold AMalloc_iface.aclient_range,
        AMalloc_iface.aclient_app_range. left. left. unfold ARM_STACK_A in *. lia.
  Qed.

End TuneCall.
