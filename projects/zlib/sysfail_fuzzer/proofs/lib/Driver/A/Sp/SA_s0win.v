(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpInv. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpPresSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitBSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitSSA.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import SegBaseSA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ASpKitFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require SA_s0kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require LiaFastL.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
Local Notation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).



Definition win_S0 (F : actxA) (W : list (Z * Z)) : Prop :=
  Forall (fun iv : Z * Z =>
            (V_A F <= fst iv /\ snd iv <= V_A F + SA_V_SIZE)
            \/ (ac_lo F <= fst iv /\ snd iv <= ac_sp F)
            \/ (shadow_of (ac_lo F) <= fst iv /\ snd iv <= shadow_of (ac_sp F))
            \/ (ac_fr F + 816 <= fst iv /\ snd iv <= ac_fr F + 1056)
            \/ (shadow_of (ac_fr F) + 102 <= fst iv /\ snd iv <= shadow_of (ac_fr F) + 132)
            \/ (RSTDOUT <= fst iv /\ snd iv <= RSTDOUT + 232)
            \/ (RSTDOUT_BUF <= fst iv /\ snd iv <= RSTDOUT_BUF + 1024)) W.

Lemma disjoint_from_S0 : forall F W A k, win_S0 F W ->
  (A + k <= V_A F \/ V_A F + SA_V_SIZE <= A) -> (A + k <= ac_lo F \/ ac_sp F <= A) ->
  (A + k <= shadow_of (ac_lo F) \/ shadow_of (ac_sp F) <= A) -> (A + k <= ac_fr F + 816 \/ ac_fr F + 1056 <= A) ->
  (A + k <= shadow_of (ac_fr F) + 102 \/ shadow_of (ac_fr F) + 132 <= A) ->
  (A + k <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + k <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A k.
Proof.
  intros F W A k HW H1 H2 H3 H4 H5 H6 H7. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

 
Lemma stk_shz0_joinS : forall W m m' SP k,
  0 < k < ARM_STACK_A -> k mod 8 = 0 -> SP mod 8 = 0 -> ARM_STACK_A <= SP -> SP <= 2^47 ->
  stk_shz0 psegsAS m SP ARM_STACK_A -> munch W m m' ->
  disjoint_from W (shadow_of (SP - ARM_STACK_A)) (Z.of_nat (nshz (SP - ARM_STACK_A) (ARM_STACK_A - k))) ->
  stk_shz0 psegsAS m' SP k -> stk_shz0 psegsAS m' SP ARM_STACK_A.
Proof.
  intros W m m' SP k K0 K8 S8 SA S47 Z0 MU DJ Z1. unfold stk_shz0 in *.
  assert (E : shz0 psegsAS m' (SP - ARM_STACK_A) ((ARM_STACK_A - k) + k)).
  { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_app;
      [lia| lia| lia| unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia
                     | unfold ARM_STACK_A in *; Z.div_mod_to_equations; lia| lia| |].
    - eapply shz0_munchA; [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.ShadowKitA.shz0_sub; [| | | | | exact Z0]| exact MU| exact DJ];
        lia.
    - replace (SP - ARM_STACK_A + (ARM_STACK_A - k)) with (SP - k) by lia. exact Z1. }
  replace ((ARM_STACK_A - k) + k) with ARM_STACK_A in E by lia. exact E.
Qed.

Section KitS0.
  Context {rc : runConstT}.
  Local Notation mem := (word -> option byte).

   
  Lemma stk_wmono_hiS : forall (m m' : mem) lo hi, stk psegsAS m lo hi -> wmono psegsAS m m' -> AddrAS.img_hi <= lo ->
    stk psegsAS m' lo hi.
  Proof.
    intros m m' lo hi (S0 & S1 & S2) WM HI. split; [exact S0|]. split; [exact S1|].
    intros a Ha. destruct (S2 a Ha) as (WV & b & Hb). pose proof (WM _ WV) as WV'.
    split; [exact WV'|].
    rewrite ref_mrd_overlay by (rewrite Mem.wa_unsigned by lia; lia).
    rewrite ref_wview_overlay in WV' by (rewrite Mem.wa_unsigned by lia; lia).
    destruct (m' (Mem.wa a)) as [b'|]; [eexists; reflexivity| contradiction].
  Qed.

   
  Definition lay_S0 (F : actxA) : Prop :=
    ac_fr F mod 32 = 0 /\ AddrAS.img_hi <= ac_fr F /\ ac_fr F + 2048 <= ac_lo F /\ ATOP + 4096 <= ac_lo F
    /\ ac_lo F + ARM_STACK_A <= ac_sp F /\ ac_sp F <= ac_ab F /\ ac_ab F <= 2^47 /\ ac_sp F mod 32 = 0
    /\ ((0 <= ac_fr F /\ ac_fr F + 2048 <= SHB) \/ (HIGHMEM_LO <= ac_fr F /\ ac_fr F + 2048 <= 2^47)).

  #[local] Ltac layS L F := pose proof L as (LF32 & LF0 & LFL & LAL & LLS & LSA & LA47 & LS32 & LFA);
    pose proof (@ATOP_lo rc); pose proof (@ATOP_hi rc);
    pose proof (div8_bounds (ac_fr F)); pose proof (div8_bounds (ac_lo F)); pose proof (div8_bounds (ac_sp F));
    unfold ARM_STACK_A in LLS.
  #[local] Ltac djS HW := eapply disjoint_from_S0; [exact HW| | | | | | |];
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ length];
    unfold V_A, SA_V_OFF, SA_V_SIZE, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS, HIGHMEM_LO, amem_rng in *;
    rewrite ?shadow_of_div in *; unfold SHB in *; lia.

   
  Lemma rt_cellsA_S0 : forall F W m m', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m -> munch W m m' ->
    wmono psegsAS m m' -> win_S0 F W -> lay_S0 F -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m'.
  Proof.
    intros F W m m' RT MU WM HW L. layS L F.
    revert RT. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_asan_mem,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.A_UARGOT,
      shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
    intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
    #[local] Ltac rwS H HW MU WM := eapply rw_cells_transport; [exact H| exact MU| exact WM| djS HW].
    #[local] Ltac clS H HW MU := eapply cell_munchA; [exact MU| djS HW| lia| cbn; lia| exact H].
    split; [split; [rwS S1 HW MU WM| rwS S2 HW MU WM]|]. split; [rwS U1 HW MU WM|]. split; [rwS U2 HW MU WM|].
    split; [split; [clS M1 HW MU| split; [clS M2 HW MU| split; [clS M3 HW MU| clS M4 HW MU]]]|].
    split; [rwS L1 HW MU WM| rwS L2 HW MU WM].
  Qed.

  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  Local Notation CI := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI).

  

  Lemma BaseSA_munch_S0 : forall F RNG d st st' m m' W,
    BaseSA F RNG d st m -> munch W m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' -> win_S0 F W -> lay_S0 F ->
    stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A -> stdout_file m' (psa_so st') ->
    ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP ->
    ((OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS)
     \/ (HIGHMEM_LO <= ab3_addr (ac_buf F) /\ ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ATOP)) ->
    (ab3_addr (ac_buf F) + ab3_size (ac_buf F) <= ac_fr F \/ ac_fr F + 2048 <= ab3_addr (ac_buf F)) ->
    BaseSA F RNG d st' m'.
  Proof.
    intros F RNG d st st' m m' W (AFC0 & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI & STK & AUX & RTC & SZ0 & SW
                                  & GLOB & PENV & SYS & SBUF) MU WM MI' HW L SZ' SO' B2 B3 B4.
    layS L F.
     
    assert (DS : forall P len, 0 <= P -> 0 < len -> P + len <= AddrAS.img_hi ->
                   disjoint_from W (shadow_of P) (Z.of_nat (nshz P len))).
    { intros P len P0 L0 PL. rewrite nshz_val by lia. pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
      djS HW. }
    assert (SZT : forall P len, shz0 psegsAS m P len -> 0 <= P -> 0 < len -> P + len <= AddrAS.img_hi -> shz0 psegsAS m' P len)
      by (intros P len HZ P0 L0 PL; eapply shz0_munchA; [exact HZ| exact MU| apply DS; lia]).
    assert (SZU : forall P len, shz psegsAS m P len -> 0 <= P -> 0 < len -> P + len <= AddrAS.img_hi -> shz psegsAS m' P len).
    { intros P len (r & LAST & U) P0 L0 PL. exists r. split; [exact LAST|]. unfold u8ro in *.
      eapply bytes_at_munchD; [exact U| exact MU|]. unfold shz_bytes. rewrite length_app, repeat_length. cbn [length].
      pose proof (nshz_pos P len P0 L0). replace (Z.of_nat (Nat.pred (nshz P len) + 1)) with (Z.of_nat (nshz P len)) by lia.
      apply DS; lia. }
    split.
    { destruct AFC0 as (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [eapply rw_cells_munchD; [exact A1| exact MU| djS HW]|].
      split; [eapply rw_cells_munchD; [exact A2| exact MU| djS HW]|].
      split; [eapply rw_cells_munchD; [exact A3| exact MU| djS HW]|].
      exists rest. split; [exact LR|].
      eapply rw_cells_munchD; [exact A4| exact MU|].
      match goal with |- context [Z.of_nat (cells_size ?cs)] =>
        replace (Z.of_nat (cells_size cs)) with 4096 by (vm_compute; reflexivity) end.
      djS HW. }
    split; [exact SO'|].
    split; [eapply bytes_at_munchD; [exact PAY| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djS HW|].
    split; [eapply bytes_at_munchD; [exact CFG| exact MU|]; unfold to_bytes, Prelim.zlength in *; rewrite length_map; djS HW|].
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [unfold RERRNO_A in *; eapply rw_cells_munchD; [exact ERR| exact MU| djS HW]|].
    split; [destruct SPC as [U1 U2]; unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *;
            split; eapply rw_cells_munchD; [exact U1| exact MU| djS HW| exact U2| exact MU| djS HW]|].
    split; [exact MI'|].
    split; [eapply stk_wmono_hiS; [exact STK| exact WM| lia]|].
    split.
    { destruct AUX as (av & auxvs & auxr & rnd & C1 & BA1 & BA2 & AT & BA & R1 & BR & R2 & XS).
      exists av, auxvs, auxr, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_munchD; [exact C1| exact MU| djS HW].
      - eapply bytes_at_munchD; [exact BA1| exact MU| djS HW].
      - eapply bytes_at_munchD; [exact BA2| exact MU| djS HW].
      - repeat (split; [assumption|]). exact XS. }
    split; [eapply rt_cellsA_S0; eassumption|].
    split; [exact SZ'|].
    split; [unfold stk_shw, shw in *; eapply wr_at_transport; [exact SW| exact WM]|].
    split.
    {  
      destruct GLOB as ((GT & GW1 & GW2 & GW3) & GS & GW).
      split; [split|split].
      - apply Forall_forall. intros g Ig. rewrite Forall_forall in GT.
        pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.GlobShzA.asan_globals_rowsA as RW. rewrite Forall_forall in RW.
        destruct (RW g Ig) as (R1 & R2 & R3 & R4). destruct (GT g Ig) as [Rg|Hz]; [left; exact Rg| right].
        apply SZU; [exact Hz| lia| lia| lia].
      - unfold shw in *. split; [eapply wr_at_transport; [exact GW1| exact WM]|].
        split; [eapply wr_at_transport; [exact GW2| exact WM]| eapply wr_at_transport; [exact GW3| exact WM]].
      - unfold glob_stat_shzSA in *.
        unfold PAEF_BLOCK, PAEF_EXT, PAEF_EXT_MAX, RERRNO_A in *.
        repeat match goal with H : _ /\ _ |- _ => destruct H end.
        repeat (lazymatch goal with |- _ /\ _ => split end).
        all: first [ eapply SZU; [eassumption| lia| lia| lia] | eapply SZT; [eassumption| lia| lia| lia]
                   | eapply SZT; [eassumption| (vm_compute; congruence) ..] ].
      - unfold shw in *. eapply wr_at_transport; [exact GW| exact WM]. }
    split.
    { destruct PENV as [PM PR]. split; [| exact PR].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.SA_s0kit.penvA_m_munch; [exact PM| exact MU| exact WM| | | | | |];
        [unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe; repeat split| ..];
        lazymatch goal with |- disjoint_from _ ?A ?k =>
          let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
        djS HW. }
    split.
    { eapply sys_cells_munchSA; [exact SYS| exact MU|].
      lazymatch goal with |- disjoint_from _ ?A ?k =>
        let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
      djS HW. }
    eapply sbufs_cellsA_munch; [exact SBUF| exact MU| | | |];
      lazymatch goal with |- disjoint_from _ ?A ?k =>
        let a := eval vm_compute in A in let b := eval vm_compute in k in change k with b; change A with a end;
      djS HW.
  Qed.

  

  Lemma sprivSA_munch_S0 : forall F SPE k s sv m m' W,
    sprivSA F SPE k s sv m -> munch W m m' -> wmono psegsAS m m' -> win_S0 F W -> lay_S0 F ->
    ac_sp F <= SPE -> SPE <= 2^47 ->
    (exists line, rw_cells psegsAS m' (ac_fr F + SA_TR_LINE) [CB 240 line]) ->
    rw_cells psegsAS m' (shadow_of (ac_fr F) + SA_TR_SH_TL) sa_tr_sh_tl_cells ->
    sprivSA F SPE k s sv m'.
  Proof.
    intros F SPE k s sv m m' W ((X & sh & sn & st & pad & S1) & (padc & EP & S2) & FK & SZ & SW) MU WM HW L SP1 SP3 LN K8'.
    layS L F.
    destruct FK as (K1 & (j1 & K2) & (j2 & K3) & (ln & K4) & (j3 & K5) & K6 & K7 & K8).
    pose proof fk_fsize_trSA as FS.
    unfold sprivSA, fkprivSA. split; [| split; [| split; [| split]]].
    - exists X, sh, sn, st, pad. eapply rw_cells_munchD; [exact S1| exact MU| djS HW].
    - exists padc. split; [exact EP|]. eapply rw_cells_munchD; [exact S2| exact MU|].
      unfold SA_TR_FRAME, SA_TR_SAVES. djS HW.
    - rewrite FS in *. unfold SA_TR_LINE, SA_TR_LINE_SZ, SA_TR_SH_TL in *.
      split; [eapply rw_cells_munchD; [exact K1| exact MU|];
              match goal with |- disjoint_from _ _ (Z.of_nat (cells_size ?cs)) =>
                let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                replace (Z.of_nat (cells_size cs)) with n by (vm_compute; reflexivity) end; djS HW|].
      split; [exists j1; eapply rw_cells_munchD; [exact K2| exact MU| djS HW]|].
      split; [exists j2; eapply rw_cells_munchD; [exact K3| exact MU| djS HW]|].
      split; [exact LN|].
      split; [exists j3; eapply rw_cells_munchD; [exact K5| exact MU| djS HW]|].
      split; [eapply rw_cells_munchD; [exact K6| exact MU| djS HW]|].
      split; [eapply rw_cells_munchD; [exact K7| exact MU|];
              match goal with |- disjoint_from _ _ (Z.of_nat (cells_size ?cs)) =>
                let n := eval vm_compute in (Z.of_nat (cells_size cs)) in
                replace (Z.of_nat (cells_size cs)) with n by (vm_compute; reflexivity) end; djS HW|].
      exact K8'.
    - eapply shz0_munchA; [exact SZ| exact MU|].
      unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      pose proof (div8_bounds (ac_sp F + (SPE - ac_sp F) - 1)).
      djS HW.
    - unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
  Qed.

  Local Notation FK5 F := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F)
                             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC)).

  

  Lemma AHEAP_frame_S0 : forall F L RNG st m m' W,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegsAS m m' -> win_S0 F W -> lay_S0 F -> In (FK5 F) (ac_fk F) ->
    (exists iv, In iv CI /\ fst iv <= RSTDOUT /\ RSTDOUT + 232 <= snd iv) ->
    (exists iv, In iv CI /\ fst iv <= RSTDOUT_BUF /\ RSTDOUT_BUF + 1024 <= snd iv) ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI L RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m'.
  Proof.
    intros F L RNG st m m' W HP MU WM HW LY FK ACF ACB. layS LY F.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in FK.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
    eapply Forall_impl; [| exact HW]. intros [l h] X. cbn in X |- *.
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range,
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_app_range.
    assert (INF : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock
                        (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABFake SA_TR_FKC) (ac_fr F) 2048)
                     (map to_ablock (ac_lb F) ++ ac_fk F)) by (apply in_or_app; right; exact FK).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
    destruct X as [X|[X|[X|[X|[X|[X|X]]]]]].
    - left. right. right. exists SA_TR_FKC, (ac_fr F), 2048. split; [exact INF|]. unfold V_A, SA_V_OFF, SA_V_SIZE in X. lia.
    - left. left. lia.
    - right. right. left. rewrite !shadow_of_div in X. unfold SHB in X. lia.
    - left. right. right. exists SA_TR_FKC, (ac_fr F), 2048. split; [exact INF| lia].
    - right. right. right. right. exists SA_TR_FKC, (ac_fr F), 2048. split; [exact INF|].
      rewrite !shadow_of_div in X. unfold SHB in X. Z.div_mod_to_equations. lia.
    - left. right. left. destruct ACF as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
    - left. right. left. destruct ACB as (iv & I1 & I2 & I3). exists iv. split; [exact I1| lia].
  Qed.

   
  Lemma presFA_S0 : forall F SPE m m' W RNG st,
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI (ac_L F) RNG st (map to_ablock (ac_lb F) ++ ac_fk F) m ->
    munch W m m' -> wmono psegsAS m m' -> win_S0 F W -> lay_S0 F -> In (FK5 F) (ac_fk F) ->
    (forall b, In b (ac_fk F) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b)
                 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size b)) ->
    presFA AI F (winFSA F SPE) m m'.
  Proof.
    intros F SPE m m' W RNG st HP MU WM HW LY FK FKA a Ha HC. split; [| intros X; apply WM; exact X].
    layS LY F.
    apply MU. rewrite Mem.wa_unsigned by lia.
    assert (OUT : (a + 1 <= V_A F \/ V_A F + SA_V_SIZE <= a) -> (a + 1 <= ac_lo F \/ ac_sp F <= a) ->
                  (a + 1 <= shadow_of (ac_lo F) \/ shadow_of (ac_sp F) <= a) -> (a + 1 <= ac_fr F + 816 \/ ac_fr F + 1056 <= a) ->
                  (a + 1 <= shadow_of (ac_fr F) + 102 \/ shadow_of (ac_fr F) + 132 <= a) ->
                  (a + 1 <= RSTDOUT \/ RSTDOUT + 232 <= a) -> (a + 1 <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= a) -> outside W a).
    { intros O1 O2 O3 O4 O5 O6 O7. eapply (disjoint_outside' W a 1); [eapply disjoint_from_S0; eassumption| lia]. }
    unfold aclientA, winFSA in HC.
    change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in HC, FK.
    unfold V_A, SA_V_OFF, SA_V_SIZE in OUT.
    destruct HC as [[HC1 HC2]|[(b & Hb & Hr)|[(b & Hb & Hr & NW)|[[Hi NA]|(a' & Ha' & NW & ->)]]]].
    - apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - destruct b as [[p A] n]. unfold ab3_addr, ab3_size in Hr. cbn [fst snd] in Hr.
      assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A n)
                      (map to_ablock (ac_lb F) ++ ac_fk F)).
      { apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (_ & ABR & _).
      destruct ABR as (ABK & _ & ATP & _).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ HP IN
                    (in_or_app _ _ _ (or_intror FK)) ltac:(discriminate)) as DJ.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in DJ.
      change (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_TR_FKC) with 2048 in DJ.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in ABK.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - pose proof (FKA _ Hb) as FKb.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in FKb.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    - destruct Hi as (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI1.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI1. unfold alib_w, A_DSLC_LO, A_DSLC_HI in NA.
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO in *; lia.
    -  
      assert (A' : (ac_sp F <= a' < 2^47) \/ ((AddrAS.img_hi <= a' /\ a' + 1 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS) \/ (HIGHMEM_LO <= a' /\ a' < ATOP))).
      { destruct Ha' as [X|(b & Hb & Hr)]; [left; exact X|]. pose proof (FKA _ Hb) as FKb.
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI, HIGHMEM_LO in FKb |- *. right. lia. }
      pose proof (div8_bounds a'). pose proof (div8_bounds ATOP).
      apply OUT; rewrite ?shadow_of_div; unfold SHB, HIGHMEM_LO, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.KLS in *; try lia.
  Qed.
End KitS0.
