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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowWrA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require Stdio_kit StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS AstrOk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ASpPresSA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.

 
Local Ltac cdec1 := let X := fresh "X" in intro X; vm_compute in X; discriminate X.
Local Ltac cdec := first [ cdec1 | (vm_compute; reflexivity) | (left; cdec1) | (right; cdec1) ].

Lemma io_in_imgA : 0 <= AddrAS.img_lo /\ AddrAS.img_lo <= AddrAS.d_sc_io /\ AddrAS.d_sc_io + 32769 <= AddrAS.img_hi.
Proof. split; [cdec| split; cdec]. Qed.
Lemma io_in_dslcA : A_DSLC_LO <= AddrAS.d_sc_io /\ AddrAS.d_sc_io + 32769 <= A_DSLC_HI.
Proof. split; cdec. Qed.
Lemma img_below_shbA : AddrAS.img_hi <= SHB.
Proof. cdec. Qed.
Lemma shb_lowA : SHB + 17592186044416 + 4096 <= 0x7fff7f800000.
Proof. cdec. Qed.
Lemma io_apart_lrsA :
  (AddrAS.d_sc_io + 32769 <= AddrAS.d_fa_ready \/ AddrAS.d_sc_win + 32 <= AddrAS.d_sc_io)
  /\ (AddrAS.d_sc_io + 32769 <= AddrAS.d_dsl_alloc_armed \/ AddrAS.d_dsl_alloc_armed + 32 <= AddrAS.d_sc_io)
  /\ AddrAS.d_sc_win + 32 <= AddrAS.img_hi /\ AddrAS.d_dsl_alloc_armed + 32 <= AddrAS.img_hi.
Proof. split; [cdec| split; [cdec| split; cdec]]. Qed.
Lemma strs_below_ioA : AddrAS.f__start <= AddrAS.d_sc_io /\ AddrAS.f__start <= AddrAS.img_hi.
Proof. split; cdec. Qed.

Section MinvcIoSA.
  Context {rc : runConstT}.
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.
  #[local] Abbreviation AHEAPa := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AHEAP AI).

  Hypothesis LR_FRAME_S : forall m m' d ps LA LBL, librep m d ps LA LBL ->
      (forall a, 0 <= a < 2^64 ->
         ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_fa_ready <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_sc_win + 32)
          \/ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_dsl_alloc_armed <= a < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AddrAS.d_dsl_alloc_armed + 32)
          \/ (exists a', ((exists b, In b LBL /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b) \/ (exists b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.lib_arenaA LA) /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b <= a' < OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_addr b + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ArmStmtSA.ab3_size b)) /\ a = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ShadowA.shadow_of a')) ->
         m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) = m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) /\ (wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None -> wview OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.DASImg.psegsAS m' (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa a) <> None)) ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.arena_blocks_ofA d LA -> librep m' d ps LA LBL.

  Hypothesis GS_FRAME : forall m m', glob_shzSA m ->
    (forall a, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI) a ->
       m' (wa (shadow_of a)) = m (wa (shadow_of a))
       /\ (wview psegsAS m (wa (shadow_of a)) <> None -> wview psegsAS m' (wa (shadow_of a)) <> None)) ->
    glob_shzSA m'.

  Hypothesis ACI_DSLC : exists iv, In iv (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aci AI)
                                   /\ fst iv <= A_DSLC_LO /\ A_DSLC_HI <= snd iv.

  Lemma ablk_above_imgA : forall lo hi, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk lo hi -> AddrAS.img_hi <= lo /\ hi <= ATOP.
  Proof.
    intros lo hi [[H1 H2]|[H1 H2]].
    - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in H1. split; [exact H1|].
      eapply Z.le_trans; [exact H2|]. eapply Z.le_trans; [| exact (@ATOP_lo rc)]. cdec.
    - split; [| exact H2]. eapply Z.le_trans; [| exact H1]. cdec.
  Qed.

  Lemma blk_rangeSA : forall L RNG st F LA LBL m b, AHEAPa L RNG st (LBa F LA LBL) m -> In b (ac_lb F ++ LA ++ LBL) ->
    AddrAS.img_hi <= ab3_addr b /\ 1 <= ab3_size b /\ ab3_addr b + ab3_size b <= ATOP.
  Proof.
    intros L RNG st F LA LBL m [[p A] n] HP Hb.
    assert (IN : In (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.mkABlock (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ABHeap p) A n)
                    (LBa F LA LBL)).
    { unfold LBa. apply in_or_app. left. apply in_map_iff. exists (p, A, n). split; [reflexivity| exact Hb]. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_block AI _ _ _ _ _ p A n HP IN) as (NB & ABR & _).
    destruct ABR as (ABK & N0 & ATP & _). destruct (ablk_above_imgA _ _ ABK) as (L1 & L2).
    unfold ab3_addr, ab3_size. cbn [fst snd]. lia.
  Qed.

  Section Frames.
    Variables (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (s : PStateA)
      (LA LBL : list ablk3) (m m' : mem) (sp k : Z).
    Hypothesis AOK : actx_siteA F.
    Hypothesis HP : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m.
    Hypothesis K0 : 0 <= k.
    Hypothesis KLO : ac_lo F + 4096 <= sp - k.
    Hypothesis KSP : sp <= ac_sp F.
    Hypothesis MU : munch [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] m m'.
    Hypothesis WM : wmono psegsAS m m'.

    #[local] Ltac afacts :=
      pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR);
      pose proof (@ATOP_lo rc) as AL; pose proof (@ATOP_hi rc) as AH;
      pose proof io_in_imgA as (SIN & SI0 & SI1); pose proof img_below_shbA as SHI; pose proof shb_lowA as SHL;
      assert (P47 : 2^47 = 140737488355328) by reflexivity; assert (P64 : 2^64 = 18446744073709551616) by reflexivity.

     
    Lemma dj_lowSA : forall A n, 0 <= n -> A + n <= ATOP ->
      (A + n <= AddrAS.d_sc_io \/ AddrAS.d_sc_io + 32769 <= A) ->
      disjoint_from [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] A n.
    Proof. intros A n N0 H1 H2. afacts. cbn [disjoint_from]. split; [lia| split; [exact H2| exact I]]. Qed.

     
    Lemma dj_imgSA : forall A n, 0 <= n -> A + n <= AddrAS.img_hi ->
      (A + n <= AddrAS.d_sc_io \/ AddrAS.d_sc_io + 32769 <= A) ->
      disjoint_from [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] A n.
    Proof. intros A n N0 H1 H2. afacts. apply dj_lowSA; [exact N0| lia| exact H2]. Qed.

     
    Lemma dj_hiSA : forall A n, 0 <= n -> AddrAS.img_hi <= A -> A + n <= ATOP ->
      disjoint_from [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] A n.
    Proof. intros A n N0 H1 H2. afacts. apply dj_lowSA; [exact N0| exact H2| right; lia]. Qed.

     
    Lemma dj_aboveSA : forall A n, sp <= A ->
      disjoint_from [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] A n.
    Proof. intros A n H1. afacts. cbn [disjoint_from]. split; [lia| split; [right; lia| exact I]]. Qed.

    Lemma out_hiSA : forall x, AddrAS.img_hi <= x -> x < ATOP ->
      outside [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] x.
    Proof. intros x H1 H2. eapply disjoint_outside; [apply (dj_hiSA x 1); lia| lia]. Qed.

    Lemma shadow_rangeSA : forall a, 0 <= a -> a < 140737488355328 -> AddrAS.img_hi <= shadow_of a /\ shadow_of a + 1 < ATOP.
    Proof.
      intros a H1 H2. afacts. rewrite shadow_of_div.
      assert (Q : a / 8 <= 17592186044416) by (apply Z.div_le_upper_bound; lia).
      assert (Q0 : 0 <= a / 8) by (apply Z.div_pos; lia).
      split; lia.
    Qed.

     
    Lemma dj_shSA : forall P len, 0 <= P -> 0 < len -> P + len <= 140737488355328 ->
      disjoint_from [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] (shadow_of P) (Z.of_nat (nshz P len)).
    Proof.
      intros P len H1 H2 H3. afacts. rewrite nshz_val by lia. rewrite shadow_of_div.
      pose proof (div8_bounds P). pose proof (div8_bounds (P + len - 1)).
      assert (Q : (P + len - 1) / 8 <= 17592186044416) by (apply Z.div_le_upper_bound; lia).
      assert (Q0 : 0 <= P / 8) by (apply Z.div_pos; lia).
      apply dj_hiSA; lia.
    Qed.

    Lemma blk_djSA : forall b A n, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A -> A + n <= ab3_addr b + ab3_size b -> 0 <= n ->
      disjoint_from [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] A n.
    Proof. intros b A n Hb H1 H2 H3. destruct (blk_rangeSA _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3). apply dj_hiSA; lia. Qed.

    Lemma arena_chain_frameSA : forall head ar LA',
      (forall b, In b LA' -> In b LA) -> arena_chain psegsAS m head ar LA' -> arena_chain psegsAS m' head ar LA'.
    Proof.
      intros head ar LA'. revert head LA'.
      induction ar as [|[b t] ar IH]; intros head LA' SUB CH; destruct LA' as [|[[b' A] sz] LA']; cbn in CH |- *; try exact CH.
      destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
      exists next. split.
      - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. cbn [cells_size csize Nat.add].
        assert (HbL : In (b', A, sz) (ac_lb F ++ LA ++ LBL)).
        { apply in_or_app. right. apply in_or_app. left. apply SUB. left. reflexivity. }
        apply (blk_djSA (b', A, sz)); [exact HbL| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia].
      - apply IH; [| exact CH']. intros b0 Hb0. apply SUB. right. exact Hb0.
    Qed.

    Lemma aheap_frameSA : AHEAPa (ac_L F) RNG (psa_m s) (LBa F LA LBL) m'.
    Proof.
      afacts. pose proof io_in_dslcA as (D1 & D2).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_frame; [exact HP| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbv beta; cbn [fst snd];
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_range,
          OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aclient_app_range.
      - left. left. split; lia.
      - left. right. left. destruct ACI_DSLC as (iv & I1 & I2 & I3). exists iv. split; [exact I1| split; lia].
    Qed.

    Lemma librep_frameSA : forall d ps, librep m d ps LA LBL -> arena_blocks_ofA d LA -> librep m' d ps LA LBL.
    Proof.
      intros d ps LR ABO. apply (LR_FRAME_S m m' d ps LA LBL LR); [| exact ABO]. intros a Ha HA.
      split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia. afacts. pose proof io_apart_lrsA as (L1 & L2 & L3 & L4).
      destruct HA as [(b & Hb & Hr)|[(b & Hb & Hr)|[Hd|[Hd|(a' & Ha' & ->)]]]].
      - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Hb).
        destruct (blk_rangeSA _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). apply out_hiSA; lia.
      - assert (HbL : In b (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; left; apply In_lib_arenaA; exact Hb).
        destruct (blk_rangeSA _ _ _ _ _ _ _ _ HP HbL) as (R1 & R2 & R3). apply out_hiSA; lia.
      - eapply disjoint_outside; [apply (dj_imgSA AddrAS.d_fa_ready (AddrAS.d_sc_win + 32 - AddrAS.d_fa_ready)); lia| lia].
      - eapply disjoint_outside; [apply (dj_imgSA AddrAS.d_dsl_alloc_armed 32); lia| lia].
      - assert (HB : exists b, In b (ac_lb F ++ LA ++ LBL) /\ ab3_addr b <= a' < ab3_addr b + ab3_size b).
        { destruct Ha' as [(b & Hb & Hr)|(b & Hb & Hr)]; exists b; split; try exact Hr; apply in_or_app; right; apply in_or_app;
            [right; exact Hb| left; apply In_lib_arenaA; exact Hb]. }
        destruct HB as (b & Hb & Hr). destruct (blk_rangeSA _ _ _ _ _ _ _ _ HP Hb) as (R1 & R2 & R3).
        assert (QQ : AddrAS.img_hi <= shadow_of a' /\ shadow_of a' + 1 < ATOP) by (apply shadow_rangeSA; lia).
        destruct QQ as (Q1 & Q2). apply out_hiSA; lia.
    Qed.

    Lemma aef_cells_frameSA : forall (d : DS), aef_cells psegsAS PAEF_BLOCK PAEF_EXT m d -> aef_cells psegsAS PAEF_BLOCK PAEF_EXT m' d.
    Proof.
      intros d (A1 & A2 & A3 & (rest & LR & A4)). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact A1| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. apply dj_imgSA; cdec.
      - eapply rw_cells_transport; [exact A2| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. apply dj_imgSA; cdec.
      - eapply rw_cells_transport; [exact A3| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. apply dj_imgSA; cdec.
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
        match goal with |- disjoint_from _ _ ?n => replace n with 4096 by reflexivity end.
        apply dj_imgSA; cdec.
    Qed.

    Lemma astdout_ptr_cells_frameSA : astdout_ptr_cells m -> astdout_ptr_cells m'.
    Proof.
      intros [U1 U2]. unfold astdout_ptr_cells, A_GOT_STDOUT, A_STDOUT_CONST in *. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. apply dj_imgSA; cdec.
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM|]. cbn [cells_size csize Nat.add]. apply dj_imgSA; cdec.
    Qed.

    Lemma errno_frameSA : forall errv, rw_cells psegsAS m RERRNO_A [C4 errv] -> rw_cells psegsAS m' RERRNO_A [C4 errv].
    Proof.
      intros errv ERR. eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. cbn [cells_size csize Nat.add].
      apply dj_imgSA; cdec.
    Qed.

    Lemma stdout_file_frameSA : forall so, stdout_file m so -> stdout_file m' so.
    Proof. intros so SO. eapply stdout_file_munchA; [exact SO| exact MU| |]; apply dj_imgSA; cdec. Qed.

    Lemma rt_cells_frameSA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_cellsA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_asan_mem,
        OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.rt_layoutA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.RtCellsA.A_UARGOT,
        shbase_ok, uar_on, ShadowA.A_SHGOT, ShadowA.A_SHVAR, A_UAR.
      intros ((S1 & S2) & U1 & U2 & (M1 & M2 & M3 & M4) & L1 & L2).
      #[local] Ltac rwtS H := eapply rw_cells_transport; [exact H| exact MU| exact WM|]; cbn [cells_size csize Nat.add]; apply dj_imgSA; cdec.
      #[local] Ltac cltS H := eapply cell_munchA; [exact MU| apply dj_imgSA; cdec| cdec| cdec| exact H].
      split; [split; [rwtS S1| rwtS S2]|]. split; [rwtS U1|]. split; [rwtS U2|].
      split; [split; [cltS M1| split; [cltS M2| split; [cltS M3| cltS M4]]]|]. split; [rwtS L1| rwtS L2].
    Qed.

    Lemma rauxv_ok_frameSA : rauxv_okA m (ac_ab F) -> rauxv_okA m' (ac_ab F).
    Proof.
      intros (av & vs & r & rnd & C1 & B1 & B2 & AT & BA & R1 & BR & R2 & XS). afacts.
      exists av, vs, r, rnd. split; [| split; [| split]].
      - unfold RAUXV_CELL in *. eapply rw_cells_transport; [exact C1| exact MU| exact WM|]. cbn [cells_size csize Nat.add].
        apply dj_imgSA; cdec.
      - eapply bytes_at_transport; [exact B1| exact MU| apply dj_aboveSA; lia].
      - eapply bytes_at_transport; [exact B2| exact MU| apply dj_aboveSA; lia].
      - repeat (split; [assumption|]). exact XS.
    Qed.

    Lemma bytes_at_blk_frameSA : forall b A bs, In b (ac_lb F ++ LA ++ LBL) -> ab3_addr b <= A ->
      A + zlength bs <= ab3_addr b + ab3_size b -> bytes_at psegsAS m A bs -> bytes_at psegsAS m' A bs.
    Proof.
      intros b A bs Hb H1 H2 BA. eapply bytes_at_transport; [exact BA| exact MU|].
      eapply blk_djSA; [exact Hb| exact H1| unfold zlength in H2; lia| lia].
    Qed.

    Lemma vat_frameSA : forall c, VAT psegsAS m (V_A F) c -> VAT psegsAS m' (V_A F) c.
    Proof.
      intros c V. afacts. unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|].
      rewrite vcells_size. destruct VLOC0 as (cf0 & INF0 & VSZ0). pose proof (FKA _ INF0) as FK.
      cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_addr OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ab_size] in FK.
      destruct (ablk_above_imgA _ _ FK) as (FKL & FKH).
      apply dj_hiSA; unfold V_A, SA_V_OFF, SA_V_SIZE, VSIZE in *; lia.
    Qed.

    Lemma scratch_frameSA : forall d, scratch_okA m d LA -> scratch_okA m' d LA.
    Proof.
      intros d (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & C1 & C2 & C3 & C4 & J1 & J2 & J3).
      unfold scratch_okA. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (INLA : forall b, In b LA -> In b (ac_lb F ++ LA ++ LBL)) by (intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb).
      assert (I1 : In (p1, A1, 8208) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I2 : In (p2, A2, 16400) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I3 : In (p3, A3, 32784) (ac_lb F ++ LA ++ LBL)) by (apply INLA; rewrite ELA; apply in_or_app; right; cbn; tauto).
      split; [eapply rw_cells_transport; [exact C1| exact MU| exact WM|]; cbn [cells_size csize Nat.add]; apply dj_imgSA; cdec|].
      split; [eapply rw_cells_transport; [exact C2| exact MU| exact WM|]; cbn [cells_size csize Nat.add]; apply dj_imgSA; cdec|].
      split; [eapply rw_cells_transport; [exact C3| exact MU| exact WM|]; cbn [cells_size csize Nat.add]; apply dj_imgSA; cdec|].
      split; [eapply rw_cells_transport; [exact C4| exact MU| exact WM|]; cbn [cells_size csize Nat.add]; apply dj_imgSA; cdec|].
      split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 8192 j1])) with 8192.
               eapply (blk_djSA (p1, A1, 8208)); [exact I1| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia]. }
      split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 16384 j2])) with 16384.
               eapply (blk_djSA (p2, A2, 16400)); [exact I2| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia]. }
      eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. change (Z.of_nat (cells_size [CB 32768 j3])) with 32768.
      eapply (blk_djSA (p3, A3, 32784)); [exact I3| unfold ab3_addr; cbn; lia| unfold ab3_addr, ab3_size; cbn; lia| lia].
    Qed.

    Lemma stk_frameSA : stk psegsAS m (ac_lo F) (ac_sp F) -> stk psegsAS m' (ac_lo F) sp -> stk psegsAS m' (ac_lo F) (ac_sp F).
    Proof.
      intros STK ST'. afacts.
      destruct (stk_split psegsAS m (ac_lo F) sp (ac_sp F) STK ltac:(lia)) as (_ & SH).
      eapply stk_merge; [exact ST'| | lia].
      eapply stk_munchA; [exact SH| exact MU| exact WM| apply dj_aboveSA; lia].
    Qed.

    Lemma stk_shz0_frameSA : stk_shz0 psegsAS m (ac_sp F) ARM_STACK_A -> stk_shz0 psegsAS m' (ac_sp F) ARM_STACK_A.
    Proof.
      intros H. unfold stk_shz0 in *. eapply shz0_munchA; [exact H| exact MU|]. afacts. unfold ARM_STACK_A in *.
      apply dj_shSA; lia.
    Qed.

    Lemma shz0_V_frameSA : shz0 psegsAS m (V_A F) SA_V_SIZE -> shz0 psegsAS m' (V_A F) SA_V_SIZE.
    Proof.
      intros H. eapply shz0_munchA; [exact H| exact MU|]. afacts. apply dj_shSA; unfold SA_V_SIZE in *; lia.
    Qed.

    Lemma glob_shz_frameSA : glob_shzSA m -> glob_shzSA m'.
    Proof.
      intros G. apply (GS_FRAME m m' G). intros a (iv & Hiv & Hr).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_img AI iv Hiv) as HI.
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AI_aci_lo AI iv Hiv) as HL.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.AIMG_HI in HI.
      afacts. assert (QQ : AddrAS.img_hi <= shadow_of a /\ shadow_of a + 1 < ATOP) by (apply shadow_rangeSA; lia).
      destruct QQ as (Q1 & Q2).
      split; [| intros X; apply WM; exact X]. apply MU.
      rewrite Mem.wa_unsigned by lia. apply out_hiSA; lia.
    Qed.

    Lemma penvA_m_frameSA : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m m'.
    Proof.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.PenvA.penvA_m.
      intros (ASH & (can & S1 & S2) & (SH & LT) & STRS).
      split; [| split; [| split]].
      - eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashenv_transport; [exact ASH| exact MU| exact WM|].
        unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.ashsafe.
        repeat (split; [apply dj_imgSA; cdec|]). apply dj_imgSA; cdec.
      - exists can.
        split; (eapply rw_cells_transport; [eassumption| exact MU| exact WM|]); cbn [cells_size csize Nat.add];
          cbv [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.got_ssp
               OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.F_syscalls.ssp_guard];
          apply dj_imgSA; cdec.
      - split; [| exact LT].
        eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.Stdio_kit.shclean_transport; [exact SH| exact MU| exact WM| | exact LT].
        pose proof (@ATOP_lo rc) as AL.
        apply dj_hiSA; first [cdec | (eapply Z.le_trans; [| exact AL]; cdec)].
      - pose proof strs_below_ioA as (FS & FI). pose proof io_in_imgA as (_ & _ & SI1).
        pose proof img_below_shbA as SHI. pose proof shb_lowA as SHL. pose proof (@ATOP_lo rc) as AL.
        eapply Forall_impl; [| exact STRS]. intros [a str] (B & FBz & A1 & A2 & U & AW). cbn [fst snd] in *.
        split; [| split; [exact FBz| split; [exact A1| split; [exact A2| split]]]].
        + eapply bytes_at_transport; [exact B| exact MU|].
          rewrite length_app. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.F_fmt_fp_lib.zb. rewrite length_map.
          cbn [length]. unfold zlength in *. apply dj_imgSA; lia.
        + eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.Shadow.unpoisoned_munch; [exact U| exact MU|].
          unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.shad, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanEmbed.ASHOFF.
          rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
          apply dj_hiSA; unfold SHB, zlength in *; Z.div_mod_to_equations; lia.
        + destruct AW as (AR & AN & RLO & RHI & R1 & R2 & R3 & R4 & SW). split; [exact AR|]. split; [exact AN|].
          exists RLO, RHI. repeat (split; [assumption|]). unfold shw in *. eapply wr_at_transport; [exact SW| exact WM].
    Qed.

    Lemma sys_cells_frameSA : forall z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m z ->
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.TrampSysStmtSA.sys_cells m' z.
    Proof. intros z SC. eapply sys_cells_munchSA; [exact SC| exact MU|]. apply dj_imgSA; cdec. Qed.

    Lemma sbufs_frameSA : forall io', sbufs_cellsA m -> rw_cells psegsAS m' AddrAS.d_sc_io [CB 32769 io'] -> sbufs_cellsA m'.
    Proof.
      intros io' (_ & (fb & B1) & (sa & B2) & (sw & B3)) CELLS.
      unfold sbufs_cellsA. split; [| split; [| split]].
      - exists io'. exact CELLS.
      - exists fb. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity). apply dj_imgSA; cdec.
      - exists sa. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). apply dj_imgSA; cdec.
      - exists sw. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity). apply dj_imgSA; cdec.
    Qed.

    Lemma astr_ok_frameSA : astr_okSA m -> astr_okSA m'.
    Proof.
      intros (sa & B & OK). exists sa. split; [| exact OK].
      eapply rw_cells_transport; [exact B| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity). apply dj_imgSA; cdec.
    Qed.

  End Frames.

  Lemma minvo_io_storeA : forall (F : actxA) (RNG : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint) (d : DS) (s : PStateA)
      (m m' : mem) (c : vmc) (LA LBL : list ablk3) (errv : word) (sp k : Z) (io' : list byte),
    actx_siteA F -> MemInvAo librep hp AI F RNG d s m c LA LBL errv ->
    0 <= k -> ac_lo F + 4096 <= sp - k -> sp <= ac_sp F ->
    munch [(sp - k, sp); (AddrAS.d_sc_io, AddrAS.d_sc_io + 32769)] m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
    stk psegsAS m' (ac_lo F) sp ->
    rw_cells psegsAS m' AddrAS.d_sc_io [CB 32769 io'] ->
    MemInvAo librep hp AI F RNG d s m' c LA LBL errv.
  Proof.
    intros F RNG d s m m' c LA LBL errv sp k io' AOK MI K0 KLO KSP MU WM MI' ST' CELLS.
    destruct MI as (V & REL & WF & CH & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & SPC & MEMI
                    & STK & AUX & RTC & SZ0 & SW & SHZV & GLOB & VH & (PENm & PENr) & ERRV & SYS & SBF & GZB & ASTR).
    fold (LBa F LA LBL) in HP.
    pose proof AOK as (A32 & ALO & ALS & AAB & AB47 & FR32 & INB & TOP & FKR & FKA & VLOC0 & UZ2 & UZ1 & RV & VIM & VAB & ATR).
    assert (INBr : In (ac_buf F) (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; left; exact INB).
    unfold MemInvAo.
    split; [eapply vat_frameSA; eassumption|]. split; [exact REL|]. split; [exact WF|].
    split. { eapply arena_chain_frameSA; try eassumption. intros b Hb; exact Hb. }
    split; [eapply scratch_frameSA; eassumption|].
    split; [fold (LBa F LA LBL); eapply aheap_frameSA; eassumption|].
    split. { eapply librep_frameSA; try eassumption. eapply arena_chain_blocks_ofA. exact CH. }
    split; [eapply aef_cells_frameSA; eassumption|].
    split; [eapply stdout_file_frameSA; eassumption|].
    split. { eapply bytes_at_blk_frameSA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split. { eapply bytes_at_blk_frameSA; try eassumption; unfold zlength, to_bytes in *; rewrite ?length_map; lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split; [eapply errno_frameSA; eassumption|].
    split; [eapply astdout_ptr_cells_frameSA; eassumption|].
    split; [exact MI'|].
    split; [eapply stk_frameSA; eassumption|].
    split; [eapply rauxv_ok_frameSA; eassumption|].
    split; [eapply rt_cells_frameSA; eassumption|].
    split; [eapply stk_shz0_frameSA; eassumption|].
    split. { unfold stk_shw, shw in *. eapply wr_at_transport; [exact SW| exact WM]. }
    split; [eapply shz0_V_frameSA; eassumption|].
    split; [eapply glob_shz_frameSA; eassumption|].
    split; [eapply vhull_okA_mono; [exact VH| exact WM| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ITreeAU2.fp_le_refl]|].
    split. { split; [eapply penvA_m_frameSA; eassumption| exact PENr]. }
    split; [exact ERRV|].
    split; [eapply sys_cells_frameSA; eassumption|].
    split; [eapply sbufs_frameSA; eassumption|].
    split; [exact GZB|].
    eapply astr_ok_frameSA;eassumption.
  Qed.
End MinvcIoSA.
