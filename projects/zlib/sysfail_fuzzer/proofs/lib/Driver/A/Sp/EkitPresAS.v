(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ArmStmtSA DispatchSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require ExitKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require RTlsA StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section EkitPresSA.
Context {rc : runConstT}.

Lemma presFA_magreeSA : forall AI F W (m m' : mem) (P : Z -> Prop),
  ArmStmtSA.presFA AI F W m m' ->
  (forall a, P a -> ABase.in_ranges (AMalloc_iface.aci AI) a /\ ~ ArmStmtSA.alib_w a) ->
  DrvAgree.magree psegsAS P m m'.
Proof.
  intros AI F W m m' P H HP a Ha Pa. apply H; [exact Ha|].
  unfold ArmStmtSA.aclientA. right; right; right; left. exact (HP a Pa).
Qed.

Lemma in_ranges_consSA : forall iv l a, fst iv <= a < snd iv \/ ABase.in_ranges l a -> ABase.in_ranges (iv :: l) a.
Proof.
  intros iv l a [H|(iv' & I & H)].
  - exists iv. split; [left; reflexivity| exact H].
  - exists iv'. split; [right; exact I| exact H].
Qed.

Definition ekit_addrSA (a : Z) : Prop :=
  ExitKitSA.exit_cell_addrSA a \/ ExitKitSA.locale_tlsSA a \/ ((AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) <= a < (AddrAS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c)) \/ (AddrAS.d__ZN6__asanL14mu_for_globalsE <= a < (AddrAS.d__ZN6__asanL14mu_for_globalsE + 0x8)) \/ (AddrAS.l___start_asan_globals <= a < AddrAS.l___stop_asan_globals).

Lemma odr_cellSA : forall (m : mem) a, AddrAS.d___odr_asan_gen_fa_n <= a < AddrAS.d___odr_asan_gen_fa_n + 4 -> exists o, rw_cells psegsAS m a [C1 o].
Proof.
  intros m a Ha.
  assert (RW : exists o, mrd psegsAS m (wa a) = Some o /\ wview psegsAS m (wa a) <> None).
  { assert (EA : a = AddrAS.d___odr_asan_gen_fa_n \/ a = AddrAS.d___odr_asan_gen__dist_code \/ a = AddrAS.d___odr_asan_gen__length_code \/ a = AddrAS.d___odr_asan_gen_z_errmsg) by lia.
    destruct (m (wa a)) as [b|] eqn:Em.
    - exists b. unfold mrd, wview. rewrite Em. split; [reflexivity| discriminate].
    - destruct (seg_rom psegsAS (wa a)) as [b|] eqn:Es.
      + exists b. unfold mrd. rewrite Em, Es. split; [reflexivity|].
        unfold wview. rewrite Em. destruct EA as [ -> | [ -> | [ -> | -> ]]]; vm_compute; discriminate.
      + exfalso. destruct EA as [ -> | [ -> | [ -> | -> ]]]; vm_compute in Es; discriminate. }
  destruct RW as (o & R & W). exists o. split.
  - split; [cbn; tauto|]. split; [lia|]. split; [cbn; lia|].
    intros i Hi. cbn in Hi. destruct i as [|i]; [|lia]. cbn. rewrite Z.add_0_r. exact R.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    assert (i = 0) by lia. subst i. rewrite Z.add_0_r. exact W.
Qed.

 
Definition upre_windowsSA (m : mem) : Prop :=
  Mem.wr_at psegsAS m (ShadowA.shadow_of AddrAS.img_lo) (addr! ((AddrAS.d_zutil____str__9 + 32 - AddrAS.img_lo) / 8))
  /\ Mem.wr_at psegsAS m (ShadowA.shadow_of AddrAS.d_fa_n) (addr! ((AddrAS.d_sc_astr + 50016 - AddrAS.d_fa_n) / 8))
  /\ Mem.wr_at psegsAS m (ShadowA.shadow_of AddrAS.sec_asan_globals_lo) 2328.

Lemma UPRE_windowsSA : forall m, UnregAS.UPRE_SA m -> upre_windowsSA m.
Proof. intros m H. unfold UnregAS.UPRE_SA in H. unfold upre_windowsSA. tauto. Qed.

 
Definition EKIT_ACI_SA (AI : AMalloc_iface.AMallocIface) : Prop :=
  forall a, ekit_addrSA a -> ABase.in_ranges (AMalloc_iface.aci AI) a.

 
Lemma ekit_alibSA : forall a, ekit_addrSA a -> ~ ArmStmtSA.alib_w a.
Proof.
  intros a Ha. unfold ekit_addrSA, ExitKitSA.exit_cell_addrSA, ExitKitSA.locale_tlsSA, StdioFilesA.ssp_guard in Ha.
  unfold ArmStmtSA.alib_w, ArmStmtSA.A_DSLC_LO, ArmStmtSA.A_DSLC_HI, RTlsA.RERRNO_A, RTlsA.RATP_A in *.
  lia.
Qed.

 
Lemma exit_kit_agreeSA : forall (m m' : mem),
  DrvAgree.magree psegsAS ekit_addrSA m m' -> upre_windowsSA m' ->
  ExitKitSA.exit_kitSA UnregAS.UPRE_SA m -> ExitKitSA.exit_kitSA UnregAS.UPRE_SA m'.
Proof.
  intros m m' AG WIN (C & U & LOC).
  split; [|split].
  - apply (ExitKitSA.exit_cellsSA_frame m m' C). eapply ExitKitSA.magree_weakenSA; [exact AG|].
    intros a Ha. unfold ekit_addrSA. left. exact Ha.
  - destruct U as (H2 & H7 & D & _ & _ & _ & _ & _ & _ & _).
    destruct WIN as (W1 & W2 & W3).
    unfold UnregAS.UPRE_SA.
    split; [eapply (DrvAgree.rw_cells_magree psegsAS _ _ _ _ _ AG H2); intros a Ha;
            cbn [cells_size csize Nat.add] in Ha; unfold ekit_addrSA; lia|].
    split; [eapply (DrvAgree.rw_cells_magree psegsAS _ _ _ _ _ AG H7); intros a Ha;
            cbn [cells_size csize Nat.add] in Ha; unfold ekit_addrSA; lia|].
    split; [eapply UnregAS.udescsSA_magree; [exact D| exact AG|]; rewrite UnregAS.UDESCS_SA_len;
            intros a Ha; unfold ekit_addrSA; lia|].
    split; [apply odr_cellSA; lia|]. split; [apply odr_cellSA; lia|].
    split; [apply odr_cellSA; lia|]. split; [apply odr_cellSA; lia|].
    split; [exact W1|]. split; [exact W2| exact W3].
  - eapply (ExitKitSA.LOCALE_OK_magreeSA _ m m' AG); [| exact LOC].
    intros a Ha. unfold ekit_addrSA. right. left. exact Ha.
Qed.

Lemma exit_kit_presSA : forall AI F W (m m' : mem),
  EKIT_ACI_SA AI -> ArmStmtSA.presFA AI F W m m' -> upre_windowsSA m' ->
  ExitKitSA.exit_kitSA UnregAS.UPRE_SA m -> ExitKitSA.exit_kitSA UnregAS.UPRE_SA m'.
Proof.
  intros AI F W m m' ACI P WIN K.
  assert (AG : DrvAgree.magree psegsAS ekit_addrSA m m').
  { apply (presFA_magreeSA AI F W m m' ekit_addrSA P). intros a Ha. split; [exact (ACI a Ha)| exact (ekit_alibSA a Ha)]. }
  exact (exit_kit_agreeSA m m' AG WIN K).
Qed.




Lemma glob_upre_windowsSA : forall m, ArmStmtSA.glob_shzSA m -> upre_windowsSA m.
Proof.
  intros m (G & _ & _). destruct (GlobShzA.glob_windowsA m G) as (V1 & V2 & V3).
  unfold upre_windowsSA.
  split; [|split].
  all: first
        [ refine (LibA.Shadow.wr_at_sub psegsAS m _ _ _ _ V1 _ _); apply Z.leb_le; vm_compute; reflexivity
          | refine (LibA.Shadow.wr_at_sub psegsAS m _ _ _ _ V2 _ _); apply Z.leb_le; vm_compute; reflexivity
          | refine (LibA.Shadow.wr_at_sub psegsAS m _ _ _ _ V3 _ _); apply Z.leb_le; vm_compute; reflexivity ].
Qed.

 
Lemma EXIT_KIT_KEEP_lawSA_inst : forall AI, EKIT_ACI_SA AI ->
  DispatchSA.EXIT_KIT_KEEP_lawA AI (ExitKitSA.exit_kitSA UnregAS.UPRE_SA).
Proof.
  intros AI ACI F W m m' K P Gm. exact (exit_kit_presSA AI F W m m' ACI P (glob_upre_windowsSA m' Gm) K).
Qed.
End EkitPresSA.
