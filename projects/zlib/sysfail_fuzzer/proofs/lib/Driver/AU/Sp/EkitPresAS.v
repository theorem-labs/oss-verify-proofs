(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Shadow.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU DispatchSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ExitKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require UnregAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require RTlsA StdioFilesA.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).

Section EkitPresSAU.
Context {rc : runConstT}.

Lemma presFA_magreeSAU : forall AI F W (m m' : mem) (P : Z -> Prop),
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.presFA AI F W m m' ->
  (forall a, P a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) a /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ArmStmtSAU.alib_w a) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.magree OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS P m m'.
Proof.
  intros AI F W m m' P H HP a Ha Pa. apply H; [exact Ha|].
  unfold ArmStmtSAU.aclientA. right; right; right; left. exact (HP a Pa).
Qed.

Lemma in_ranges_consSAU : forall iv l a, fst iv <= a < snd iv \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges l a -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.in_ranges (iv :: l) a.
Proof.
  intros iv l a [H|(iv' & I & H)].
  - exists iv. split; [left; reflexivity| exact H].
  - exists iv'. split; [right; exact I| exact H].
Qed.

Definition ekit_addrSAU (a : Z) : Prop :=
  ExitKitSAU.exit_cell_addrSAU a \/ ExitKitSAU.locale_tlsSAU a
  \/ (addr! (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x18) <= a < addr! (AddrAUS.d__ZN6__asan28asan_flags_dont_use_directlyE + 0x1c))
  \/ (AddrAUS.d__ZN6__asanL14mu_for_globalsE <= a < addr! (AddrAUS.d__ZN6__asanL14mu_for_globalsE + 8))
  \/ (AddrAUS.l___start_asan_globals <= a < AddrAUS.l___stop_asan_globals).

Lemma odr_cellSAU : forall (m : mem) a, AddrAUS.d___odr_asan_gen_fa_n <= a < AddrAUS.d___odr_asan_gen_fa_n + 4 -> exists o, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Step.rw_cells OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.DAUSImg.psegsAUS m a [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.C1 o].
Proof.
  intros m a Ha.
  assert (RW : exists o, mrd psegsAUS m (wa a) = Some o /\ wview psegsAUS m (wa a) <> None).
  { assert (EA : a = AddrAUS.d___odr_asan_gen_fa_n \/ a = AddrAUS.d___odr_asan_gen__dist_code
                 \/ a = AddrAUS.d___odr_asan_gen__length_code \/ a = AddrAUS.d___odr_asan_gen_z_errmsg) by lia.
    destruct (m (wa a)) as [b|] eqn:Em.
    - exists b. unfold mrd, wview. rewrite Em. split; [reflexivity| discriminate].
    - destruct (seg_rom psegsAUS (wa a)) as [b|] eqn:Es.
      + exists b. unfold mrd. rewrite Em, Es. split; [reflexivity|].
        unfold wview. rewrite Em. destruct EA as [ -> | [ -> | [ -> | -> ]]]; vm_compute; discriminate.
      + exfalso. destruct EA as [ -> | [ -> | [ -> | -> ]]]; vm_compute in Es; discriminate. }
  destruct RW as (o & R & W). exists o. split.
  - split; [cbn; tauto|]. split; [lia|]. split; [cbn; lia|].
    intros i Hi. cbn in Hi. destruct i as [|i]; [|lia]. cbn. rewrite Z.add_0_r. exact R.
  - split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi.
    assert (i = 0) by lia. subst i. rewrite Z.add_0_r. exact W.
Qed.

 
Definition upre_windowsSAU (m : mem) : Prop :=
  Mem.wr_at psegsAUS m (ShadowA.shadow_of AddrAUS.img_lo) (addr! ((AddrAUS.d_zutil____str__9 + 32 - AddrAUS.img_lo) / 8))
  /\ Mem.wr_at psegsAUS m (ShadowA.shadow_of AddrAUS.d_fa_n) (addr! ((AddrAUS.d_sc_astr + 50016 - AddrAUS.d_fa_n) / 8))
  /\ Mem.wr_at psegsAUS m (ShadowA.shadow_of AddrAUS.sec_asan_globals_lo) 2328.

Lemma UPRE_windowsSAU : forall m, UnregAS.UPRE_SAU m -> upre_windowsSAU m.
Proof. intros m H. unfold UnregAS.UPRE_SAU in H. unfold upre_windowsSAU. tauto. Qed.

 
Definition EKIT_ACI_SAU (AI : AMalloc_iface.AMallocIface) : Prop :=
  forall a, ekit_addrSAU a -> ABase.in_ranges (AMalloc_iface.aci AI) a.

 
Lemma ekit_alibSAU : forall a, ekit_addrSAU a -> ~ ArmStmtSAU.alib_w a.
Proof.
  intros a Ha. unfold ekit_addrSAU, ExitKitSAU.exit_cell_addrSAU, ExitKitSAU.locale_tlsSAU, StdioFilesA.ssp_guard in Ha.
  unfold ArmStmtSAU.alib_w, ArmStmtSAU.A_DSLC_LO, ArmStmtSAU.A_DSLC_HI, RTlsA.RERRNO_A, RTlsA.RATP_A in *.
  lia.
Qed.

 
Lemma exit_kit_agreeSAU : forall (m m' : mem),
  DrvAgree.magree psegsAUS ekit_addrSAU m m' -> upre_windowsSAU m' ->
  ExitKitSAU.exit_kitSAU UnregAS.UPRE_SAU m -> ExitKitSAU.exit_kitSAU UnregAS.UPRE_SAU m'.
Proof.
  intros m m' AG WIN (C & U & LOC).
  split; [|split].
  - apply (ExitKitSAU.exit_cellsSAU_frame m m' C). eapply ExitKitSAU.magree_weakenSAU; [exact AG|].
    intros a Ha. unfold ekit_addrSAU. left. exact Ha.
  - destruct U as (H2 & H7 & D & _ & _ & _ & _ & _ & _ & _).
    destruct WIN as (W1 & W2 & W3).
    unfold UnregAS.UPRE_SAU.
    split; [eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG H2); intros a Ha;
            cbn [cells_size csize Nat.add] in Ha; unfold ekit_addrSAU; lia|].
    split; [eapply (DrvAgree.rw_cells_magree psegsAUS _ _ _ _ _ AG H7); intros a Ha;
            cbn [cells_size csize Nat.add] in Ha; unfold ekit_addrSAU; lia|].
    split; [eapply UnregAS.udescsSAU_magree; [exact D| exact AG|]; rewrite UnregAS.UDESCS_SAU_len;
            intros a Ha; unfold ekit_addrSAU; lia|].
    split; [apply odr_cellSAU; lia|]. split; [apply odr_cellSAU; lia|].
    split; [apply odr_cellSAU; lia|]. split; [apply odr_cellSAU; lia|].
    split; [exact W1|]. split; [exact W2| exact W3].
  - eapply (ExitKitSAU.LOCALE_OK_magreeSAU _ m m' AG); [| exact LOC].
    intros a Ha. unfold ekit_addrSAU. right. left. exact Ha.
Qed.

Lemma exit_kit_presSAU : forall AI F W (m m' : mem),
  EKIT_ACI_SAU AI -> ArmStmtSAU.presFA AI F W m m' -> upre_windowsSAU m' ->
  ExitKitSAU.exit_kitSAU UnregAS.UPRE_SAU m -> ExitKitSAU.exit_kitSAU UnregAS.UPRE_SAU m'.
Proof.
  intros AI F W m m' ACI P WIN K.
  assert (AG : DrvAgree.magree psegsAUS ekit_addrSAU m m').
  { apply (presFA_magreeSAU AI F W m m' ekit_addrSAU P). intros a Ha. split; [exact (ACI a Ha)| exact (ekit_alibSAU a Ha)]. }
  exact (exit_kit_agreeSAU m m' AG WIN K).
Qed.




Lemma glob_upre_windowsSAU : forall m, ArmStmtSAU.glob_shzSAU m -> upre_windowsSAU m.
Proof.
  intros m (G & _ & _). destruct (GlobShzA.glob_windowsA m G) as (V1 & V2 & V3).
  unfold upre_windowsSAU.
  split; [|split].
  all: first
        [ refine (LibA.Shadow.wr_at_sub psegsAUS m _ _ _ _ V1 _ _); apply Z.leb_le; vm_compute; reflexivity
          | refine (LibA.Shadow.wr_at_sub psegsAUS m _ _ _ _ V2 _ _); apply Z.leb_le; vm_compute; reflexivity
          | refine (LibA.Shadow.wr_at_sub psegsAUS m _ _ _ _ V3 _ _); apply Z.leb_le; vm_compute; reflexivity ].
Qed.

 
Lemma EXIT_KIT_KEEP_lawSAU_inst : forall AI, EKIT_ACI_SAU AI ->
  DispatchSAU.EXIT_KIT_KEEP_lawA AI (ExitKitSAU.exit_kitSAU UnregAS.UPRE_SAU).
Proof.
  intros AI ACI F W m m' K P Gm. exact (exit_kit_presSAU AI F W m m' ACI P (glob_upre_windowsSAU m' Gm) K).
Qed.
End EkitPresSAU.
