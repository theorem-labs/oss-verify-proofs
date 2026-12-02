(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Frame Cells Mem RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require PenvA AddrAS TrampSysStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA A_zallocA A_zsiteSA KillKitSA KillKeepSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdKillCloseAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.
#[local] Abbreviation CI := (AMalloc_iface.aci AI).
Ltac cover := rewrite AInstanceFSA.AI_SA_aci; eapply AciRowsSA.covb_in_ranges; [eassumption|vm_compute;reflexivity].

Section Image.
Context {rc : runConstT}.
Variables (F : actxA) (R : ExecF.footprint) (s : PStateA) (LA LBL : list (AsanCtrl.aptr*Z*Z)) (sp : Z) (m m' : mem).
Hypothesis site : actx_siteA F.
Hypothesis moved : A_zsiteSA.zpresSA AI (LBa F LA LBL) sp (V_A F) m m'.
Definition preserved a := m' (Mem.wa a) = m (Mem.wa a) /\
  (wview psegsAS m (Mem.wa a) <> None -> wview psegsAS m' (Mem.wa a) <> None).
Lemma in_image iv x : In iv CI -> fst iv <= x < snd iv -> 0 <= x < AddrAS.img_hi.
Proof.
  intros inside bound. pose proof (AMalloc_iface.AI_aci_lo AI iv inside) as lo.
  pose proof (AMalloc_iface.AI_aci_img AI iv inside) as hi. unfold ABase.AIMG_HI in hi. lia.
Qed.
Lemma client x : ABase.in_ranges CI x -> preserved x.
Proof.
  intros (iv & inside & bound). pose proof (in_image iv x inside bound) as xr.
  pose proof site as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & below & _).
  apply moved;[lia|right;left;now exists iv|lia].
Qed.
Lemma shadow x : ABase.in_ranges CI x -> preserved (shadow_of x).
Proof.
  intros (iv & inside & bound). pose proof (in_image iv x inside bound) as xr.
  pose proof site as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & vrange & _).
  apply moved.
  - rewrite shadow_of_div. unfold SHB in *. Z.div_mod_to_equations;lia.
  - right;right;right. exists x. split;[right;left;now exists iv|symmetry;apply KillKitSA.shad_shadow_of].
  - pose proof (LayoutA.shadow_apart 0 AddrAS.img_hi (V_A F) SA_V_SIZE x ltac:(left;split;vm_compute;discriminate) vrange xr) as H.
    unfold SA_V_SIZE in H. lia.
Qed.
Lemma process R' L' st' lb' :
  AMalloc_iface.AHEAP AI (ac_L F) R (psa_m s) (LBa F LA LBL) m -> AMalloc_iface.AHEAP AI L' R' st' lb' m' ->
  ITreeAU2.fp_le R R' -> PenvA.penvA R m -> PenvA.penvA R' m'.
Proof.
  intros initial final mono (pe & foot). split; [|eapply penvA_rng_mono;eassumption].
  eapply (ZdKillCloseAS.penvA_m_keepXA AI); first [exact initial|exact final|exact pe|exact shadow|idtac].
  all: first [solve [rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok;vm_compute;reflexivity]|idtac].
  intros x [bound|bound];apply client;cover.
Qed.
Lemma driver sys : TrampSysStmtSA.sys_cells m sys -> sbufs_cellsA m -> astr_okSA m ->
   TrampSysStmtSA.sys_cells m' sys /\ sbufs_cellsA m' /\ astr_okSA m'.
Proof.
  intros calls buffers (sa & cell & ok). split.
  - eapply KillKeepSA.sys_cells_agreeSA;[exact calls|]. intros x bound. apply (proj1 (client x ltac:(cover))).
  - split.
    + eapply KillKeepSA.sbufs_cellsA_agree; [exact buffers|]. intros x [bound|[bound|[bound|bound]]];apply (proj1 (client x ltac:(cover))).
    + exists sa. split; [|exact ok]. eapply RtCellsHeapA.rw_cells_keep; [exact cell|].
      intros x bound. change (AddrAS.d_sc_astr <= x < AddrAS.d_sc_astr + 40001) in bound. destruct (client x ltac:(cover)) as (same & wr). split;[unfold mrd;rewrite same;reflexivity|exact wr].
Qed.
End Image.
