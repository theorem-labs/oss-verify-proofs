(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanEmbed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GlobShzTopSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobRelroA DeflPremA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.

Import ListNotations.
Open Scope Z_scope.



Definition trees_tab_shzSAU (m : word -> option byte) : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_ltree 1152 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_dtree 120
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__dist_code 512 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d__length_code 256
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_base_length 116 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_base_dist 120
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_extra_lbits 116 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_extra_dbits 120
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_extra_blbits 76 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_bl_order 19
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_l_desc 32 /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_d_desc 32
    /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ShadowA.shz0 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Segs6a.s6a_segs m OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_static_bl_desc 32.

Definition ck_tabs_shz0SAU (m : word -> option byte) : Prop :=
  shz0 psegsAUS m AddrAUS.d_crc_table 1024 /\ shz0 psegsAUS m AddrAUS.d_crc_braid_table 4096
  /\ shz0 psegsAUS m AddrAUS.d_x2n_table 128.

Section Tabs.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.



Lemma glob_tabsSAU : forall L RNG st LB (m : word -> option byte),
  AMalloc_iface.AHEAP AI L RNG st LB m -> ArmStmtSAU.glob_shzSAU m ->
  trees_tab_shzSAU m /\ DeflPremA.dcfg_okA m /\ ck_tabs_shz0SAU m.
Proof.
  intros L RNG st LB m H GS.
  pose proof (AMalloc_iface.AI_rtcells AI L RNG st LB m H) as AC.
  pose proof (GlobShzTopSAU.gs_tabTopSAU m GS) as G.
  split; [exact (GlobShzA.trees_tab_shz_bodyA m G AC)|].
  split.
  - split; [exact (AMalloc_iface.AI_relro AI L RNG st LB m H)| exact (GlobRelroA.cfg_shz_artA m AC)].
  - unfold ck_tabs_shz0SAU. repeat match goal with |- _ /\ _ => split end;
      (apply GlobShzA.glob_shz0A; [exact G| GlobShzA.row_in| unfold GlobShzA.relro_globA; lia| reflexivity]).
Qed.
End Tabs.



Definition gz_ver_nSAU : Z :=
  match find (fun g : Z * Z => fst g =? AddrAUS.d_gzwrite____str__5) GlobShzA.ASAN_GLOBALS_A with
  | Some g => snd g
  | None => 0
  end.

Lemma gz_ver_rowSAU : In (AddrAUS.d_gzwrite____str__5, gz_ver_nSAU) GlobShzA.ASAN_GLOBALS_A.
Proof. GlobShzA.row_in. Qed.

Lemma glob_ver_rngSAU : AddrAUS.img_lo <= AddrAUS.d_gzwrite____str__5 /\ AddrAUS.d_gzwrite____str__5 < AddrAUS.img_hi.
Proof. split; first [lia | (vm_compute; first [discriminate | reflexivity])]. Qed.

Lemma glob_ver_byteSAU : forall (m : word -> option byte), Mem.mem_inv psegsAUS m ->
  bytes_at psegsAUS m AddrAUS.d_gzwrite____str__5 (Stdio.to_bytes [49]).
Proof.
  intros m MI. apply Mem.ro_bytes_at; [exact MI| | | apply ro_bytes_b_sound; vm_compute; reflexivity];
    first [lia | (vm_compute; discriminate)].
Qed.

Lemma glob_verSAU : forall (m : word -> option byte),
  ArmStmtSAU.glob_shzSAU m -> shz psegsAUS m AddrAUS.d_gzwrite____str__5 1.
Proof.
  intros m GS. pose proof (GlobShzTopSAU.gs_tabTopSAU m GS) as G.
  destruct (GlobShzA.glob_okA m _ _ G gz_ver_rowSAU ltac:(unfold GlobShzA.relro_globA; lia)) as ((r & OK & U) & _).
  unfold shz_bytes in U.
  replace (nshz AddrAUS.d_gzwrite____str__5 gz_ver_nSAU) with 1%nat in U by (vm_compute; reflexivity).
  exists r. split.
  - destruct OK as [Z0|(R1 & R2)]; [left; exact Z0| right; split; [exact R1|]].
    replace ((AddrAUS.d_gzwrite____str__5 + 1 - 1) mod 8) with 0 by (vm_compute; reflexivity). lia.
  - unfold shz_bytes. replace (nshz AddrAUS.d_gzwrite____str__5 1) with 1%nat by (vm_compute; reflexivity). exact U.
Qed.
