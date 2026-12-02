(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP TrampSysStmt GzStrKeptRoP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS RMallocRep SchedRepSU RMalloc_iface ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RMallocRep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg SUSpFrame ArmStmtSU.
Import ListNotations.
Open Scope Z_scope.

 

 
Ltac scio_apart R :=
  lazymatch type of R with
  | ?lo <= ?x < ?hi =>
      let E := fresh "E" in
      assert (E : orb (Z.leb hi SU_SC_IO) (Z.leb (SU_SC_IO + 32768) lo) = true) by (vm_compute; reflexivity);
      apply orb_true_iff in E; destruct E as [E|E]; apply Z.leb_le in E; lia
  end.

Lemma scio_kept_U : forall LBs (sp : word) n, 0 <= n <= 32768 ->
  GzCallP.gz_str_kept AddrUS.d_fabsent SchedRepSU.sched_fpSU RMalloc_iface.rclient_addr LBs sp
    (Z_to_bv 64 RMallocRep.RATP) SU_SC_IO n.
Proof.
  intros LBs sp n N x Hx. split.
  - unfold RMalloc_iface.rclient_addr. right; left. split.
    + assert (E : andb (Z.leb AddrUS.seg2_lo SU_SC_IO) (Z.ltb (SU_SC_IO + 32768) AddrUS.img_hi) = true)
        by (vm_compute; reflexivity).
      apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
    + unfold RMalloc_iface.ralloc_static. intros [R|[R|[R|R]]]; scio_apart R.
  - unfold GzCallP.gz_xsys, SchedRepSU.sched_fpSU. intros [R|[R|[R|R]]]; scio_apart R.
Qed.

 

 
Lemma ro_range : forall a n,
  forallb (fun i => ro_addr psegsUS (Z_to_bv 64 (a + Z.of_nat i))) (seq 0 n) = true ->
  forall x, a <= x < a + Z.of_nat n -> ro_addr psegsUS (Z_to_bv 64 x) = true.
Proof.
  intros a n H x Hx. rewrite forallb_forall in H.
  specialize (H (Z.to_nat (x - a)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. replace (a + (x - a)) with x in H by lia. exact H.
Qed.

 

 
Ltac tls_apart R :=
  lazymatch type of R with
  | ?lo <= ?x < ?hi =>
      let E := fresh "E" in
      assert (E : orb (Z.leb hi (RATP - 48)) (Z.leb (RATP - 40) lo) = true) by (vm_compute; reflexivity);
      apply orb_true_iff in E; destruct E as [E|E]; apply Z.leb_le in E; lia
  end.

Section Sites.
  Context {rc : runConstT}.

   
  Lemma scio_apart_block : forall A n x, RMalloc_iface.rblock_range A n -> SU_SC_IO <= x < SU_SC_IO + 32768 ->
    ~ (A <= x < A + n).
  Proof.
    intros A n x (_ & _ & _ & _ & B) Hx Hr.
    assert (E : andb (Z.leb AddrUS.img_lo SU_SC_IO) (Z.leb (SU_SC_IO + 32768) AddrUS.img_hi) = true)
      by (vm_compute; reflexivity).
    apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
  Qed.

  Lemma sizet_ro : forall x, AddrUS.a_gzfwrite_1 <= x < AddrUS.a_gzfwrite_1 + Z.of_nat (List.length GzPut_m.MSG_SIZET) + 1 ->
    ro_addr psegsUS (Z_to_bv 64 x) = true.
  Proof.
    intros x Hx. apply (ro_range AddrUS.a_gzfwrite_1 (S (List.length GzPut_m.MSG_SIZET))); [vm_compute; reflexivity| lia].
  Qed.

   
  Lemma sizet_cstr : forall F LA (m : word -> option byte), mem_inv psegsUS m ->
    GzCallP.cstr_at psegsUS (str_outSU F LA) m AddrUS.a_gzfwrite_1 GzPut_m.MSG_SIZET.
  Proof.
    intros F LA m MI. unfold GzCallP.cstr_at. split; [| split].
    - apply ro_bytes_at;
        [ exact MI | apply Z.leb_le; vm_compute; reflexivity | apply Z.leb_le; vm_compute; reflexivity
        | apply ro_bytes_b_sound; vm_compute; reflexivity ].
    - assert (E : forallb (fun c => (0 <? c) && (c <? 256)) GzPut_m.MSG_SIZET = true) by (vm_compute; reflexivity).
      rewrite forallb_forall in E. apply Forall_forall. intros c Hc. specialize (E c Hc).
      apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2. lia.
    - unfold str_outSU. split; [lia|]. intros x Hx. right; right; right. exact (sizet_ro x Hx).
  Qed.

   
  Lemma sizet_kept_ro : forall SYS_B sched_fp rclientS LBs sp tp,
    GzStrKeptRoP.gz_str_kept_ro psegsUS SYS_B sched_fp rclientS LBs sp tp AddrUS.a_gzfwrite_1
      (Z.of_nat (List.length GzPut_m.MSG_SIZET) + 1).
  Proof. intros SYS_B sched_fp rclientS LBs sp tp x Hx. right. exact (sizet_ro x Hx). Qed.

  Lemma loc_presSU : forall F (m m' : word -> option byte), ExitKitUS.exit_kitSU m -> presSU F (winArmSU F) m m' ->
    GzLocaleP.LOCALE_OK psegsUS m' (Z_to_bv 64 RATP).
  Proof.
    intros F m m' (_ & _ & LO) PR.
    apply (ExitKitUS.LOCALE_OK_magreeSU (pclientSU F (winArmSU F)) m m'); [exact PR| | exact LO].
    intros a Ha. unfold ExitKitUS.locale_tlsSU in Ha. right; right. split.
    - assert (E : andb (Z.leb PRELRO_LO (RATP - 48)) (Z.leb (RATP - 40) GLOBALS_TOP) = true) by (vm_compute; reflexivity).
      apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
    - unfold plib_wSU. intros [R|[R|[R|R]]]; [tls_apart R| | tls_apart R| tls_apart R].
      unfold RMalloc_iface.ralloc_static in R. destruct R as [R|[R|[R|R]]]; tls_apart R.
  Qed.
End Sites.
