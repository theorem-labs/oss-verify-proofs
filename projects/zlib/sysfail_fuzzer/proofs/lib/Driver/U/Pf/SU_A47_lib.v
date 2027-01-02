(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst SysStep FP Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPut_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzStrKeptRoP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg ArmStmtSU.
Import ListNotations.
Open Scope Z_scope.

 
Lemma ro_range47 : forall a n,
  forallb (fun i => ro_addr psegsUS (Z_to_bv 64 (a + Z.of_nat i))) (seq 0 n) = true ->
  forall x, a <= x < a + Z.of_nat n -> ro_addr psegsUS (Z_to_bv 64 x) = true.
Proof.
  intros a n H x Hx. rewrite forallb_forall in H.
  specialize (H (Z.to_nat (x - a)) ltac:(apply in_seq; lia)).
  rewrite Z2Nat.id in H by lia. replace (a + (x - a)) with x in H by lia. exact H.
Qed.

Section RoMsg47.
  Context {rc : runConstT}.

  Lemma strint_ro47 : forall x, AddrUS.a_gzputs_1 <= x < AddrUS.a_gzputs_1 + Z.of_nat (List.length GzPut_m.MSG_STRINT) + 1 ->
    ro_addr psegsUS (Z_to_bv 64 x) = true.
  Proof.
    intros x Hx. apply (ro_range47 AddrUS.a_gzputs_1 (S (List.length GzPut_m.MSG_STRINT))); [vm_compute; reflexivity| lia].
  Qed.

   
  Lemma strint_cstr47 : forall F LA (m : word -> option byte), mem_inv psegsUS m ->
    GzCallP.cstr_at psegsUS (str_outSU F LA) m AddrUS.a_gzputs_1 GzPut_m.MSG_STRINT.
  Proof.
    intros F LA m MI. unfold GzCallP.cstr_at. split; [| split].
    - apply ro_bytes_at;
        [ exact MI | apply Z.leb_le; vm_compute; reflexivity | apply Z.leb_le; vm_compute; reflexivity
        | apply ro_bytes_b_sound; vm_compute; reflexivity ].
    - assert (E : forallb (fun c => (0 <? c) && (c <? 256)) GzPut_m.MSG_STRINT = true) by (vm_compute; reflexivity).
      rewrite forallb_forall in E. apply Forall_forall. intros c Hc. specialize (E c Hc).
      apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.ltb_lt in E1. apply Z.ltb_lt in E2. lia.
    - unfold str_outSU. split; [lia|]. intros x Hx. right; right; right. exact (strint_ro47 x Hx).
  Qed.

   
  Lemma strint_kept_ro47 : forall SYS_B sched_fp rclientS LBs sp tp,
    GzStrKeptRoP.gz_str_kept_ro psegsUS SYS_B sched_fp rclientS LBs sp tp AddrUS.a_gzputs_1
      (Z.of_nat (List.length GzPut_m.MSG_STRINT) + 1).
  Proof. intros SYS_B sched_fp rclientS LBs sp tp x Hx. right. exact (strint_ro47 x Hx). Qed.
End RoMsg47.

 
Lemma cstr_split47 : forall bs : list Z, In 0 bs ->
  exists rest, bs = GzPutArmsS.cstr_before_nul bs ++ 0 :: rest.
Proof.
  induction bs as [|b t IH]; intros H; [destruct H|]. cbn [GzPutArmsS.cstr_before_nul].
  destruct (Z.eqb_spec b 0) as [->|NZ].
  - exists t. reflexivity.
  - destruct H as [E|H]; [exfalso; apply NZ; exact E|].
    destruct (IH H) as (rest & E). exists rest. cbn [app]. f_equal. exact E.
Qed.

Lemma cstr_bytes47 : forall bs : list Z, Forall (fun v => 0 <= v < 256) bs ->
  Forall (fun v => 0 < v < 256) (GzPutArmsS.cstr_before_nul bs).
Proof.
  induction bs as [|b t IH]; intros H; [constructor|]. inversion H as [|b' t' Hb Ht]; subst.
  cbn [GzPutArmsS.cstr_before_nul]. destruct (Z.eqb_spec b 0) as [->|NZ]; [constructor|].
  constructor; [lia| exact (IH Ht)].
Qed.

Lemma cstr_len47 : forall bs : list Z, In 0 bs ->
  (length (GzPutArmsS.cstr_before_nul bs) + 1 <= length bs)%nat.
Proof.
  intros bs H. destruct (cstr_split47 bs H) as (rest & E). rewrite E at 2.
  rewrite length_app. cbn [length]. lia.
Qed.

 
Lemma bytes_at_keep47 : forall segs (m m' : word -> option byte) A (bs : list byte), bytes_at segs m A bs ->
  (forall i, (i < length bs)%nat -> m' (wa (A + Z.of_nat i)) = m (wa (A + Z.of_nat i))) -> bytes_at segs m' A bs.
Proof.
  intros segs m m' A bs (H0 & H1 & H) E. split; [exact H0|]. split; [exact H1|].
  intros i Hi. unfold mrd in *. rewrite (E i Hi). exact (H i Hi).
Qed.

 
Lemma nodup_app_ne47 : forall (l1 l2 : list block) a b, List.NoDup (map blk_id (l1 ++ l2)) -> In a l1 -> In b l2 ->
  blk_id a <> blk_id b.
Proof.
  intros l1 l2 a b ND Ha Hb E. rewrite map_app in ND.
  induction l1 as [|x l1 IH]; [destruct Ha|]. cbn [map app] in ND. inversion ND as [|y l Hn ND' ]; subst.
  destruct Ha as [<-|Ha].
  - apply Hn. apply in_or_app. right. rewrite E. apply in_map. exact Hb.
  - exact (IH ND' Ha).
Qed.
