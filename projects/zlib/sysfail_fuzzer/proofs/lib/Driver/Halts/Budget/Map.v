(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm Require Import Mmap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker.
Local Open Scope Z_scope.

Local Lemma above_noreserve flags m hi n :
  vm_limit (m_vmmaps m) <= hi -> mmap_noreserve_backed_ok flags m n = true ->
  mmap_noreserve_backed_ok flags (set_model_limit hi m) n = true.
Proof.
  unfold mmap_noreserve_backed_ok. destruct (mmap_noreserve_b flags); [auto|].
  intros Hlim H. apply Z.leb_le. apply Z.leb_le in H. exact (Z.le_trans _ _ _ H Hlim).
Qed.

Local Lemma above_fixed flags m hi a n :
  vm_limit (m_vmmaps m) <= hi -> mmap_fixed_rw_budget_ok flags m a n = true ->
  mmap_fixed_rw_budget_ok flags (set_model_limit hi m) a n = true.
Proof.
  unfold mmap_fixed_rw_budget_ok, with_mmap_replacement, with_mmap_backing.
  destruct (mmap_noreserve_b flags); intros Hlim H; apply Z.leb_le; apply Z.leb_le in H;
    exact (Z.le_trans _ _ _ H Hlim).
Qed.

Local Lemma above_span flags m hi a n :
  vm_limit (m_vmmaps m) <= hi -> mmap_fixed_rw_span_budget_ok flags m a n = true ->
  mmap_fixed_rw_span_budget_ok flags (set_model_limit hi m) a n = true.
Proof.
  unfold mmap_fixed_rw_span_budget_ok, with_mmap_replacement, with_mmap_backing.
  destruct (mmap_noreserve_b flags); intros Hlim H; apply Z.leb_le; apply Z.leb_le in H;
    exact (Z.le_trans _ _ _ H Hlim).
Qed.

Lemma placement_limit hi m thp hint n r :
  linux_place_is (m_vmmaps (set_model_limit hi m)) thp hint n r =
    linux_place_is (m_vmmaps m) thp hint n r.
Proof. reflexivity. Qed.
Local Lemma declined_limit hi m hint n :
  place_declined_b (m_kernel (set_model_limit hi m)) (m_vmmaps (set_model_limit hi m)) hint n =
    place_declined_b (m_kernel m) (m_vmmaps m) hint n.
Proof. reflexivity. Qed.

Local Opaque mmap_noreserve_backed_ok mmap_fixed_rw_budget_ok mmap_fixed_rw_span_budget_ok.
Local Opaque region_free map_contains linux_place_is place_declined_b.

Local Ltac mmap_gate Hlim Hno :=
  lazymatch type of Hno with
  | negb (mmap_noreserve_backed_ok _ _ _) = false =>
    apply negb_false_iff in Hno;
    let H := fresh in pose proof (above_noreserve _ _ _ _ Hlim Hno) as H;
    rewrite ?Hno, ?H
  | negb (mmap_fixed_rw_budget_ok _ _ _ _) = false =>
    apply negb_false_iff in Hno;
    let H := fresh in pose proof (above_fixed _ _ _ _ _ Hlim Hno) as H;
    rewrite ?Hno, ?H
  | negb (mmap_fixed_rw_span_budget_ok _ _ _ _) = false =>
    apply negb_false_iff in Hno;
    let H := fresh in pose proof (above_span _ _ _ _ _ Hlim Hno) as H;
    rewrite ?Hno, ?H
  | _ => idtac
  end.

Lemma mmap_check addr len prot flags fd off eff m hi :
  vm_limit (m_vmmaps m) <= hi -> mmap_budget_refused_b addr len prot flags fd off m = false ->
  limit_check hi (check_mmap addr len prot flags fd off eff m) =
    check_mmap addr len prot flags fd off eff (set_model_limit hi m).
Proof.
  intros Hlim Hno. unfold mmap_budget_refused_b in Hno. unfold check_mmap.
  cbv beta iota zeta in Hno |- *.
  change (alloc_top (m_vmmaps (set_model_limit hi m))) with (alloc_top (m_vmmaps m)).
  change (vm_reserved (m_vmmaps (set_model_limit hi m))) with (vm_reserved (m_vmmaps m)).
  change (vm_maps (m_vmmaps (set_model_limit hi m))) with (vm_maps (m_vmmaps m)).
  repeat lazymatch type of Hno with
    | negb _ = false => fail
    | false = false => fail
    | true = false => discriminate Hno
    | (if ?b then _ else _) = false => destruct b eqn:?
    end.
  all: mmap_gate Hlim Hno.
  all: rewrite ?placement_limit, ?declined_limit.
  all: calc_limit.
Qed.
