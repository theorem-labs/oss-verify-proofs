(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN02.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the model's mmap decline; the allocation mode the allocator record carries (a refused munmap leaves a leaked map); munmap's ENOMEM answer; the vvar/vDSO pair in the reserved ledger; the read-only-backing robustness of node_ok and the run's own segment list). *)
(* Modified by Theorem Labs, 2026-11: module names: it requires the files that the removed same-text copies and one-line re-export files stood for. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool Lia Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YK0h YK0i YK14 YK1b YK15 YK0n YK0v YK02. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YP0n. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YM06 YM02.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YO0i YO0f YO0d.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YM05.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable.R Require Import Cfg.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import RomBase.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Context {AM : AllocMode}.
Section f.
Variable segs : list Segment.
Lemma knode_fallible : forall c1 q snap (Kont : Z -> config -> Prop) (J : Type) (nx : J -> config) (bit : J -> Z) (j0 : J),
fallible q = true -> spurious q = true ->
node_ok segs c1 J (fun _ => []) nx ->
(forall j, bit j = 0 \/ bit j = 1) ->
(mgrant snap q -> exists j, bit j = 1) ->
(forall j, Kont (bit j) (nx j)) ->
knode segs c1 q snap Kont.
Proof.
intros c1 q snap Kont J nx bit j0 Hf Hsp Hn Hbits Hg Hk.
destruct q; try discriminate; cbn; exists J, nx, bit, j0; (split; [exact Hn|]); (split; [exact Hk|]); repeat split; eauto.
Qed.
Lemma knode_granted04 : forall c1 q snap (Kont : Z -> config -> Prop) (J : Type) (nx : J -> config) (bit : J -> Z) (j0 : J),
fallible q = true -> spurious q = false ->
node_ok segs c1 J (fun _ => []) nx ->
(forall j, bit j = 0 \/ bit j = 1) ->
(if @amf AM then True else (mgrant snap q -> (forall j, bit j = 1) \/ budget_refused_at segs c1)) ->
(forall j, Kont (bit j) (nx j)) ->
knode segs c1 q snap Kont.
Proof using.
intros c1 q snap Kont J nx bit j0 Hf Hsp Hn Hbits Hg Hk.
destruct q; try discriminate; cbn; exists J, nx, bit, j0; (split; [exact Hn|]); (split; [exact Hk|]); split; auto.
Qed.
Lemma knode_forced : forall c1 q snap (Kont : Z -> config -> Prop) (J : Type) (nx : J -> config) (j0 : J),
fallible q = false -> (forall p, q <> KJunk p) ->
node_ok segs c1 J (fun _ => []) nx ->
(forall j, Kont 1 (nx j)) ->
knode segs c1 q snap Kont.
Proof.
intros c1 q snap Kont J nx j0 Hf Hnj Hn Hk.
destruct q; try discriminate; try (exfalso; eapply Hnj; reflexivity);
cbn; exists J, nx, (fun _ => 1), j0; (split; [exact Hn|]); split; auto.
Qed.
Lemma knode_junk : forall c1 p snap (Kont : Z -> config -> Prop) z,
0 <= z < 256 -> Kont z c1 -> knode segs c1 (KJunk p) snap Kont.
Proof. intros c1 p snap Kont z Hz Hk. cbn. exists z. auto. Qed.
Lemma mreal_ask {R} : forall c q snap (k : Z -> itree astate R) Q,
SR segs c (fun c1 => knode segs c1 q snap (fun z c2 => mreal segs c2 (k z) Q)) ->
mreal segs c (IAsk q snap k) Q.
Proof. intros. exact H. Qed.
Lemma mreal_leaf {R} : forall c (r : R) Q, SR segs c (Q r) -> mreal segs c (IRet r) Q.
Proof. intros. exact H. Qed.
Definition brk_eff (regs : bvmap 5 word) (model : Model) (r : word) : SyscallEffect :=
mkEffectU r [] (brk_zeros (getr regs 10) r (vm_brk (m_vmmaps model)))
(brk_unmaps r (vm_brk (m_vmmaps model))) [] [].
Definition brk_J (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model) : Type :=
{r : word | brk_resolution_ok model (getr regs 10) r /\
~ spurious_refusal_cfg mcfg (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) model (brk_eff regs model r)}.
Definition brk_nx (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model)
(i : brk_J regs pc mem rom model) : config :=
let r := proj1_sig i in
mkCfg (mkst (regupd regs 10 r) (v_addi pc 4)
(apply_zeros (apply_unmaps mem (brk_unmaps r (vm_brk (m_vmmaps model))))
(brk_zeros (getr regs 10) r (vm_brk (m_vmmaps model)))) rom)
(brk_model (getr regs 10) r model).
Lemma brk_spec_ok : forall regs pc mem rom model r,
bv_unsigned (getr regs 17) = 214 -> brk_resolution_ok model (getr regs 10) r ->
syscall_spec (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) model
(Ok (brk_eff regs model r) (brk_model (getr regs 10) r model) []).
Proof.
intros regs pc mem rom model r Hno Hr.
pose proof (brk_ok_intro segs (pend_at regs pc mem rom) (getr regs 17) model r Hno) as H.
rewrite pend_gpr0 in H. exact (H Hr).
Qed.
Lemma brk_J_inh : forall regs pc mem rom model,
bv_unsigned (getr regs 17) = 214 -> inhabited (brk_J regs pc mem rom model).
Proof.
intros regs pc mem rom model Hno.
destruct (exists_nonspurious mcfg (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) model _ _ _
(brk_spec_ok regs pc mem rom model _ Hno (brk_resolution_ok_keep model (getr regs 10))))
as (eff & m' & evs & Hs & Hns).
apply (brk_ok_iff segs (pend_at regs pc mem rom) (getr regs 17) model eff m' evs Hno) in Hs.
rewrite pend_gpr0 in Hs. destruct Hs as (Heff & _ & Hr & _).
constructor. exists (eff_ret eff). split; [exact Hr|]. unfold brk_eff. rewrite <- Heff. exact Hns.
Qed.
Lemma node_brk : forall regs pc mem rom model,
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 214 ->
node_ok segs (mkCfg (pend_at regs pc mem rom) model) (brk_J regs pc mem rom model)
(fun _ => []) (brk_nx regs pc mem rom model).
Proof.
intros regs pc mem rom model Hh Hlz Hno.
destruct (brk_J_inh regs pc mem rom model Hno) as [i0].
pose (J := brk_J regs pc mem rom model).
pose (ef := fun i : J => brk_eff regs model (proj1_sig i)).
pose (md := fun i : J => brk_model (getr regs 10) (proj1_sig i) model).
assert (Hn : node_ok segs (mkCfg (pend_at regs pc mem rom) model) J (fun _ => [])
(fun i => mkCfg (advance_past_svc (apply_effect (pend_at regs pc mem rom) (ef i))) (md i))).
{ apply (node_chk_cfg segs (pend_at regs pc mem rom) model (getr regs 17) J i0 ef md (fun _ => []) Hh eq_refl).
+ intros [r [Hr Hns]]. unfold ef, md; cbn [proj1_sig]. apply check_syscall_ok_iff.
apply brk_spec_ok; assumption.
+ intros [r Hr]. unfold md. rewrite brk_model_halted. exact Hh.
+ intros [r Hr]. unfold md. apply brk_model_lazy. exact Hlz.
+ intros eff m' evs Hk. apply check_syscall_ok_iff in Hk.
apply (brk_ok_iff segs (pend_at regs pc mem rom) (getr regs 17) model eff m' evs Hno) in Hk.
rewrite pend_gpr0 in Hk. destruct Hk as (Heff & -> & Hr & ->).
destruct (classic (spurious_refusal_cfg mcfg (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) model eff))
as [Hsp | Hns].
* right. split; [exact Hsp | rewrite brk_model_halted; exact Hh].
* left.
assert (Hns' : ~ spurious_refusal_cfg mcfg (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) model
(brk_eff regs model (eff_ret eff))) by (unfold brk_eff; rewrite <- Heff; exact Hns).
exists (exist _ (eff_ret eff) (conj Hr Hns')). unfold ef, md, brk_eff; cbn [proj1_sig]. rewrite <- Heff. auto.
+ intros [r [Hr Hns]]. exact Hns.
+ exact (rob_pend_mf segs regs pc mem rom model ltac:(rewrite Hno; exact memfree_214)). }
destruct Hn as [Hs [Hc Hrob]]. split; [| split; [| exact Hrob]].
- intros i. specialize (Hs i). unfold ef, md, brk_eff in Hs. rewrite adv_pend in Hs. cbn [eff_ret] in Hs.
unfold effmem in Hs. cbn [eff_unmaps eff_zeros eff_writes eff_copies apply_writes apply_copies] in Hs. exact Hs.
- intros e st Hst. destruct (Hc e st Hst) as (i & -> & ->). exists i. split; [reflexivity|].
unfold ef, md, brk_eff. rewrite adv_pend. cbn [eff_ret]. unfold effmem.
cbn [eff_unmaps eff_zeros eff_writes eff_copies apply_writes apply_copies]. reflexivity.
Qed.
Lemma knode_brk_query : forall regs pc mem rom model snap (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 214 -> getr regs 10 = Z_to_bv 64 0 ->
Kont 1 (mkCfg (mkst (regupd regs 10 (vm_brk (m_vmmaps model))) (v_addi pc 4) mem rom)
(brk_model (Z_to_bv 64 0) (vm_brk (m_vmmaps model)) model)) ->
knode segs (mkCfg (pend_at regs pc mem rom) model) KBrkQuery snap Kont.
Proof.
intros regs pc mem rom model snap Kont Hh Hlz Hno H0 HK.
destruct (brk_J_inh regs pc mem rom model Hno) as [i0].
eapply (knode_forced _ KBrkQuery snap Kont _ (brk_nx regs pc mem rom model) i0);
[reflexivity | intros p; discriminate | apply node_brk; assumption |].
intros [r [Hr Hns]]. unfold brk_nx; cbn [proj1_sig].
pose proof Hr as Hr'. unfold brk_resolution_ok in Hr'. rewrite H0 in Hr'. apply brk_r_ok_query_iff in Hr'. subst r.
rewrite H0, brk_unmaps_keep, brk_zeros_query. cbn [apply_unmaps apply_zeros]. exact HK.
Qed.
Lemma knode_brk_grow : forall regs pc mem rom model snap (npages : Z) (Kont : Z -> config -> Prop),
let b := vm_brk (m_vmmaps model) in
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 214 ->
bv_unsigned (getr regs 10) = bv_unsigned b + PGSZ * npages ->
0 < npages -> 0 < bv_unsigned b -> bv_unsigned b mod page_size = 0 ->
bv_unsigned (vm_start_brk (m_vmmaps model)) <= bv_unsigned b ->
Kont 0 (mkCfg (mkst (regupd regs 10 b) (v_addi pc 4) mem rom) (brk_model (getr regs 10) b model)) ->
(Mmap.brk_grow_ok model (getr regs 10) (getr regs 10) = true ->
Kont 1 (mkCfg (mkst (regupd regs 10 (getr regs 10)) (v_addi pc 4)
(apply_zeros mem [(b, Z_to_bv 64 (PGSZ * npages))]) rom)
(brk_model (getr regs 10) (getr regs 10) model))) ->
(* 08b1429: the grant is needed only when no refusal is injected ([amf = false]); the ledger bounds that give it
   hold only there (YN03.ledger_ok). *)
(@amf AM = false -> mgrant snap (KBrkGrow npages) -> Mmap.brk_grow_ok model (getr regs 10) (getr regs 10) = true) ->
knode segs (mkCfg (pend_at regs pc mem rom) model) (KBrkGrow npages) snap Kont.
Proof using.
intros regs pc mem rom model snap npages Kont b Hh Hlz Hno Hreq Hn Hb0 Hbal Hs HK0 HK1 HG. subst b.
pose proof (u64_range (vm_brk (m_vmmaps model))) as Hbr.
assert (Hlt : bv_unsigned (vm_brk (m_vmmaps model)) < bv_unsigned (getr regs 10)) by (unfold PGSZ in Hreq; lia).
assert (Hreq0 : getr regs 10 <> Z_to_bv 64 0).
{ intro E. rewrite E in Hreq. change (bv_unsigned (Z_to_bv 64 0)) with 0 in Hreq. unfold PGSZ in Hreq. lia. }
assert (Hru : page_round_up_Z (bv_unsigned (getr regs 10)) = bv_unsigned (vm_brk (m_vmmaps model)) + PGSZ * npages).
{ rewrite Hreq. apply page_round_up_Z_aligned; [unfold PGSZ; lia|].
unfold page_size, PGSZ in *. rewrite Z.add_mod, Hbal by lia. rewrite Z.mul_comm, Z_mod_mult. reflexivity. }
pose proof (brk_resolution_ok_grow_iff model (getr regs 10)) as Hiff. cbv zeta in Hiff.
set (bit := fun i : brk_J regs pc mem rom model =>
if bv_eqb (proj1_sig i) (getr regs 10) then 1 else 0).
destruct (brk_J_inh regs pc mem rom model Hno) as [i0].
eapply (knode_granted04 _ (KBrkGrow npages) snap Kont _ (brk_nx regs pc mem rom model) bit i0);
[reflexivity | reflexivity | apply node_brk; assumption | | |].
- intros j. unfold bit. destruct (bv_eqb _ _); auto.
- apply if_amf_intro. intros Eaf Hm. left. intros [r [Hr Hns]]. pose proof (HG Eaf Hm) as G. unfold bit; cbn [proj1_sig].
destruct (proj1 (Hiff _ Hs Hlt) Hr) as [-> | [-> _]]; [exfalso | rewrite bv_eqb_refl; reflexivity].
apply Hns.
assert (Hgr : brk_resolution_ok model (getr regs 10) (getr regs 10)) by (apply (proj2 (Hiff _ Hs Hlt)); right; auto).
assert (Hne : bv_eqb (getr regs 10) (vm_brk (m_vmmaps model)) = false)
by (apply bv_eqb_neq; intros E; rewrite E in Hlt; lia).
apply (spurious_m _ _ _ Eaf).
apply (refusal_spurious_of_grant ACFG _ model _ (brk_eff regs model (getr regs 10))
(brk_model (getr regs 10) (getr regs 10) model) []).
+ apply acfg_family_off_214. exact Hno.
+ unfold brk_eff; cbn [eff_ret].
rewrite (refusal_b_214 (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) model _ Hno).
change (in_arg (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) 0) with (getr regs 10).
unfold brk_refusal_b, min_brk. rewrite Hne. rewrite !andb_true_iff. repeat split.
* apply negb_true_iff. unfold w_is0. apply bv_eqb_neq. exact Hreq0.
* apply negb_true_iff. apply Z.ltb_ge. lia.
* apply bv_eqb_refl.
+ apply brk_spec_ok; assumption.
+ unfold brk_eff; cbn [eff_ret].
rewrite (refusal_b_214 (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) model _ Hno).
change (in_arg (sys_input segs (pend_at regs pc mem rom) (getr regs 17)) 0) with (getr regs 10).
unfold brk_refusal_b. rewrite Hne. rewrite !andb_false_r. reflexivity.
- intros [r [Hr Hns]]. unfold bit, brk_nx; cbn [proj1_sig].
destruct (proj1 (Hiff _ Hs Hlt) Hr) as [-> | [-> G]].
+ rewrite (bv_eqb_neq _ _) by (intros E; rewrite E in Hlt; lia).
rewrite brk_zeros_keep, brk_unmaps_keep. cbn [apply_unmaps apply_zeros]. exact HK0.
+ rewrite bv_eqb_refl.
rewrite (brk_unmaps_grow (getr regs 10) (vm_brk (m_vmmaps model))) by lia.
rewrite (brk_zeros_aligned_grow (getr regs 10) (getr regs 10) (vm_brk (m_vmmaps model)) Hreq0 Hb0 Hlt Hbal), Hru.
replace (bv_unsigned (vm_brk (m_vmmaps model)) + PGSZ * npages - bv_unsigned (vm_brk (m_vmmaps model))) with (PGSZ * npages) by lia.
cbn [apply_unmaps]. apply HK1. exact G.
Qed.
Definition mmap_rw_J (hint : word) (model : Model) (nZ : Z) : Type := mmap_rw_J04 hint model nZ.
Definition mmap_rw_nx (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model)
(i : mmap_rw_J (getr regs 10) model (page_round_up_Z (bv_unsigned (getr regs 11)))) : config :=
match i with
| inl e => mkCfg (mkst (regupd regs 10 (errno_ret (proj1_sig e))) (v_addi pc 4) mem rom) model
| inr a => mkCfg (mkst (regupd regs 10 (proj1_sig a)) (v_addi pc 4)
(apply_zeros mem [(proj1_sig a, page_round_up (getr regs 11))]) rom)
(mmap_model (proj1_sig a) (page_round_up (getr regs 11)) model)
end.
Lemma node_mmap_rw : forall regs pc mem rom model,
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 222 ->
getr regs 11 <> Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 3 ->
getr regs 13 = Z_to_bv 64 34 -> getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
place_declined_b (m_kernel model) (m_vmmaps model) (getr regs 10)
  (page_round_up_Z (bv_unsigned (getr regs 11))) = false ->
node_ok segs (mkCfg (pend_at regs pc mem rom) model)
(mmap_rw_J (getr regs 10) model (page_round_up_Z (bv_unsigned (getr regs 11))))
(fun _ => []) (mmap_rw_nx regs pc mem rom model).
Proof.
intros regs pc mem rom model Hh Hlz Hno Hlen Hprot Hflags Hfd Hoff Hdecl.
destruct (node_mmap_rw04 segs regs pc mem rom model Hh Hlz Hno Hlen Hprot Hflags Hfd Hoff Hdecl) as [Hs [Hc Hrob]].
split; [| split; [| exact Hrob]].
- intros i. specialize (Hs i). destruct i as [[e He]|[a Ha]]; unfold mmap_rw_ef04, mmap_rw_md04, mmap_rw_nx in *; cbn [proj1_sig] in *;
rewrite adv_pend in Hs; cbn [eff_ret] in Hs; [rewrite effmem_ret_only in Hs | rewrite effmem_zeros in Hs]; exact Hs.
- intros e st Hst. destruct (Hc e st Hst) as (i & -> & ->). exists i. split; [reflexivity|].
destruct i as [[e He]|[a Ha]]; unfold mmap_rw_ef04, mmap_rw_md04, mmap_rw_nx; cbn [proj1_sig]; rewrite adv_pend; cbn [eff_ret];
[rewrite effmem_ret_only | rewrite effmem_zeros]; reflexivity.
Qed.
Lemma mmap_rw_refused : forall regs pc mem rom model len,
m_halted model = None -> bv_unsigned (getr regs 17) = 222 ->
getr regs 11 = Z_to_bv 64 len -> 0 < len < 2 ^ 63 -> getr regs 12 = Z_to_bv 64 3 ->
getr regs 13 = Z_to_bv 64 34 -> getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
vm_limit (m_vmmaps model) < vm_backing_used model + page_round len ->
budget_refused_at segs (mkCfg (pend_at regs pc mem rom) model).
Proof using.
intros regs pc mem rom model len Hh Hno Hlen Hrange Hprot Hflags Hfd Hoff Hb.
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0).
{ rewrite Hlen. intros E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E.
change (bv_wrap 64 0) with 0 in E. rewrite bv_wrap_small in E; [lia | change (bv_modulus 64) with (2 ^ 64); lia]. }
assert (Hru : page_round_up_Z (bv_unsigned (getr regs 11)) = page_round len).
{ rewrite Hlen, Z_to_bv_unsigned, bv_wrap_small by (change (bv_modulus 64) with (2 ^ 64); lia).
unfold page_round_up_Z, page_round, page_size, PGSZ. reflexivity. }
assert (Hnb : Mmap.mmap_noreserve_backed_ok (Z_to_bv 64 34) model (page_round len) = false).
{ unfold Mmap.mmap_noreserve_backed_ok. replace (Mmap.mmap_noreserve_b (Z_to_bv 64 34)) with false by (vm_compute; reflexivity).
cbv beta iota. apply Z.leb_gt. lia. }
assert (Hw : w_is0 (getr regs 11) = false) by (unfold w_is0; apply bv_eqb_neq; exact Hlen0).
split; [exact Hh|]. right. exists (getr regs 17). split; [reflexivity|]. left.
cbn [cfg_ms cfg_model]. unfold alloc_budget_refused_b. cbv zeta.
rewrite si_sysno, Hno, si_arg0, si_arg1, si_arg2, si_arg3, si_arg4, si_arg5, Hprot, Hflags, Hfd, Hoff.
unfold Mmap.mmap_budget_refused_b. cbv zeta. rewrite Hw, Hru, Hnb. reflexivity.
Qed.
Lemma knode_mmap_rw : forall regs pc mem rom model snap (len : Z) (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 222 ->
getr regs 11 = Z_to_bv 64 len -> 0 < len < 2 ^ 63 -> getr regs 12 = Z_to_bv 64 3 ->
getr regs 13 = Z_to_bv 64 34 -> getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
place_declined_b (m_kernel model) (m_vmmaps model) (getr regs 10)
  (page_round_up_Z (bv_unsigned (getr regs 11))) = false ->
(forall e, In e mmap_errnos ->
Kont 0 (mkCfg (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom) model)) ->
(forall a, grant_ok (getr regs 10) model a (page_round len) = true ->
Kont 1 (mkCfg (mkst (regupd regs 10 a) (v_addi pc 4) (apply_zeros mem [(a, Z_to_bv 64 (page_round len))]) rom)
(mmap_model a (Z_to_bv 64 (page_round len)) model))) ->
(* 08b1429: needed only when no refusal is injected, as for [knode_brk_grow]. *)
(@amf AM = false -> mgrant snap (KMmapRW len) -> vm_backing_used model + page_round len <= vm_limit (m_vmmaps model) ->
exists a, grant_ok (getr regs 10) model a (page_round len) = true) ->
knode segs (mkCfg (pend_at regs pc mem rom) model) (KMmapRW len) snap Kont.
Proof using.
intros regs pc mem rom model snap len Kont Hh Hlz Hno Hlen Hrange Hprot Hflags Hfd Hoff Hdecl HK0 HK1 HG.
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0).
{ rewrite Hlen. intros E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E.
change (bv_wrap 64 0) with 0 in E. rewrite bv_wrap_small in E; [lia | change (bv_modulus 64) with (2 ^ 64); lia]. }
assert (Hru : page_round_up_Z (bv_unsigned (getr regs 11)) = page_round len).
{ rewrite Hlen, Z_to_bv_unsigned, bv_wrap_small by (change (bv_modulus 64) with (2 ^ 64); lia).
unfold page_round_up_Z, page_round, page_size, PGSZ. reflexivity. }
assert (Hpr : page_round_up (getr regs 11) = Z_to_bv 64 (page_round len)).
{ unfold page_round_up. rewrite Hru. reflexivity. }
assert (Hn0 : 0 < page_round_up_Z (bv_unsigned (getr regs 11)) /\ page_round_up_Z (bv_unsigned (getr regs 11)) mod page_size = 0).
{ apply mmap_grant_len_ok. unfold w_is0. apply bv_eqb_neq. exact Hlen0. }
set (bit := fun i : mmap_rw_J (getr regs 10) model (page_round_up_Z (bv_unsigned (getr regs 11))) =>
match i with inl _ => 0 | inr _ => 1 end).
eapply (knode_granted04 _ (KMmapRW len) snap Kont _ (mmap_rw_nx regs pc mem rom model) bit
(mmap_rw_wit04 (getr regs 10) model _ (proj1 Hn0) (proj2 Hn0)));
[reflexivity | reflexivity | apply node_mmap_rw; assumption | | |].
- intros [|]; cbn; auto.
- apply if_amf_intro. intros Eaf Hm.
destruct (Z_le_gt_dec (vm_backing_used model + page_round len) (vm_limit (m_vmmaps model))) as [Hb|Hb].
+ left. destruct (HG Eaf Hm Hb) as (a & Ha). rewrite <- Hru in Ha.
intros [[e [He Hrf]] | [a' Ha']]; unfold bit; [|reflexivity].
exfalso. apply (if_amf_elim _ Eaf) in Hrf. rewrite (grant_ok_not_refusable _ _ _ _ Ha) in Hrf. discriminate Hrf.
+ right. apply (mmap_rw_refused regs pc mem rom model len); try assumption. lia.
- intros [[e [He Hrf]] | [a Ha]]; unfold bit, mmap_rw_nx; cbn [proj1_sig].
+ apply HK0. exact He.
+ rewrite Hpr. apply HK1. rewrite <- Hru. exact Ha.
Qed.
Definition munmap_nx (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model) (_ : unit) : config :=
mkCfg (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4)
(apply_unmaps mem [(getr regs 10, page_round_up (getr regs 11))]) rom)
(munmap_model (getr regs 10) (page_round_up (getr regs 11)) model).
Lemma node_munmap : forall regs pc mem rom model,
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 215 ->
bv_unsigned (getr regs 10) mod page_size = 0 -> getr regs 11 <> Z_to_bv 64 0 ->
bv_unsigned (getr regs 10) + page_round_up_Z (bv_unsigned (getr regs 11)) <= TASK_SIZE ->
map_has (vm_maps (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true ->
(* 08b1429: 215 joined alloc_mark_sysnos, so under a may-fail mode munmap may answer an errno of
   munmap_errnos and this node's single `unit` success child would be an incomplete account.  At
   ACFG (amf = false) that answer is an injected, filtered refusal and the one child stands --
   which is exactly what [YK15.node_munmap_cfg] asks for and all this proof now needs. *)
@amf AM = false ->
node_ok segs (mkCfg (pend_at regs pc mem rom) model) unit (fun _ => []) (munmap_nx regs pc mem rom model).
Proof.
intros regs pc mem rom model Hh Hlz Hno Hal Hlen Hnw Hhas Hamf.
assert (Hargs : munmap_args_ok (pend_at regs pc mem rom) model).
{ unfold munmap_args_ok. rewrite pend_gpr0, pend_gpr1. auto. }
assert (E : munmap_nx regs pc mem rom model tt =
mkCfg (advance_past_svc (apply_effect (pend_at regs pc mem rom) (munmap_eff (pend_at regs pc mem rom))))
(munmap_model (ms_gpr (pend_at regs pc mem rom) 0) (page_round_up (ms_gpr (pend_at regs pc mem rom) 1)) model)).
{ unfold munmap_nx, munmap_eff. rewrite pend_gpr0, pend_gpr1, adv_pend. cbn [eff_ret]. rewrite effmem_unmaps. reflexivity. }
(* 08b1429: 215 joined alloc_mark_sysnos, so [transparent_nonalloc_no] no longer gives
   [cfg_transparent] here and [node_ok_of_pnode] cannot be opened -- the error was
   `Unable to unify "false" with "alloc_no_b 215"`.  Under ACFG the ENOMEM answer is a filtered
   spurious refusal, which is exactly [YK15.node_munmap_cfg].
   Its next function is the inlined cfg where this statement's is [munmap_nx], and
   [E] above is precisely their equality at [tt], so the three [node_ok] conjuncts
   are transported pointwise rather than through functional extensionality --
   the same shape [node_mprotect_rw] below uses. *)
destruct (@node_munmap_cfg segs AM Hamf (pend_at regs pc mem rom) model (getr regs 17) _
Hh eq_refl Hno Hargs
ltac:(apply materialize_model_accesses_no_lazy; exact (munmap_model_no_lazy _ _ _ Hlz)))
as [Hs [Hc Hrob]].
split; [| split; [| exact Hrob]].
- intros []. rewrite E. exact (Hs tt).
- intros e st Hst. destruct (Hc e st Hst) as (i & -> & ->).
exists tt. split; [reflexivity|]. rewrite E. reflexivity.
Qed.
(* 08b1429: under a may-fail mode munmap may answer an errno of [munmap_errnos] (the model's
   [munmap_spec] puts it under an [alt] beside the success), with the state unchanged and the map still in
   place; musl's callers ignore the answer.  [KMunmap] is not [fallible], so every child of the node carries
   the answer 1 and the refused child continues where the success does (with the map leaked, YN03.ledger_ok).
   The caller walks that child; at [AcfgMode] the answer is a filtered spurious refusal and the premise is
   vacuous. *)
Definition munmap_err_nx (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model) (e : Z) : config :=
mkCfg (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom) model.
Lemma knode_munmap : forall regs pc mem rom model snap (r : nat) (len : Z) (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 215 ->
bv_unsigned (getr regs 10) mod page_size = 0 -> getr regs 11 <> Z_to_bv 64 0 ->
bv_unsigned (getr regs 10) + page_round_up_Z (bv_unsigned (getr regs 11)) <= TASK_SIZE ->
map_has (vm_maps (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true ->
(@amf AM = true -> forall e, In e munmap_errnos -> Kont 1 (munmap_err_nx regs pc mem rom model e)) ->
Kont 1 (munmap_nx regs pc mem rom model tt) ->
knode segs (mkCfg (pend_at regs pc mem rom) model) (KMunmap r len) snap Kont.
Proof.
intros regs pc mem rom model snap r len Kont Hh Hlz Hno Hal Hlen Hnw Hhas HKf HK.
destruct (@amf AM) eqn:Ham.
- assert (Hargs : munmap_args_ok (pend_at regs pc mem rom) model).
{ unfold munmap_args_ok. rewrite pend_gpr0, pend_gpr1. auto. }
assert (E : munmap_nx regs pc mem rom model tt =
mkCfg (advance_past_svc (apply_effect (pend_at regs pc mem rom) (munmap_eff (pend_at regs pc mem rom))))
(munmap_model (ms_gpr (pend_at regs pc mem rom) 0) (page_round_up (ms_gpr (pend_at regs pc mem rom) 1)) model)).
{ unfold munmap_nx, munmap_eff. rewrite pend_gpr0, pend_gpr1, adv_pend. cbn [eff_ret]. rewrite effmem_unmaps. reflexivity. }
assert (EF : forall e, munmap_err_nx regs pc mem rom model e =
mkCfg (advance_past_svc (set_gpr0 (pend_at regs pc mem rom) (errno_ret e))) model).
{ intros e. unfold munmap_err_nx. rewrite adv_pend_set. reflexivity. }
destruct (@node_munmap_mf segs AM Ham (pend_at regs pc mem rom) model (getr regs 17) _ Hh Hlz eq_refl Hno Hargs
ltac:(apply materialize_model_accesses_no_lazy; exact (munmap_model_no_lazy _ _ _ Hlz))) as [Hs [Hc Hrob]].
eapply (knode_forced _ (KMunmap r len) snap Kont (option {e : Z | In e munmap_errnos})
(fun i => match i with
          | None => munmap_nx regs pc mem rom model tt
          | Some e => munmap_err_nx regs pc mem rom model (proj1_sig e)
          end) None);
[reflexivity | intros p; discriminate | | intros [[e He]|]; [exact (HKf ltac:(first [exact Ham | reflexivity]) e He) | exact HK]].
split; [| split; [| exact Hrob]].
+ intros [[e He]|]; cbn beta iota; [rewrite EF; exact (Hs (Some (exist _ e He))) | rewrite E; exact (Hs None)].
+ intros e0 st Hst. destruct (Hc e0 st Hst) as (i & -> & ->). exists i. split; [reflexivity|].
destruct i as [[e He]|]; cbn beta iota; [rewrite EF | rewrite E]; reflexivity.
- eapply (knode_forced _ (KMunmap r len) snap Kont unit (munmap_nx regs pc mem rom model) tt);
[reflexivity | intros p; discriminate | apply node_munmap; assumption | intros []; exact HK].
Qed.
Definition mmap_none_J (hint : word) (model : Model) (nZ : Z) : Type := mmap_none_J04 hint model nZ.
Definition mmap_none_nx (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model)
(i : mmap_none_J (getr regs 10) model (page_round_up_Z (bv_unsigned (getr regs 11)))) : config :=
match i with
| inl e => mkCfg (mkst (regupd regs 10 (errno_ret (proj1_sig e))) (v_addi pc 4) mem rom) model
| inr a => mkCfg (mkst (regupd regs 10 (proj1_sig a)) (v_addi pc 4)
(apply_unmaps mem [(proj1_sig a, page_round_up (getr regs 11))]) rom)
(mmap_none_model (proj1_sig a) (page_round_up (getr regs 11)) model)
end.
Lemma node_mmap_none : forall regs pc mem rom model,
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 222 ->
getr regs 11 <> Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 34 ->
getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
place_declined_b (m_kernel model) (m_vmmaps model) (getr regs 10)
  (page_round_up_Z (bv_unsigned (getr regs 11))) = false ->
node_ok segs (mkCfg (pend_at regs pc mem rom) model)
(mmap_none_J (getr regs 10) model (page_round_up_Z (bv_unsigned (getr regs 11))))
(fun _ => []) (mmap_none_nx regs pc mem rom model).
Proof.
intros regs pc mem rom model Hh Hlz Hno H1 H2 H3 H4 H5 Hdecl.
destruct (node_mmap_none04 segs regs pc mem rom model Hh Hlz Hno H1 H2 H3 H4 H5 Hdecl) as [Hs [Hc Hrob]].
split; [| split; [| exact Hrob]].
- intros i. specialize (Hs i). destruct i as [[e He]|[a Ha]]; unfold mmap_none_ef04, mmap_none_md04, mmap_none_nx in *; cbn [proj1_sig] in *;
rewrite adv_pend in Hs; cbn [eff_ret] in Hs; [rewrite effmem_ret_only in Hs | rewrite effmem_unmaps in Hs]; exact Hs.
- intros e st Hst. destruct (Hc e st Hst) as (i & -> & ->). exists i. split; [reflexivity|].
destruct i as [[e He]|[a Ha]]; unfold mmap_none_ef04, mmap_none_md04, mmap_none_nx; cbn [proj1_sig]; rewrite adv_pend; cbn [eff_ret];
[rewrite effmem_ret_only | rewrite effmem_unmaps]; reflexivity.
Qed.
Lemma knode_mmap_none : forall regs pc mem rom model snap (len : Z) (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 222 ->
getr regs 11 = Z_to_bv 64 len -> 0 < len < 2 ^ 63 -> getr regs 12 = Z_to_bv 64 0 ->
getr regs 13 = Z_to_bv 64 34 -> getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
place_declined_b (m_kernel model) (m_vmmaps model) (getr regs 10)
  (page_round_up_Z (bv_unsigned (getr regs 11))) = false ->
(forall e, In e mmap_errnos ->
Kont 0 (mkCfg (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom) model)) ->
(forall a, place_ok (getr regs 10) model a (page_round len) = true ->
Kont 1 (mkCfg (mkst (regupd regs 10 a) (v_addi pc 4) (apply_unmaps mem [(a, Z_to_bv 64 (page_round len))]) rom)
(mmap_none_model a (Z_to_bv 64 (page_round len)) model))) ->
(* 08b1429: needed only when no refusal is injected, as for [knode_brk_grow]. *)
(@amf AM = false -> mgrant snap (KMmapNone len) -> exists a, place_ok (getr regs 10) model a (page_round len) = true) ->
knode segs (mkCfg (pend_at regs pc mem rom) model) (KMmapNone len) snap Kont.
Proof using.
intros regs pc mem rom model snap len Kont Hh Hlz Hno Hlen Hrange H2 H3 H4 H5 Hdecl HK0 HK1 HG.
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0).
{ rewrite Hlen. intros E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E.
change (bv_wrap 64 0) with 0 in E. rewrite bv_wrap_small in E; [lia | change (bv_modulus 64) with (2 ^ 64); lia]. }
assert (Hru : page_round_up_Z (bv_unsigned (getr regs 11)) = page_round len).
{ rewrite Hlen, Z_to_bv_unsigned, bv_wrap_small by (change (bv_modulus 64) with (2 ^ 64); lia). reflexivity. }
assert (Hpr : page_round_up (getr regs 11) = Z_to_bv 64 (page_round len)) by (unfold page_round_up; rewrite Hru; reflexivity).
assert (Hn0 : 0 < page_round_up_Z (bv_unsigned (getr regs 11)) /\ page_round_up_Z (bv_unsigned (getr regs 11)) mod page_size = 0).
{ apply mmap_grant_len_ok. unfold w_is0. apply bv_eqb_neq. exact Hlen0. }
set (bit := fun i : mmap_none_J (getr regs 10) model (page_round_up_Z (bv_unsigned (getr regs 11))) =>
match i with inl _ => 0 | inr _ => 1 end).
eapply (knode_granted04 _ (KMmapNone len) snap Kont _ (mmap_none_nx regs pc mem rom model) bit
(mmap_none_wit04 (getr regs 10) model _ (proj1 Hn0) (proj2 Hn0)));
[reflexivity | reflexivity | apply node_mmap_none; assumption | | |].
- intros [|]; cbn; auto.
- apply if_amf_intro. intros Eaf Hm. left. destruct (HG Eaf Hm) as (a & Ha). rewrite <- Hru in Ha.
intros [[e [He Hrf]] | [a' Ha']]; unfold bit; [|reflexivity].
exfalso. apply (if_amf_elim _ Eaf) in Hrf. rewrite (place_ok_not_refusable _ _ _ _ Ha) in Hrf. discriminate Hrf.
- intros [[e [He Hrf]] | [a Ha]]; unfold bit, mmap_none_nx; cbn [proj1_sig].
+ apply HK0. exact He.
+ rewrite Hpr. apply HK1. rewrite <- Hru. exact Ha.
Qed.
Definition mprotect_J (model : Model) (addr n : word) : Type := mprotect_J04 model addr n.
Definition mprotect_nx (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model)
(i : mprotect_J model (getr regs 10) (page_round_up (getr regs 11))) : config :=
match i with
| inl e => mkCfg (mkst (regupd regs 10 (errno_ret (proj1_sig e))) (v_addi pc 4) mem rom) model
| inr _ => mkCfg (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4)
(apply_zeros mem [(getr regs 10, page_round_up (getr regs 11))]) rom)
(mprotect_model (getr regs 10) (page_round_up (getr regs 11)) model)
end.
Lemma node_mprotect_rw : forall regs pc mem rom model,
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 226 ->
bv_unsigned (getr regs 10) mod page_size = 0 ->
getr regs 11 <> Z_to_bv 64 0 ->
bv_unsigned (getr regs 10) + page_round_up_Z (bv_unsigned (getr regs 11)) < two_pow_64 ->
getr regs 12 = Z_to_bv 64 3 ->
map_contains (vm_noaccess (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true ->
map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true ->
region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model)))
  (getr regs 10) (page_round_up (getr regs 11)) = true ->
node_ok segs (mkCfg (pend_at regs pc mem rom) model)
(mprotect_J model (getr regs 10) (page_round_up (getr regs 11)))
(fun _ => []) (mprotect_nx regs pc mem rom model).
Proof.
intros regs pc mem rom model Hh Hlz Hno Hal Hlen Hnw Hprot Hna Hma Hvd.
destruct (node_mprotect_rw04 segs regs pc mem rom model Hh Hlz Hno Hal Hlen Hnw Hprot Hna Hma Hvd) as [Hs [Hc Hrob]].
split; [| split; [| exact Hrob]].
- intros i. specialize (Hs i). destruct i as [[e He]|[[] Hb]]; unfold mprotect_ef04, mprotect_md04, mprotect_nx in *; cbn [proj1_sig] in *;
rewrite adv_pend in Hs; cbn [eff_ret] in Hs; [rewrite effmem_ret_only in Hs | rewrite effmem_zeros in Hs]; exact Hs.
- intros e st Hst. destruct (Hc e st Hst) as (i & -> & ->). exists i. split; [reflexivity|].
destruct i as [[e He]|[[] Hb]]; unfold mprotect_ef04, mprotect_md04, mprotect_nx; cbn [proj1_sig]; rewrite adv_pend; cbn [eff_ret];
[rewrite effmem_ret_only | rewrite effmem_zeros]; reflexivity.
Qed.
Lemma mprotect_rw_refused : forall regs pc mem rom model,
m_halted model = None -> bv_unsigned (getr regs 17) = 226 ->
bv_unsigned (getr regs 10) mod page_size = 0 -> getr regs 11 = Z_to_bv 64 4096 ->
bv_unsigned (getr regs 10) + 4096 < two_pow_64 -> getr regs 12 = Z_to_bv 64 3 ->
map_contains (vm_noaccess (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
mprotect_budget_ok model (getr regs 10) (Z_to_bv 64 4096) = false ->
(* 08b1429: Mprotect.mprotect_budget_refused_b carries check_mprotect's vDSO gate too -- "the pair's
   gate answers unmodeled, which is not a refusal, so the mark must not fire there either"
   (rocq-linux-process-semantics@75d69e00:theories/LinuxProcessSem/Sys/Mm/Mprotect.v:354-362). *)
region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model)))
  (getr regs 10) (Z_to_bv 64 4096) = true ->
budget_refused_at segs (mkCfg (pend_at regs pc mem rom) model).
Proof using.
intros regs pc mem rom model Hh Hno Hal Hlen Hnw Hprot Hna Hma Hb Hvd.
split; [exact Hh|]. right. exists (getr regs 17). split; [reflexivity|]. left.
cbn [cfg_ms cfg_model]. unfold alloc_budget_refused_b. cbv zeta.
rewrite si_sysno, Hno, si_arg0, si_arg1, si_arg2, Hlen, Hprot.
(* 08b1429: 226 joined alloc_mark_sysnos, so alloc_budget_refused_b now dispatches through a chain
   of literal `=?` tests before reaching the mprotect arm; `cbv zeta` alone no longer gets there. *)
cbn [Z.eqb Pos.eqb]. cbv beta iota zeta.
unfold Mprotect.mprotect_budget_refused_b. cbv zeta.
change (page_round_up_Z (bv_unsigned (Z_to_bv 64 4096))) with 4096.
change (mprotect_grows_conflict_b (Z_to_bv 64 3)) with false.
change (mprotect_modeled_b (Z_to_bv 64 3)) with true.
change (w_is0 (Z_to_bv 64 4096)) with false.
rewrite (proj2 (Z.eqb_eq _ _) Hal), (proj2 (Z.leb_gt _ _) Hnw), Hna, Hma, Hb, Hvd.
cbn [negb andb]. reflexivity.
Qed.
Lemma knode_mprotect : forall regs pc mem rom model snap (p : sptr) (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 226 ->
bv_unsigned (getr regs 10) mod page_size = 0 ->
getr regs 11 = Z_to_bv 64 4096 ->
bv_unsigned (getr regs 10) + 4096 < two_pow_64 ->
getr regs 12 = Z_to_bv 64 3 ->
map_contains (vm_noaccess (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
(* 08b1429: check_mprotect's vDSO gate *)
region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model)))
  (getr regs 10) (Z_to_bv 64 4096) = true ->
(forall e, In e mprotect_errnos ->
Kont 0 (mkCfg (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom) model)) ->
(mprotect_budget_ok model (getr regs 10) (Z_to_bv 64 4096) = true ->
Kont 1 (mkCfg (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4) (apply_zeros mem [(getr regs 10, Z_to_bv 64 4096)]) rom)
(mprotect_model (getr regs 10) (Z_to_bv 64 4096) model))) ->
knode segs (mkCfg (pend_at regs pc mem rom) model) (KMprotect p) snap Kont.
Proof using.
intros regs pc mem rom model snap p Kont Hh Hlz Hno Hal Hlen Hnw Hprot Hna Hma Hvd HK0 HK1.
assert (Hpr : page_round_up (getr regs 11) = Z_to_bv 64 4096) by (rewrite Hlen; reflexivity).
assert (HprZ : page_round_up_Z (bv_unsigned (getr regs 11)) = 4096) by (rewrite Hlen; reflexivity).
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0) by (rewrite Hlen; discriminate).
set (bit := fun i : mprotect_J model (getr regs 10) (page_round_up (getr regs 11)) =>
match i with inl _ => 0 | inr _ => 1 end).
eapply (knode_granted04 _ (KMprotect p) snap Kont _ (mprotect_nx regs pc mem rom model) bit
(mprotect_wit04 model (getr regs 10) _));
[reflexivity | reflexivity | apply node_mprotect_rw; try assumption; try (rewrite HprZ; exact Hnw); rewrite Hpr; assumption | | |].
- intros [|]; cbn; auto.
- apply if_amf_intro. intros Eaf _. destruct (mprotect_budget_ok model (getr regs 10) (Z_to_bv 64 4096)) eqn:Hb.
+ left. rewrite <- Hpr in Hb. intros [[e [He Hb']] | [[] Hb']]; unfold bit; [|reflexivity].
exfalso. apply (if_amf_elim _ Eaf) in Hb'. rewrite Hb in Hb'. discriminate Hb'.
+ right. apply (mprotect_rw_refused regs pc mem rom model); assumption.
- intros [[e [He Hb]] | [[] Hb]]; unfold bit, mprotect_nx; cbn [proj1_sig].
+ apply HK0. exact He.
+ rewrite Hpr. apply HK1. rewrite <- Hpr. exact Hb.
Qed.
Definition fixed_J : Type := fixed_J04.
Definition fixed_nx (regs : bvmap 5 word) (pc : word) (mem rom : word -> option byte) (model : Model) (i : fixed_J) : config :=
match i with
| inl e => mkCfg (mkst (regupd regs 10 (errno_ret (proj1_sig e))) (v_addi pc 4) mem rom) model
| inr (inl _) => mkCfg (mkst (regupd regs 10 (getr regs 10)) (v_addi pc 4)
(apply_unmaps mem [(getr regs 10, page_round_up (getr regs 11))]) rom)
(mmap_fixed_model (getr regs 10) (page_round_up (getr regs 11)) model)
| inr (inr e) => mkCfg (mkst (regupd regs 10 (errno_ret (proj1_sig e))) (v_addi pc 4)
(apply_unmaps mem [(getr regs 10, page_round_up (getr regs 11))]) rom)
(mmap_fixed_destroyed_model (getr regs 10) (page_round_up (getr regs 11)) model)
end.
Lemma node_mmap_fixed_none : forall regs pc mem rom model,
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 222 ->
getr regs 11 <> Z_to_bv 64 0 -> getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 50 ->
getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
bv_unsigned (getr regs 10) mod page_size = 0 -> 0 < bv_unsigned (getr regs 10) ->
bv_unsigned (getr regs 10) + page_round_up_Z (bv_unsigned (getr regs 11)) <= alloc_top (m_vmmaps model) ->
region_free (vm_reserved (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true ->
map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true ->
node_ok segs (mkCfg (pend_at regs pc mem rom) model) fixed_I04 (fun _ => [])
(fun i => fixed_nx regs pc mem rom model (fixed_of04 i)).
Proof.
intros regs pc mem rom model Hh Hlz Hno H1 H2 H3 H4 H5 Hal Hpos Hceil Hfree Hcont.
destruct (node_mmap_fixed_none04 segs regs pc mem rom model Hh Hlz Hno H1 H2 H3 H4 H5 Hal Hpos Hceil Hfree Hcont) as [Hs [Hc Hrob]].
assert (Ef : forall j, fixed_nx regs pc mem rom model j =
mkCfg (advance_past_svc (apply_effect (pend_at regs pc mem rom) (fixed_ef04 regs j))) (fixed_md04 regs model j)).
{ intros [[e He] | [[] | [e He]]]; cbn [fixed_nx fixed_ef04 fixed_md04 proj1_sig]; rewrite adv_pend; cbn [eff_ret];
[rewrite effmem_ret_only | rewrite effmem_unmaps | rewrite effmem_unmaps]; reflexivity. }
split; [| split; [| exact Hrob]].
- intros i. cbv beta. rewrite Ef. exact (Hs i).
- intros e st Hst. destruct (Hc e st Hst) as (i & -> & ->). exists i. cbv beta. rewrite Ef. split; reflexivity.
Qed.
Lemma knode_guard : forall regs pc mem rom model snap (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 222 ->
getr regs 11 = Z_to_bv 64 4096 -> getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 50 ->
getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
bv_unsigned (getr regs 10) mod page_size = 0 -> 0 < bv_unsigned (getr regs 10) ->
bv_unsigned (getr regs 10) + 4096 <= alloc_top (m_vmmaps model) ->
region_free (vm_reserved (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
(forall i : fixed_J, Kont 1 (fixed_nx regs pc mem rom model i)) ->
knode segs (mkCfg (pend_at regs pc mem rom) model) KGuard snap Kont.
Proof.
intros regs pc mem rom model snap Kont Hh Hlz Hno Hlen H2 H3 H4 H5 Hal Hpos Hceil Hfree Hcont HK.
assert (Hpr : page_round_up (getr regs 11) = Z_to_bv 64 4096) by (rewrite Hlen; reflexivity).
assert (HprZ : page_round_up_Z (bv_unsigned (getr regs 11)) = 4096) by (rewrite Hlen; reflexivity).
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0) by (rewrite Hlen; discriminate).
eapply (knode_forced _ KGuard snap Kont fixed_I04 (fun i => fixed_nx regs pc mem rom model (fixed_of04 i))
(fixed_in04 (inr (inl tt))));
[reflexivity | intros p; discriminate | | intros i; apply HK].
apply node_mmap_fixed_none; try assumption; rewrite ?HprZ, ?Hpr; assumption.
Qed.
End f.
End d.
