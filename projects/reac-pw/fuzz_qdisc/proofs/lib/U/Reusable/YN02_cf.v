(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YN02.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the place_declined_b premise of the model's mmap decline; the allocation mode the allocator record carries (a refused munmap leaves a leaked map); munmap's ENOMEM answer; the vvar/vDSO pair in the reserved ledger); internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-11: its comments call the build cluster by its name. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool Lia Classical_Prop.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import ExecutableSpecs.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys Require Import DispatchCompute.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import
YK11 YK0h YK0i YK14 YK1b YK15 YK0n YK0v YK02 YP0n YM06 YM02.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YO0i YO0f YO0d.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YM05.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable.R Require Import Cfg.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Export YN02.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YM06_cf YO0d_cf YN2c.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
Section d. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Section f.
Variable segs : list Segment.
Lemma mreal_cf_ask {R} : forall c q snap (k : Z -> itree astate R) Q,
SR_cfv segs c (fun c1 => knode_cf segs c1 q snap (fun z c2 => mreal_cf segs c2 (k z) Q)) ->
mreal_cf segs c (IAsk q snap k) Q.
Proof. intros. exact H. Qed.
Lemma mreal_cf_leaf {R} : forall c (r : R) Q, SR_cfv segs c (Q r) -> mreal_cf segs c (IRet r) Q.
Proof. intros. exact H. Qed.

Lemma kcf_vml_node : forall c (I : Type) evs (nx : I -> config),
  node_ok segs c I evs nx -> (forall i, vml (nx i) = vml c) ->
  forall e c2, sstep_cfg segs ACFG c e (SNext c2) -> vml c2 = vml c.
Proof using.
  intros c I evs nx [_ [Hc _]] HV e c2 Hs. destruct (Hc e (SNext c2) Hs) as (i & _ & E). injection E as ->. apply HV.
Qed.

Lemma kcf_not_refused : forall ms model x8,
  m_halted model = None -> ms_svc_pending ms = Some x8 ->
  (forall eff m' evs, syscall_spec (sys_input segs ms x8) model (Ok eff m' evs) -> m_vm_lazy m' = []) ->
  alloc_budget_refused_b (sys_input segs ms x8) model = false ->
  ~ budget_refused_at segs (mkCfg ms model).
Proof using.
  intros ms model x8 Hh Hsvc Hlz Hb Hr.
  rewrite (budget_refused_at_no_lazy_syscall segs ms model x8 Hh Hsvc Hlz) in Hr. congruence.
Qed.

Lemma kcf_backing_le_maps : forall m,
  m_vm_lazy m = [] -> m_vm_materialized m = [] ->
  vm_backing_used m <= State.live_bytes (vm_maps (m_vmmaps m)).
Proof using.
  intros m Hl Hm. unfold vm_backing_used, vm_backed_maps. rewrite Hl, Hm. cbn [maps_subtract_all length Z.of_nat].
  pose proof (maps_subtract_all_le (vm_noaccess (m_vmmaps m)) (vm_maps (m_vmmaps m))). lia.
Qed.

Lemma kcf_brk_vml : forall req r m, vm_limit (m_vmmaps (brk_model req r m)) = vm_limit (m_vmmaps m).
Proof using.
  intros req r m. unfold brk_model, with_brk_next. cbv zeta.
  assert (H : forall rs m0, m_vmmaps (forget_vm_ranges rs m0) = m_vmmaps m0).
  { induction rs as [|[a n] rs IH]; intros m0; [reflexivity|]. cbn [forget_vm_ranges]. rewrite IH. reflexivity. }
  rewrite H. reflexivity.
Qed.

Lemma kcf_brk_nx_vml : forall regs pc mem rom model i,
  vml (brk_nx segs regs pc mem rom model i) = vml (mkCfg (pend_at regs pc mem rom) model).
Proof using.
  intros regs pc mem rom model i. unfold vml, brk_nx. cbv zeta. cbn [cfg_model]. apply kcf_brk_vml.
Qed.

Lemma knode_cf_brk_query : forall regs pc mem rom model snap (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 214 -> getr regs 10 = Z_to_bv 64 0 ->
Kont 1 (mkCfg (mkst (regupd regs 10 (vm_brk (m_vmmaps model))) (v_addi pc 4) mem rom)
(brk_model (Z_to_bv 64 0) (vm_brk (m_vmmaps model)) model)) ->
knode_cf segs (mkCfg (pend_at regs pc mem rom) model) KBrkQuery snap Kont.
Proof using.
intros regs pc mem rom model snap Kont Hh Hlz Hno H0 HK.
split; [exact (knode_brk_query segs regs pc mem rom model snap Kont Hh Hlz Hno H0 HK)|]. split; [|split].
- intros _. apply (kcf_not_refused (pend_at regs pc mem rom) model (getr regs 17) Hh eq_refl).
  + intros eff m' evs Hs. apply (brk_ok_iff segs _ _ model eff m' evs Hno) in Hs.
    destruct Hs as (_ & _ & _ & ->). apply brk_model_lazy. exact Hlz.
  + unfold alloc_budget_refused_b. cbv zeta. rewrite si_sysno, Hno, si_arg0, H0. reflexivity.
- apply (kcf_vml_node _ _ _ _ (node_brk segs regs pc mem rom model Hh Hlz Hno)). intros i. apply kcf_brk_nx_vml.
- cbn [cfg_ms pend_at]. discriminate.
Qed.

Lemma knode_cf_brk_grow : forall regs pc mem rom model snap (npages : Z) (Kont : Z -> config -> Prop),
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
(mgrant snap (KBrkGrow npages) -> Mmap.brk_grow_ok model (getr regs 10) (getr regs 10) = true) ->
m_vm_materialized model = [] ->
State.live_bytes (vm_maps (m_vmmaps model)) <= live_bytes snap ->
knode_cf segs (mkCfg (pend_at regs pc mem rom) model) (KBrkGrow npages) snap Kont.
Proof using.
intros regs pc mem rom model snap npages Kont b Hh Hlz Hno Hreq Hn Hb0 Hbal Hs HK0 HK1 HG Hmat Hlb.
pose proof (knode_brk_grow segs regs pc mem rom model snap npages Kont Hh Hlz Hno Hreq Hn Hb0 Hbal Hs HK0 HK1 (fun _ => HG)) as Hk0.
subst b. split; [exact Hk0|].
split; [|split].
- intros Hroom. specialize (Hroom eq_refl). cbn [req_len] in Hroom. unfold vml in Hroom. cbn [cfg_model] in Hroom.
  pose proof (kcf_backing_le_maps model Hlz Hmat) as Hbk.
  apply (kcf_not_refused (pend_at regs pc mem rom) model (getr regs 17) Hh eq_refl).
  + intros eff m' evs Hsp. apply (brk_ok_iff segs _ _ model eff m' evs Hno) in Hsp.
    destruct Hsp as (_ & _ & _ & ->). apply brk_model_lazy. exact Hlz.
  + assert (Hok : Mmap.brk_budget_ok model (getr regs 10) = true).
    { unfold Mmap.brk_budget_ok. cbv zeta. apply Z.leb_le.
      (* 08b1429: brk_grow_bytes is now
         `Z.max 0 (page_round_up_Z (bv_unsigned r) - page_round_up_Z (bv_unsigned (vm_brk h)))`
         (rocq-linux-process-semantics@75d69e00:theories/LinuxProcessSem/Sys/Mm/Mmap.v:372-374) --
         a Z subtraction of two ROUNDED values under a Z.max, where it used to subtract in
         bitvectors, so there is no `bv_unsigned (_ - _)` subterm for bv_sub_unsigned_nowrap to
         match and the step is arithmetic rather than a rewrite.
         KNOWN RED AT THE REWRITE HALF ONLY (G1SharedCore measured it single-target): the
         `rewrite` diagnosis is settled and `bv_sub_unsigned_nowrap` can never match again.
         The arithmetic below is G1SharedCore, which NO COMPILER HAS SEEN --
         their scratch root was reclaimed before they could run it -- so this tree's next
         build-cluster round is its first kernel.  lia knows nothing about page_round_up_Z; Hbal
         (bv_unsigned b mod page_size = 0) makes vm_brk's rounding exact and Hreq
         (bv_unsigned r = bv_unsigned b + PGSZ * npages) makes the request's exact, so
         brk_grow_bytes = PGSZ * npages and Hroom/Hbk close it.  Hb0 (0 < bv_unsigned b)
         feeds the lia side goals: a copy lacking it fails there, not at the arithmetic.
         The lemma is U/Reusable/YK02.v:387, `forall z, 0 <= z -> z mod page_size = 0 ->
         page_round_up_Z z = z`.  THREE OTHER DEFINITIONS SHARE THAT SPELLING in this tree --
         Reusable/YK10.v:30 states something else entirely (`page_round_up_Z z mod page_size = 0`),
         A/AFg8.v:51 is YK02's statement with the 4096 literal, and the model's
         Checks.Placement has a fourth, which is why YP0n.v:17 refuses to import it.  Inside
         THIS file the spelling resolves to YK02's: the imports above carry YK02 and YP0n and
         neither YK10 nor Placement, and YP0n uses the two-premise form at :1470, :1472, :1493,
         :1495 and :1597 and compiles in fuzz_qdisc's round.
         The working idiom to copy is YP0n.v:1469-1472. *)
      assert (Hrb : page_round_up_Z (bv_unsigned (vm_brk (m_vmmaps model)))
                    = bv_unsigned (vm_brk (m_vmmaps model)))
        by (apply page_round_up_Z_aligned; [lia | exact Hbal]).
      assert (Hru : page_round_up_Z (bv_unsigned (getr regs 10)) = bv_unsigned (getr regs 10)).
      { rewrite Hreq. apply page_round_up_Z_aligned; [unfold PGSZ in *; lia|].
        unfold PGSZ, page_size in *. rewrite Z.add_mod by lia. rewrite Hbal.
        rewrite Z.mul_comm, Z.mod_mul by lia. reflexivity. }
      unfold Mmap.brk_grow_bytes. rewrite Hrb, Hru, Hreq. unfold PGSZ in *. lia. }
    unfold alloc_budget_refused_b. cbv zeta. rewrite si_sysno, Hno, si_arg0.
    unfold Mmap.brk_budget_refused_b. rewrite Hok. rewrite !andb_false_r. reflexivity.
- apply (kcf_vml_node _ _ _ _ (node_brk segs regs pc mem rom model Hh Hlz Hno)). intros i. apply kcf_brk_nx_vml.
- cbn [cfg_ms pend_at]. discriminate.
Qed.

Lemma knode_cf_mmap_rw : forall regs pc mem rom model snap (len : Z) (Kont : Z -> config -> Prop),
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
(mgrant snap (KMmapRW len) -> vm_backing_used model + page_round len <= vm_limit (m_vmmaps model) ->
exists a, grant_ok (getr regs 10) model a (page_round len) = true) ->
m_vm_materialized model = [] ->
State.live_bytes (vm_maps (m_vmmaps model)) <= live_bytes snap ->
knode_cf segs (mkCfg (pend_at regs pc mem rom) model) (KMmapRW len) snap Kont.
Proof using.
intros regs pc mem rom model snap len Kont Hh Hlz Hno Hlen Hrange Hprot Hflags Hfd Hoff Hdecl HK0 HK1 HG Hmat Hlb.
split; [exact (knode_mmap_rw segs regs pc mem rom model snap len Kont Hh Hlz Hno Hlen Hrange Hprot Hflags Hfd Hoff Hdecl HK0 HK1 (fun _ => HG))|].
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0).
{ rewrite Hlen. intros E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E.
  change (bv_wrap 64 0) with 0 in E. rewrite bv_wrap_small in E; [lia | change (bv_modulus 64) with (2 ^ 64); lia]. }
assert (Hru : page_round_up_Z (bv_unsigned (getr regs 11)) = page_round len).
{ rewrite Hlen, Z_to_bv_unsigned, bv_wrap_small by (change (bv_modulus 64) with (2 ^ 64); lia).
  unfold page_round_up_Z, page_round, page_size, PGSZ. reflexivity. }
assert (Hargs : mmap_args_ok (pend_at regs pc mem rom)).
{ unfold mmap_args_ok. rewrite pend_gpr1, pend_gpr2, pend_gpr3, pend_gpr4, pend_gpr5. auto. }
split; [|split].
- intros Hroom. specialize (Hroom eq_refl). cbn [req_len] in Hroom. unfold vml in Hroom. cbn [cfg_model] in Hroom.
  pose proof (kcf_backing_le_maps model Hlz Hmat) as Hbk.
  apply (kcf_not_refused (pend_at regs pc mem rom) model (getr regs 17) Hh eq_refl).
  + intros eff m' evs Hsp. destruct (mmap_ok_inv segs _ _ model eff m' evs Hno Hargs Hsp) as (_ & [(e & _ & _ & ->) | (a & _ & _ & ->)]);
    [exact Hlz | rewrite mmap_model_lazy; exact Hlz].
  + assert (Hw : w_is0 (getr regs 11) = false) by (unfold w_is0; apply bv_eqb_neq; exact Hlen0).
    assert (Hnb : Mmap.mmap_noreserve_backed_ok (Z_to_bv 64 34) model (page_round len) = true).
    { unfold Mmap.mmap_noreserve_backed_ok. replace (Mmap.mmap_noreserve_b (Z_to_bv 64 34)) with false by (vm_compute; reflexivity).
      cbv beta iota. apply Z.leb_le. lia. }
    unfold alloc_budget_refused_b. cbv zeta.
    rewrite si_sysno, Hno, si_arg0, si_arg1, si_arg2, si_arg3, si_arg4, si_arg5, Hprot, Hflags, Hfd, Hoff.
    unfold Mmap.mmap_budget_refused_b. cbv zeta. rewrite Hw, Hru, Hnb. reflexivity.
- apply (kcf_vml_node _ _ _ _ (node_mmap_rw segs regs pc mem rom model Hh Hlz Hno Hlen0 Hprot Hflags Hfd Hoff Hdecl)).
  intros [|]; reflexivity.
- cbn [cfg_ms pend_at]. discriminate.
Qed.

Lemma knode_cf_munmap : forall regs pc mem rom model snap (r : nat) (len : Z) (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 215 ->
bv_unsigned (getr regs 10) mod page_size = 0 -> getr regs 11 <> Z_to_bv 64 0 ->
bv_unsigned (getr regs 10) + page_round_up_Z (bv_unsigned (getr regs 11)) <= TASK_SIZE ->
map_has (vm_maps (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true ->
Kont 1 (munmap_nx regs pc mem rom model tt) ->
knode_cf segs (mkCfg (pend_at regs pc mem rom) model) (KMunmap r len) snap Kont.
Proof using.
intros regs pc mem rom model snap r len Kont Hh Hlz Hno Hal Hlen Hnw Hhas HK.
(* 08b1429: at ACFG (this Section binds no allocation mode) munmap's refused answer is a filtered spurious
   refusal, so [knode_munmap]'s walk of the refused child is vacuous ([amf = true] is [false = true]); AM is
   named on the nested node_munmap below because it elaborates before kcf_vml_node fixes the mode. *)
split; [exact (knode_munmap (AM := Cfg.AcfgMode) segs regs pc mem rom model snap r len Kont Hh Hlz Hno Hal Hlen Hnw Hhas
  (fun Ea => False_ind _ (diff_false_true Ea)) HK)|].
assert (Hargs : munmap_args_ok (pend_at regs pc mem rom) model).
{ unfold munmap_args_ok. rewrite pend_gpr0, pend_gpr1. auto. }
split; [|split].
- intros _. apply (kcf_not_refused (pend_at regs pc mem rom) model (getr regs 17) Hh eq_refl).
  + intros eff m' evs Hsp. destruct (munmap_ok_inv segs _ _ model eff m' evs Hno Hargs Hsp) as (_ & Hcase).
    destruct Hcase as [(e & He & _ & ->) | (_ & ->)]; [exact Hlz|].
    apply munmap_model_no_lazy. exact Hlz.
  + unfold alloc_budget_refused_b. cbv zeta. rewrite si_sysno, Hno. reflexivity.
- apply (kcf_vml_node _ _ _ _ (node_munmap (AM := Cfg.AcfgMode) segs regs pc mem rom model Hh Hlz Hno Hal Hlen Hnw Hhas eq_refl)).
  intros []. reflexivity.
- cbn [cfg_ms pend_at]. discriminate.
Qed.

Lemma knode_cf_mmap_none : forall regs pc mem rom model snap (len : Z) (Kont : Z -> config -> Prop),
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
(mgrant snap (KMmapNone len) -> exists a, place_ok (getr regs 10) model a (page_round len) = true) ->
knode_cf segs (mkCfg (pend_at regs pc mem rom) model) (KMmapNone len) snap Kont.
Proof using.
intros regs pc mem rom model snap len Kont Hh Hlz Hno Hlen Hrange H2 H3 H4 H5 Hdecl HK0 HK1 HG.
split; [exact (knode_mmap_none segs regs pc mem rom model snap len Kont Hh Hlz Hno Hlen Hrange H2 H3 H4 H5 Hdecl HK0 HK1 (fun _ => HG))|].
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0).
{ rewrite Hlen. intros E. apply (f_equal bv_unsigned) in E. rewrite !Z_to_bv_unsigned in E.
  change (bv_wrap 64 0) with 0 in E. rewrite bv_wrap_small in E; [lia | change (bv_modulus 64) with (2 ^ 64); lia]. }
split; [|split].
- intros _. apply (kcf_not_refused (pend_at regs pc mem rom) model (getr regs 17) Hh eq_refl).
  + intros eff m' evs Hsp. apply check_syscall_ok_iff in Hsp.
    rewrite (chk_mmap_none04 segs regs pc mem rom model Hno Hlen0 H2 H3 H4 H5 Hdecl) in Hsp.
    destruct eff as [rv ws zs us cs ci]. destruct ws; [|discriminate]. destruct zs; [|discriminate].
    destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_ret_in mmap_errnos rv).
    * destruct us; [|discriminate]. injection Hsp as <- _. exact Hlz.
    * destruct (_ && _); [|discriminate]. injection Hsp as <- _. rewrite mmap_none_model_lazy. exact Hlz.
  + assert (Hw : w_is0 (getr regs 11) = false) by (unfold w_is0; apply bv_eqb_neq; exact Hlen0).
    unfold alloc_budget_refused_b. cbv zeta.
    rewrite si_sysno, Hno, si_arg0, si_arg1, si_arg2, si_arg3, si_arg4, si_arg5, H2, H3, H4, H5.
    unfold Mmap.mmap_budget_refused_b. cbv zeta. rewrite Hw. reflexivity.
- apply (kcf_vml_node _ _ _ _ (node_mmap_none segs regs pc mem rom model Hh Hlz Hno Hlen0 H2 H3 H4 H5 Hdecl)).
  intros [|]; reflexivity.
- cbn [cfg_ms pend_at]. discriminate.
Qed.

Lemma knode_cf_mprotect : forall regs pc mem rom model snap (p : sptr) (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 226 ->
bv_unsigned (getr regs 10) mod page_size = 0 ->
getr regs 11 = Z_to_bv 64 4096 ->
bv_unsigned (getr regs 10) + 4096 < two_pow_64 ->
getr regs 12 = Z_to_bv 64 3 ->
map_contains (vm_noaccess (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
(* 08b1429: check_mprotect's vDSO gate, passed to [YN02.knode_mprotect]. *)
region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model)))
  (getr regs 10) (Z_to_bv 64 4096) = true ->
(forall e, In e mprotect_errnos ->
Kont 0 (mkCfg (mkst (regupd regs 10 (errno_ret e)) (v_addi pc 4) mem rom) model)) ->
(mprotect_budget_ok model (getr regs 10) (Z_to_bv 64 4096) = true ->
Kont 1 (mkCfg (mkst (regupd regs 10 (Z_to_bv 64 0)) (v_addi pc 4) (apply_zeros mem [(getr regs 10, Z_to_bv 64 4096)]) rom)
(mprotect_model (getr regs 10) (Z_to_bv 64 4096) model))) ->
m_vm_materialized model = [] ->
State.live_bytes (vm_maps (m_vmmaps model)) <= live_bytes snap ->
knode_cf segs (mkCfg (pend_at regs pc mem rom) model) (KMprotect p) snap Kont.
Proof using.
intros regs pc mem rom model snap p Kont Hh Hlz Hno Hal Hlen Hnw Hprot Hna Hma Hvd HK0 HK1 Hmat Hlb.
split; [exact (knode_mprotect segs regs pc mem rom model snap p Kont Hh Hlz Hno Hal Hlen Hnw Hprot Hna Hma Hvd HK0 HK1)|].
assert (Hpr : page_round_up (getr regs 11) = Z_to_bv 64 4096) by (rewrite Hlen; reflexivity).
assert (HprZ : page_round_up_Z (bv_unsigned (getr regs 11)) = 4096) by (rewrite Hlen; reflexivity).
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0) by (rewrite Hlen; discriminate).
assert (Hnw' : bv_unsigned (getr regs 10) + page_round_up_Z (bv_unsigned (getr regs 11)) < two_pow_64) by (rewrite HprZ; exact Hnw).
assert (Hna' : map_contains (vm_noaccess (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true) by (rewrite Hpr; exact Hna).
assert (Hma' : map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true) by (rewrite Hpr; exact Hma).
assert (Hvd' : region_free (vdso_reserved (m_kernel model) (vdso_top (m_vmmaps model))) (getr regs 10) (page_round_up (getr regs 11)) = true)
  by (rewrite Hpr; exact Hvd).
split; [|split].
- intros Hroom. specialize (Hroom eq_refl). cbn [req_len] in Hroom. unfold vml in Hroom. cbn [cfg_model] in Hroom.
  apply (kcf_not_refused (pend_at regs pc mem rom) model (getr regs 17) Hh eq_refl).
  + intros eff m' evs Hsp. apply check_syscall_ok_iff in Hsp.
    rewrite (chk_mprotect_rw04 segs regs pc mem rom model Hno Hal Hlen0 Hnw' Hprot Hna' Hma' Hvd') in Hsp.
    destruct eff as [rv ws zs us cs ci]. destruct ws; [|discriminate]. destruct us; [|destruct zs; discriminate].
    destruct cs; [|destruct zs; discriminate]. destruct ci; [|destruct zs; discriminate].
    destruct (errno_ret_in mprotect_errnos rv).
    * destruct zs; [|discriminate]. injection Hsp as <- _. exact Hlz.
    * destruct (_ && _ && _); [|discriminate]. injection Hsp as <- _. rewrite mprotect_model_lazy. exact Hlz.
  + assert (Hb : mprotect_budget_ok model (getr regs 10) (Z_to_bv 64 4096) = true).
    { unfold mprotect_budget_ok, vm_backing_within_limit. apply Z.leb_le.
      pose proof (kcf_backing_le_maps (mprotect_model_next model (getr regs 10) (Z_to_bv 64 4096)) Hlz Hmat) as Hbk.
      change (vm_maps (m_vmmaps (mprotect_model_next model (getr regs 10) (Z_to_bv 64 4096)))) with (vm_maps (m_vmmaps model)) in Hbk.
      change (vm_limit (m_vmmaps (mprotect_model_next model (getr regs 10) (Z_to_bv 64 4096)))) with (vm_limit (m_vmmaps model)).
      unfold PGSZ in Hroom. lia. }
    unfold alloc_budget_refused_b. cbv zeta.
    rewrite si_sysno, Hno, si_arg0, si_arg1, si_arg2, Hlen, Hprot.
    unfold Mprotect.mprotect_budget_refused_b. cbv zeta.
    change (page_round_up_Z (bv_unsigned (Z_to_bv 64 4096))) with 4096.
    rewrite (proj2 (Z.eqb_eq _ _) Hal), (proj2 (Z.leb_gt _ _) Hnw), Hna, Hma, ?Hvd, Hb. reflexivity.
- apply (kcf_vml_node _ _ _ _ (node_mprotect_rw segs regs pc mem rom model Hh Hlz Hno Hal Hlen0 Hnw' Hprot Hna' Hma' Hvd')).
  intros [|]; reflexivity.
- cbn [cfg_ms pend_at]. discriminate.
Qed.

Lemma knode_cf_guard : forall regs pc mem rom model snap (Kont : Z -> config -> Prop),
m_halted model = None -> m_vm_lazy model = [] ->
bv_unsigned (getr regs 17) = 222 ->
getr regs 11 = Z_to_bv 64 4096 -> getr regs 12 = Z_to_bv 64 0 -> getr regs 13 = Z_to_bv 64 50 ->
getr regs 14 = Z_to_bv 64 (-1) -> getr regs 15 = Z_to_bv 64 0 ->
bv_unsigned (getr regs 10) mod page_size = 0 -> 0 < bv_unsigned (getr regs 10) ->
bv_unsigned (getr regs 10) + 4096 <= alloc_top (m_vmmaps model) ->
region_free (vm_reserved (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (Z_to_bv 64 4096) = true ->
(forall i : fixed_J, Kont 1 (fixed_nx regs pc mem rom model i)) ->
knode_cf segs (mkCfg (pend_at regs pc mem rom) model) KGuard snap Kont.
Proof using.
intros regs pc mem rom model snap Kont Hh Hlz Hno Hlen H2 H3 H4 H5 Hal Hpos Hceil Hfree Hcont HK.
split; [exact (knode_guard segs regs pc mem rom model snap Kont Hh Hlz Hno Hlen H2 H3 H4 H5 Hal Hpos Hceil Hfree Hcont HK)|].
assert (Hpr : page_round_up (getr regs 11) = Z_to_bv 64 4096) by (rewrite Hlen; reflexivity).
assert (HprZ : page_round_up_Z (bv_unsigned (getr regs 11)) = 4096) by (rewrite Hlen; reflexivity).
assert (Hlen0 : getr regs 11 <> Z_to_bv 64 0) by (rewrite Hlen; discriminate).
assert (Hceil' : bv_unsigned (getr regs 10) + page_round_up_Z (bv_unsigned (getr regs 11)) <= alloc_top (m_vmmaps model)) by (rewrite HprZ; exact Hceil).
assert (Hfree' : region_free (vm_reserved (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true) by (rewrite Hpr; exact Hfree).
assert (Hcont' : map_contains (vm_maps (m_vmmaps model)) (getr regs 10) (page_round_up (getr regs 11)) = true) by (rewrite Hpr; exact Hcont).
split; [|split].
- intros _. apply (kcf_not_refused (pend_at regs pc mem rom) model (getr regs 17) Hh eq_refl).
  + intros eff m' evs Hsp. apply check_syscall_ok_iff in Hsp.
    rewrite (chk_mmap_fixed_none04 segs regs pc mem rom model Hno Hlen0 H2 H3 H4 H5 Hal Hpos Hceil' Hfree' Hcont') in Hsp.
    destruct eff as [rv ws zs us cs ci]. destruct ws; [|discriminate]. destruct zs; [|discriminate].
    destruct cs; [|discriminate]. destruct ci; [|discriminate].
    destruct (errno_ret_in mmap_errnos rv).
    * destruct us; [injection Hsp as <- _; exact Hlz|].
      destruct (listNN_eqb _ _); [|discriminate]. injection Hsp as <- _. apply mmap_fixed_destroyed_model_lazy. exact Hlz.
    * destruct (_ && _); [|discriminate]. injection Hsp as <- _. apply mmap_fixed_model_lazy. exact Hlz.
  + assert (Hw : w_is0 (getr regs 11) = false) by (unfold w_is0; apply bv_eqb_neq; exact Hlen0).
    unfold alloc_budget_refused_b. cbv zeta.
    rewrite si_sysno, Hno, si_arg0, si_arg1, si_arg2, si_arg3, si_arg4, si_arg5, H2, H3, H4, H5.
    unfold Mmap.mmap_budget_refused_b. cbv zeta. rewrite Hw. reflexivity.
- apply (kcf_vml_node _ _ _ _ (node_mmap_fixed_none segs regs pc mem rom model Hh Hlz Hno Hlen0 H2 H3 H4 H5 Hal Hpos Hceil' Hfree' Hcont')).
  intros i. reflexivity.
- cbn [cfg_ms pend_at]. discriminate.
Qed.
End f.
End d.
