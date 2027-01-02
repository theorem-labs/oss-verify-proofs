(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslLemmas.
Import -(notations) DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr InitMem SysStep RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import PSpPres P_zmisc P_seru32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ser_rawz_raw_S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import P_serkKT.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt TrampSysStmtS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require U2Kit.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Local Lemma fnv_step_rangeF : forall h b, 0 <= fnv_step h b < 2^64.
Proof. intros h b. rewrite fnv_step_spec. unfold two64. apply Z.mod_pos_bound. lia. Qed.
Local Lemma fnv_fold_rangeF : forall l h, 0 <= h < 2^64 -> 0 <= fnv_fold h l < 2^64.
Proof. induction l as [|b l IH]; intros h Hh; [exact Hh|]. cbn [fnv_fold fold_left]. apply IH. apply fnv_step_rangeF. Qed.
Local Lemma fnv64_rangeF : forall l, 0 <= fnv64 l < 2^64.
Proof. intros l. unfold fnv64. apply fnv_fold_rangeF. unfold fnv_basis. lia. Qed.



Lemma pfd_tagF : forall (Q : machine_state -> Prop) (A : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> mem_inv psegsS m -> pscellsS m A s ->
  (forall (m' : mem) (y10 y11 y12 : word), munch [(A, A + 20)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     pscellsS m' A (s ++ [70]) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x10 y10 y11 y12 x13 x14 x15 x16 x17 x18
                          (Z_to_bv 64 1099511628211) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x4d0))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
                       (Z_to_bv 64 1099511628211) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x134))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros A8 A0 AB MI SC K. pose proof SC as SC0. unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  pose proof (fnv64_rangeF (firstn (Z.to_nat 4194304) s)) as RH.
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL, RH.
  pose proof (munch_refl [(A, A + 20)] m) as MU0. pose proof (wmono_refl psegsS m) as WM0.
  clear SC0.
  zstep. zstep. zstep. zstep.
  destruct (Z.eq_dec (zlength acc) 4194304) as [CEQ|CL].
  - br_f_by B1 sh22. try clear B1.
    zstep. zstep.
    eapply K; [exact MU0| exact WM0| exact MI| pbyte_cap s acc 70 EACC].
  - br_t_by B1 sh22. try clear B1.
    zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU0| exact WM0| exact MI| pbyte_fold s acc 70 EACC ltac:(reflexivity)].
Qed.



Lemma pfd_open : forall (Q : machine_state -> Prop) (A rc : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  rc = 0 \/ rc = -1 ->
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> mem_inv psegsS m -> pscellsS m A s ->
  (rc = 0 -> forall (m' : mem) (y10 y11 y12 : word), munch [(A, A + 20)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     pscellsS m' A (s ++ [1]) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 rc) y10 y11 y12 x13 x14 x15 x16 x17 x18
                          (Z_to_bv 64 1099511628211) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x518))) fc None m' (seg_rom psegsS))) ->
  (rc = -1 -> forall (m' : mem) (y10 y11 y12 : word), munch [(A, A + 20)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     pscellsS m' A (s ++ [0]) ->
     evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 rc) y10 y11 y12 x13 x14 x15 x16 x17 x18
                          (Z_to_bv 64 1099511628211) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x608))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (Z_to_bv 64 A) (Z_to_bv 64 rc) x10 x11 x12 x13 x14 x15 x16 x17 x18
                       (Z_to_bv 64 1099511628211) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x4dc))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros RC A8 A0 AB MI SC K0 K1. unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  pose proof (fnv64_rangeF (firstn (Z.to_nat 4194304) s)) as RH.
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL, RH.
  pose proof (munch_refl [(A, A + 20)] m) as MU0. pose proof (wmono_refl psegsS m) as WM0.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (zlength acc) 4194304) as [CEQ|CL].
  - br_f_by B1 sh22. try clear B1.
    zstep. zstep. zstep.
    destruct RC as [-> | ->].
    + br_t B2. try clear B2.
      eapply K0; [reflexivity| exact MU0| exact WM0| exact MI| pbyte_cap s acc 1 EACC].
    + br_f B2. try clear B2. zstep.
      eapply K1; [reflexivity| exact MU0| exact WM0| exact MI| pbyte_cap s acc 0 EACC].
  - br_t_by B1 sh22. try clear B1.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    destruct RC as [-> | ->].
    + br_f B2. try clear B2.
      eapply K0; [reflexivity| exact MU0| exact WM0| exact MI| pbyte_fold s acc 1 EACC ltac:(reflexivity)].
    + br_t B2. try clear B2.
      eapply K1; [reflexivity| exact MU0| exact WM0| exact MI| pbyte_fold s acc 0 EACC ltac:(reflexivity)].
Qed.

 
Local Lemma zx8_valF : forall cx, bv_unsigned (zx8 (Z_to_bv 64 cx)) = cx mod 256.
Proof.
  intros cx. unfold zx8. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 8) with 256. change (bv_modulus 64) with 18446744073709551616. change (2 ^ 8) with 256.
  Z.div_mod_to_equations; lia.
Qed.



Lemma pfd_cx : forall (Q : machine_state -> Prop) (A SP cx : Z) (s : list Z) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> mem_inv psegsS m -> pscellsS m A s ->
  0 <= SP -> SP + 12 <= 2^64 -> rw_cells psegsS m (SP + 8) [C4 (Z_to_bv 64 cx)] -> (SP + 12 <= A \/ A + 20 <= SP + 8) ->
  (forall (m' : mem) (y10 y11 y12 : word), munch [(A, A + 20)] m m' -> wmono psegsS m m' -> mem_inv psegsS m' ->
     pscellsS m' A (s ++ [cx mod 256]) ->
     evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 y10 y11 y12 x13 x14 x15 x16 x17 x18
                          (Z_to_bv 64 1099511628211) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x608))) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR x1 (Z_to_bv 64 SP) x3 x4 x5 x6 x7 (Z_to_bv 64 A) x9 x10 x11 x12 x13 x14 x15 x16 x17 x18
                       (Z_to_bv 64 1099511628211) (Z_to_bv 64 1) x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                   F (Z_to_bv 64 (addr! (AddrPS.f_dsl_serialize + 0x540))) fc None m (seg_rom psegsS)).
Proof.
  intros until x31. intros A8 A0 AB MI SC SP0 SPB CX CXA K. unfold pscellsS in SC.
  assert (ACL : 0 <= zlength (firstn (Z.to_nat 4194304) s) <= 4194304) by (unfold zlength; rewrite length_firstn; lia).
  pose proof (fnv64_rangeF (firstn (Z.to_nat 4194304) s)) as RH.
  destruct (exist (fun a => a = firstn (Z.to_nat 4194304) s) _ eq_refl) as [acc EACC]. rewrite <- EACC in SC, ACL, RH.
  pose proof (munch_refl [(A, A + 20)] m) as MU0. pose proof (wmono_refl psegsS m) as WM0.
  assert (CXr : rw_cells psegsS m (SP + 8)
                  [C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 cx))); CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned (Z_to_bv 64 cx)) 8))]).
  { eapply InitMem.rw_cells_recast; [exact CX| | reflexivity| reflexivity]. cbn [cells_wf cell_wf].
    split; [exact I| split; [apply length_Z_to_le_bytes| exact I]]. }
  clear CX.
  zstep. zstep. zstep.
  destruct (Z.eq_dec (zlength acc) 4194304) as [CEQ|CL].
  - br_f_by B1 sh22. try clear B1.
    zstep. zstep. zstep.
    eapply K; [exact MU0| exact WM0| exact MI| pbyte_cap s acc (cx mod 256) EACC].
  - br_t_by B1 sh22. try clear B1.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    eapply K; [exact MU0| exact WM0| exact MI|
               pbyte_fold s acc (cx mod 256) EACC ltac:(rewrite zx8_valF; reflexivity)].
Qed.

 
Lemma swrap32_i32 : forall n, bv_swrap 32 (Z.land n 18446744073709551615 + 0) = ZSerS.zsers_i32 n.
Proof.
  intros n. rewrite Z.add_0_r. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus, ZSerS.zsers_i32, SysState.m32.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  change (2 ^ 31) with 2147483648. change (2 ^ 32) with 4294967296. change (Z.of_N 64) with 64.
  destruct (Z.ltb_spec (n mod 4294967296) 2147483648); Z.div_mod_to_equations; lia.
Qed.

Lemma zsers_i32_range : forall n, - 2 ^ 31 <= ZSerS.zsers_i32 n < 2 ^ 31.
Proof.
  intros n. unfold ZSerS.zsers_i32, SysState.m32. pose proof (Z.mod_pos_bound n (2 ^ 32) ltac:(lia)).
  destruct (Z.ltb_spec (n mod 2 ^ 32) (2 ^ 31)); lia.
Qed.

 
Lemma fd_info_cases : forall s fd,
  SysState.sysm_fd_info s fd = (-1, None) \/ exists off fl cx, SysState.sysm_fd_info s fd = (0, Some (off, fl, cx)).
Proof. intros s fd. unfold SysState.sysm_fd_info. destruct (SysState.desc_of s fd); [right; do 3 eexists; reflexivity| left; reflexivity]. Qed.

Local Lemma disjoint_from_subFD : forall W a n a' n', disjoint_from W a n -> a <= a' -> a' + n' <= a + n -> disjoint_from W a' n'.
Proof. induction W as [|[l h] W IH]; cbn; intros a n a' n' D H1 H2; [exact I|]. destruct D as [D1 D2]. split; [lia| eapply IH; eauto]. Qed.

 
Lemma sys_cells_munchFD : forall W (m m' : mem) s,
  TrampSysStmtS.sys_cells m s -> munch W m m' -> wmono psegsS m m' ->
  disjoint_from W (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) (TrampSysStmt.SYS_END AddrPS.d_fabsent - TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) ->
  TrampSysStmtS.sys_cells m' s.
Proof.
  intros W m m' s SC MU WM D. unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (C1 & C2 & C3 & C4' & (j & C5) & WF).
  pose proof WF as (L0 & _ & L2 & L3 & _ & L4 & L5 & L6 & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact C1 | exact MU | exact WM |]. eapply disjoint_from_subFD; [exact D | |]; cbn; lia.
  - eapply rw_cells_transport; [exact C2 | exact MU | exact WM |]. eapply disjoint_from_subFD; [exact D | |];
      rewrite ?cells_size_app; cbn [cells_size csize]; rewrite ?cells_size_app, ?C4L, ?CDL;
      rewrite ?L4, ?L5, ?L6, ?L2; unfold SysState.NFD; cbn; lia.
  - eapply rw_cells_transport; [exact C3 | exact MU | exact WM |]. eapply disjoint_from_subFD; [exact D | lia |].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab s)))])) with 1536 by reflexivity. lia.
  - eapply rw_cells_transport; [exact C4' | exact MU | exact WM |]. eapply disjoint_from_subFD; [exact D | lia |].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes s))])) with 1048576 by (vm_compute; reflexivity). lia.
  - exists j. eapply rw_cells_transport; [exact C5 | exact MU | exact WM |]. eapply disjoint_from_subFD; [exact D | lia |].
    replace (Z.of_nat (cells_size [CB 4096 j])) with 4096 by reflexivity. lia.
  - exact WF.
Qed.

 
Lemma fd_byte_mod32 : forall v k, 0 <= k -> k + 8 <= 32 -> (v / 2 ^ k) mod 2 ^ 8 = ((v mod 2 ^ 32) / 2 ^ k) mod 2 ^ 8.
Proof.
  intros v k Hk Hk8. apply Z.bits_inj'. intros i Hi. destruct (Z_lt_dec i 8) as [L|G].
  - rewrite !Z.mod_pow2_bits_low by lia. rewrite !Z.div_pow2_bits by lia. rewrite Z.mod_pow2_bits_low by lia. reflexivity.
  - rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
Qed.

Lemma le4_mod32 : forall v w, v mod 2 ^ 32 = w mod 2 ^ 32 -> le_bytes 4 v = le_bytes 4 w.
Proof.
  intros v w E. cbn [le_bytes]. rewrite !Z.div_div by lia.
  assert (K : forall k, 0 <= k -> k + 8 <= 32 -> (v / 2 ^ k) mod 2 ^ 8 = (w / 2 ^ k) mod 2 ^ 8)
    by (intros k H1 H2; rewrite (fd_byte_mod32 v k), (fd_byte_mod32 w k) by lia; rewrite E; reflexivity).
  pose proof (K 0 ltac:(lia) ltac:(lia)) as K0. pose proof (K 8 ltac:(lia) ltac:(lia)) as K8.
  pose proof (K 16 ltac:(lia) ltac:(lia)) as K16. pose proof (K 24 ltac:(lia) ltac:(lia)) as K24. clear K.
  change (2 ^ 0) with 1 in K0. rewrite !Z.div_1_r in K0.
  change (2 ^ 16) with (256 * 256) in K16. change (2 ^ 24) with (256 * 256 * 256) in K24. change (2 ^ 8) with 256 in K0, K8, K16, K24.
  rewrite K0, K8, K16, K24. reflexivity.
Qed.

Lemma ser_u32_i32 : forall n, ser_u32 (ZSerS.zsers_i32 n) = ser_u32 n.
Proof.
  intros n. unfold ser_u32. apply le4_mod32. unfold ZSerS.zsers_i32, SysState.m32.
  destruct (Z.ltb_spec (n mod 2 ^ 32) (2 ^ 31)); Z.div_mod_to_equations; lia.
Qed.

Lemma fd_m64_mod : forall x, m64 x = x mod 2 ^ 64.
Proof. intros x. unfold m64. replace ones64 with (Z.ones 64) by reflexivity. apply Z.land_ones. lia. Qed.

Lemma fd_le_bytes_app : forall a b u, le_bytes (a + b) u = le_bytes a u ++ le_bytes b (u / 256 ^ Z.of_nat a).
Proof.
  induction a as [|a IH]; intros b u.
  - cbn [Nat.add le_bytes app]. change (256 ^ Z.of_nat 0) with 1. rewrite Z.div_1_r. reflexivity.
  - cbn [Nat.add le_bytes app]. rewrite IH. f_equal. f_equal. f_equal.
    rewrite Z.div_div; [| lia| apply Z.pow_pos_nonneg; lia]. f_equal.
    rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. reflexivity.
Qed.

Lemma fd_le8_split : forall u, le_bytes 8 u = le_bytes 4 u ++ le_bytes 4 (u / 2 ^ 32).
Proof. intros u. change 8%nat with (4 + 4)%nat. rewrite fd_le_bytes_app. change (256 ^ Z.of_nat 4) with (2 ^ 32). reflexivity. Qed.

 
Lemma ser_u32_lo : forall off, ser_u32 (bv_swrap 32 (Z.land off 18446744073709551615 + 0)) = le_bytes 4 (m64 off).
Proof.
  intros off. unfold ser_u32. apply le4_mod32. rewrite fd_m64_mod, Z.add_0_r. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648. change (2 ^ 32) with 4294967296.
  change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations; lia.
Qed.

Lemma ser_u32_hi : forall off, ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 off)) 32) = le_bytes 4 (m64 off / 2 ^ 32).
Proof.
  intros off. unfold ser_u32. apply le4_mod32. rewrite fd_m64_mod. rewrite Z.shiftr_div_pow2 by lia.
  unfold bv_signed. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (18446744073709551616 / 2) with 9223372036854775808.
  change (2 ^ 32) with 4294967296. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations; lia.
Qed.

Lemma ser_u32_fl : forall fl, ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 fl))) = ser_u32 fl.
Proof.
  intros fl. unfold ser_u32. apply le4_mod32. rewrite Z_to_bv_unsigned. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (2 ^ Z.of_N 64) with 18446744073709551616. change (4294967296 / 2) with 2147483648.
  change (2 ^ 32) with 4294967296. Z.div_mod_to_equations; lia.
Qed.

 
Lemma fd_stream_noneS : forall s t n, SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n) = (-1, None) ->
  ((s ++ [70]) ++ ser_u32 (bv_swrap 32 (Z.land n 18446744073709551615 + 0))) ++ [0] = s ++ ZSerS.ser_fdS t n.
Proof.
  intros s t n E. unfold ZSerS.ser_fdS. rewrite E. cbv beta iota zeta. rewrite swrap32_i32, ser_u32_i32.
  change (-1 =? 0) with false. cbv beta iota. unfold ser_tag, ser_u8. change (70 mod 256) with 70. change (0 mod 256) with 0.
  rewrite app_nil_r, <- !app_assoc. reflexivity.
Qed.

 
Lemma fd_stream_openS : forall s t n off fl cx, SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n) = (0, Some (off, fl, cx)) ->
  ((((((s ++ [70]) ++ ser_u32 (bv_swrap 32 (Z.land n 18446744073709551615 + 0))) ++ [1])
      ++ ser_u32 (bv_swrap 32 (Z.land off 18446744073709551615 + 0)))
     ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 off)) 32))
    ++ ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 fl))))
   ++ [cx mod 256]
  = s ++ ZSerS.ser_fdS t n.
Proof.
  intros s t n off fl cx E. unfold ZSerS.ser_fdS. rewrite E. cbv beta iota zeta.
  rewrite swrap32_i32, ser_u32_i32, ser_u32_lo, ser_u32_hi, ser_u32_fl.
  change (0 =? 0) with true. cbv beta iota. unfold ser_tag, ser_u8, ser_i64. change (70 mod 256) with 70. change (1 mod 256) with 1.
  rewrite fd_le8_split. rewrite <- !app_assoc. reflexivity.
Qed.

Definition dsl_ser_fd_postS (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (t : DslZlibS.zt) (n : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsS)
    /\ munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m'
    /\ wmono psegsS m m' /\ mem_inv psegsS m' /\ stk psegsS m' lo sp
    /\ TrampSysStmtS.sys_cells m' (DslZlibS.zt_sys t)
    /\ pscellsS m' A (s ++ ZSerS.ser_fdS t n).

 
Local Lemma unsigned_litF : forall z, 0 <= z < 2^64 -> bv_unsigned (Z_to_bv 64 z) = z.
Proof. intros z H. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. exact H. Qed.

 
Local Ltac dj :=
  lazymatch goal with |- disjoint_from _ _ (Z.of_nat ?k) => let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v | _ => idtac end;
  cbn [disjoint_from app]; repeat rewrite unsigned_litF by lia; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.

 
Local Ltac mtr MUa MUb :=
  eapply munch_trans; [exact MUa| eapply munch_weaken; [| exact MUb]]; unfold sub_fp; cbn [outside app];
  let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat split; try exact I; lia.

Section KF.
  Hypothesis FD : TrampSysStmtS.tramp_sysm_fd_info_stmtS.

  Lemma dsl_ser_fd_specS : forall (sp lo A n : Z) (s : list Z) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsS m -> stk psegsS m lo sp -> lo + 80 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
    AddrPS.img_hi <= lo -> 164 <= bv_unsigned x4 -> bv_unsigned x4 - 164 + 4 <= lo ->
    A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
    pscellsS m A s -> TrampSysStmtS.sys_cells m (DslZlibS.zt_sys t) ->
    evt psegsS (dsl_ser_fd_postS x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp lo A s t n m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 6) x11 (Z_to_bv 64 n) (Z_to_bv 64 A)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 S_DSL_SERIALIZE) fc None m (seg_rom psegsS)).
  Proof.
    intros until x31. intros MI ST LO AL RA IH TP ER A8 A0 AB ASP SC SYS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    unfold pscellsS in SC.
    pose proof (munch_refl [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m) as MU.
    pose proof (munch_refl [(sp - 64, sp)] m) as MUF.
    pose proof (wmono_refl psegsS m) as WM.
    unfold S_DSL_SERIALIZE.
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep.
    br_f Br. try clear Br.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep.
     
    lazymatch goal with FR : rw_cells psegsS ?m1 (sp + -64) _ |- _ =>
      destruct (proj1 (Startup_kit.rw_cells_app psegsS m1 (sp + -64) [C8 z64; C4 z64; C4 z64] _) FR) as [FRL FRr];
      pose proof (stk_of_rw_cells psegsS m1 _ _ FRL) as STO1;
      destruct (proj1 (Startup_kit.rw_cells_app psegsS m1 (sp + -64) [C8 z64] _) FRL) as [O1 FRL2];
      destruct (proj1 (Startup_kit.rw_cells_app psegsS m1 _ [C4 z64] _) FRL2) as [O3 O2];
      clear FR FRL FRL2 end.
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRr, STO1, O3, O2.
    replace (sp + -64 + 16) with (sp + -48) in FRr, STO1 by lia.
    replace (sp + -64 + 8) with (sp + -56) in O3, O2 by lia.
    replace (sp + -56 + 4) with (sp + -52) in O2 by lia.
     
    lazymatch type of MUF with munch _ _ ?m1 =>
      assert (SYS1 : TrampSysStmtS.sys_cells m1 (DslZlibS.zt_sys t))
        by (eapply sys_cells_munchFD; [exact SYS| exact MUF| exact WM|]; cbn [disjoint_from]; split; [| exact I];
            unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia) end.
     
    unfold TrampSysStmtS.tramp_sysm_fd_info_stmtS, TrampSysStmt.tramp_sysm_fd_info_stmt in FD.
    lazymatch type of MUF with munch _ _ ?m1 =>
      epose proof (FD _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _ _ _ _ _ _ _ _ _ _  _
                      F fc m1 (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n) lo z64 z64 z64) as L1 end.
    revert L1. destruct (SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)) as [r info] eqn:FI. intros L1.
    eapply evt_cut.
    { eapply L1.
      - unfold TrampSysStmt.sys_pre. rewrite unsigned_litF by lia.
        split; [exact SYS1|]. split; [exact ST|]. split; [lia|]. split; [exact MI|].
        split; [unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia| exact TP].
      - f_equal. apply swrap32_i32.
      - apply zsers_i32_range.
      - rewrite unsigned_litF by lia. intros _. split; [exact O1|]. unfold TrampSysStmt.buf_apart. right.
        rewrite unsigned_litF by lia. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - rewrite unsigned_litF by lia. intros _. split; [exact O2|]. unfold TrampSysStmt.buf_apart. right.
        rewrite unsigned_litF by lia. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - rewrite unsigned_litF by lia. intros _. split; [exact O3|]. unfold TrampSysStmt.buf_apart. right.
        rewrite unsigned_litF by lia. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - rewrite !unsigned_litF by lia. lia.
      - rewrite !unsigned_litF by lia. lia.
      - rewrite !unsigned_litF by lia. lia. }
    intros ms2 PO2. unfold TrampSysStmt.sys_post in PO2.
    destruct PO2 as (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SC2 & OUT).
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x134))) by (cbn; lia).
    rewrite !unsigned_litF in MU2, ST2, OUT by lia.
     
    assert (FRr2 : rw_cells psegsS m2 (sp + -48) _) by (eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2| dj]).
    assert (SCa : rw_cells psegsS m2 A _) by (eapply rw_cells_transport; [exact SC| exact MU2| exact WM2| dj]).
    assert (STO2 : stk psegsS m2 (sp + -64) (sp + -48)) by (eapply U2Kit.stk_wmono; [exact STO1| lia| exact WM2]).
    assert (MU12 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m2).
    { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]. unfold sub_fp. cbn [outside app].
      intros x (H1 & H2 & H3 & _). repeat rewrite unsigned_litF by lia. repeat split; try exact I; try exact H2; lia. }
    assert (WM12 : wmono psegsS m m2) by (eapply wmono_trans; [exact WM| exact WM2]).
    clear MU MU2 WM WM2 MUF FRr SC STO1 O1 O2 O3 SYS SYS1 ST MI.
    pose proof (munch_refl [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2) as MUC2.
    pose proof (wmono_refl psegsS m2) as WMC2.
     
    eapply (pfd_tagF _ A s); [exact A8| exact A0| exact AB| exact MI2| exact SCa|].
    intros m3 y10 y11 y12 MU3 WM3 MI3 SC3.
    assert (FR3 : rw_cells psegsS m3 (sp + -48) _) by (eapply rw_cells_transport; [exact FRr2| exact MU3| exact WM3| dj]).
    assert (ST3 : stk psegsS m3 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST2| exact MU3| exact WM3| dj]).
    assert (STO3 : stk psegsS m3 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO2| exact MU3| exact WM3| dj]).
    assert (MUC3 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m3) by mtr MUC2 MU3.
    assert (MU13 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m3)
      by mtr MU12 MU3.
    assert (WMC3 : wmono psegsS m2 m3) by (eapply wmono_trans; [exact WMC2| exact WM3]).
    assert (WM13 : wmono psegsS m m3) by (eapply wmono_trans; [exact WM12| exact WM3]).
    clear FRr2 ST2 STO2 MUC2 MU12 WMC2 WM12 MU3 WM3 SCa MI2.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m3 F fc); [exact MI3| exact ST3| lia| clear - AL; Z.div_mod_to_equations; lia
                                                             | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC3]. }
    intros ms4 PO4. destruct PO4 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m4 & -> & MU4 & WM4 & MI4 & ST4 & SC4).
    rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x4dc))) by (cbn; lia).
    assert (FR4 : rw_cells psegsS m4 (sp + -48) _) by (eapply rw_cells_transport; [exact FR3| exact MU4| exact WM4| dj]).
    assert (STO4 : stk psegsS m4 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO3| exact MU4| exact WM4| dj]).
    assert (MUC4 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m4) by mtr MUC3 MU4.
    assert (MU14 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m4)
      by mtr MU13 MU4.
    assert (WMC4 : wmono psegsS m2 m4) by (eapply wmono_trans; [exact WMC3| exact WM4]).
    assert (WM14 : wmono psegsS m m4) by (eapply wmono_trans; [exact WM13| exact WM4]).
    clear FR3 ST3 STO3 MUC3 MU13 WMC3 WM13 MU4 WM4 SC3 MI3.
     
    assert (RC : r = 0 \/ r = -1)
      by (destruct (fd_info_cases (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)) as [E|(o & f & c & E)];
          rewrite E in FI; [right| left]; congruence).
    eapply (pfd_open _ A r); [exact RC| exact A8| exact A0| exact AB| exact MI4| exact SC4| |].
    -  
      intros R0 m6 w10 w11 w12 MU6 WM6 MI6 SC6. subst r.
      destruct (fd_info_cases (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)) as [E | (off & fl & cx & E)];
        rewrite E in FI; [exfalso; congruence|].
      assert (EI : info = Some (off, fl, cx)) by congruence. subst info.
      cbv beta iota in OUT. destruct OUT as (O1 & O2 & O3).
      rewrite ?unsigned_litF in O1 by lia. rewrite ?unsigned_litF in O2 by lia. rewrite ?unsigned_litF in O3 by lia.
      specialize (O1 ltac:(lia)). specialize (O2 ltac:(lia)). specialize (O3 ltac:(lia)).
      assert (MUC6 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m6) by mtr MUC4 MU6.
      assert (WMC6 : wmono psegsS m2 m6) by (eapply wmono_trans; [exact WMC4| exact WM6]).
      assert (OFF : rw_cells psegsS m6 (sp + -64) [C8 (Z_to_bv 64 off)])
        by (eapply rw_cells_transport; [exact O1| exact MUC6| exact WMC6| dj]).
      assert (FL : rw_cells psegsS m6 (sp + -52) [C4 (Z_to_bv 64 fl)])
        by (eapply rw_cells_transport; [exact O2| exact MUC6| exact WMC6| dj]).
      assert (CX : rw_cells psegsS m6 (sp + -56) [C4 (Z_to_bv 64 cx)])
        by (eapply rw_cells_transport; [exact O3| exact MUC6| exact WMC6| dj]).
      assert (FR6 : rw_cells psegsS m6 (sp + -48) _) by (eapply rw_cells_transport; [exact FR4| exact MU6| exact WM6| dj]).
      assert (ST6 : stk psegsS m6 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST4| exact MU6| exact WM6| dj]).
      assert (STO6 : stk psegsS m6 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO4| exact MU6| exact WM6| dj]).
      assert (MU16 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m6)
        by mtr MU14 MU6.
      assert (WM16 : wmono psegsS m m6) by (eapply wmono_trans; [exact WM14| exact WM6]).
      clear O1 O2 O3 FR4 ST4 STO4 MUC4 MU14 WMC4 WM14 MU6 WM6 SC4 MI4.
       
      zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m6 F fc); [exact MI6| exact ST6| lia| clear - AL; Z.div_mod_to_equations; lia
                                                               | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC6]. }
      intros ms7 PO7. destruct PO7 as (v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & m7 & -> & MU7 & WM7 & MI7 & ST7 & SC7).
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x528))) by (cbn; lia).
      assert (FR7 : rw_cells psegsS m7 (sp + -48) _) by (eapply rw_cells_transport; [exact FR6| exact MU7| exact WM7| dj]).
      assert (STO7 : stk psegsS m7 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO6| exact MU7| exact WM7| dj]).
      assert (FL7 : rw_cells psegsS m7 (sp + -52) [C4 (Z_to_bv 64 fl)]) by (eapply rw_cells_transport; [exact FL| exact MU7| exact WM7| dj]).
      assert (CX7 : rw_cells psegsS m7 (sp + -56) [C4 (Z_to_bv 64 cx)]) by (eapply rw_cells_transport; [exact CX| exact MU7| exact WM7| dj]).
      assert (MU17 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m7)
        by mtr MU16 MU7.
      assert (MUC7 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m7) by mtr MUC6 MU7.
      assert (WMC7 : wmono psegsS m2 m7) by (eapply wmono_trans; [exact WMC6| exact WM7]).
      assert (WM17 : wmono psegsS m m7) by (eapply wmono_trans; [exact WM16| exact WM7]).
      clear FR6 ST6 STO6 OFF FL CX MUC6 MU16 WMC6 WM16 MU7 WM7 SC6 MI6.
       
      zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m7 F fc); [exact MI7| exact ST7| lia| clear - AL; Z.div_mod_to_equations; lia
                                                               | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC7]. }
      intros ms8 PO8. destruct PO8 as (q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & m8 & -> & MU8 & WM8 & MI8 & ST8 & SC8).
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x534))) by (cbn; lia).
      assert (FR8 : rw_cells psegsS m8 (sp + -48) _) by (eapply rw_cells_transport; [exact FR7| exact MU8| exact WM8| dj]).
      assert (STO8 : stk psegsS m8 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO7| exact MU8| exact WM8| dj]).
      assert (FL8 : rw_cells psegsS m8 (sp + -52) [C4 (Z_to_bv 64 fl)]) by (eapply rw_cells_transport; [exact FL7| exact MU8| exact WM8| dj]).
      assert (CX8 : rw_cells psegsS m8 (sp + -56) [C4 (Z_to_bv 64 cx)]) by (eapply rw_cells_transport; [exact CX7| exact MU8| exact WM8| dj]).
      assert (MU18 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m8)
        by mtr MU17 MU8.
      assert (MUC8 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m8) by mtr MUC7 MU8.
      assert (WMC8 : wmono psegsS m2 m8) by (eapply wmono_trans; [exact WMC7| exact WM8]).
      assert (WM18 : wmono psegsS m m8) by (eapply wmono_trans; [exact WM17| exact WM8]).
      clear FR7 ST7 STO7 FL7 CX7 MUC7 MU17 WMC7 WM17 MU8 WM8 SC7 MI7.
       
      zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (p_dsl_ser_u32_spec (sp + -64) lo A _ _ m8 F fc); [exact MI8| exact ST8| lia| clear - AL; Z.div_mod_to_equations; lia
                                                               | vm_compute; reflexivity| exact A8| exact A0| exact AB| right; lia| exact SC8]. }
      intros ms9 PO9. destruct PO9 as (p5 & p6 & p7 & p11 & p12 & p13 & p14 & p15 & p16 & p17 & m9 & -> & MU9 & WM9 & MI9 & ST9 & SC9).
      rewrite (ret_pc_even (addr! (AddrPS.f_dsl_serialize + 0x540))) by (cbn; lia).
      assert (FR9 : rw_cells psegsS m9 (sp + -48) _) by (eapply rw_cells_transport; [exact FR8| exact MU9| exact WM9| dj]).
      assert (STO9 : stk psegsS m9 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO8| exact MU9| exact WM9| dj]).
      assert (CX9 : rw_cells psegsS m9 (sp + -56) [C4 (Z_to_bv 64 cx)]) by (eapply rw_cells_transport; [exact CX8| exact MU9| exact WM9| dj]).
      assert (MU19 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m9)
        by mtr MU18 MU9.
      assert (MUC9 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m9) by mtr MUC8 MU9.
      assert (WMC9 : wmono psegsS m2 m9) by (eapply wmono_trans; [exact WMC8| exact WM9]).
      assert (WM19 : wmono psegsS m m9) by (eapply wmono_trans; [exact WM18| exact WM9]).
      clear FR8 ST8 STO8 FL8 CX8 MUC8 MU18 WMC8 WM18 MU9 WM9 SC8 MI8.
       
      replace (sp + -56) with (sp + -64 + 8) in CX9 by lia.
      eapply (pfd_cx _ A (sp + -64) cx); [exact A8| exact A0| exact AB| exact MI9| exact SC9| lia| lia| exact CX9| lia|].
      intros m10 k10 k11 k12 MU10 WM10 MI10 SC10.
      assert (FR10 : rw_cells psegsS m10 (sp + -48) _) by (eapply rw_cells_transport; [exact FR9| exact MU10| exact WM10| dj]).
      assert (ST10 : stk psegsS m10 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST9| exact MU10| exact WM10| dj]).
      assert (STO10 : stk psegsS m10 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO9| exact MU10| exact WM10| dj]).
      assert (MU110 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m10)
        by mtr MU19 MU10.
      assert (MUC10 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m10) by mtr MUC9 MU10.
      assert (WMC10 : wmono psegsS m2 m10) by (eapply wmono_trans; [exact WMC9| exact WM10]).
      assert (WM110 : wmono psegsS m m10) by (eapply wmono_trans; [exact WM19| exact WM10]).
      assert (SCF : TrampSysStmtS.sys_cells m10 (DslZlibS.zt_sys t)).
      { eapply sys_cells_munchFD; [exact SC2| exact MUC10| exact WMC10|]. cbn [disjoint_from].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. repeat split; try exact I; lia. }
      clear FR9 ST9 STO9 CX9 MUC9 MU19 WMC9 WM19 MU10 WM10 SC9 MI9 MUC10 WMC10 SC2.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (STL : stk psegsS m10 lo (sp + -48)) by (eapply stk_merge; [exact ST10| exact STO10| lia]).
      release_frame FR10 STL sp. zstep. zstep.
      apply evt_done. unfold dsl_ser_fd_postS. do 15 eexists.
      split; [reflexivity|]. split; [exact MU110|]. split; [exact WM110|]. split; [exact MI10|]. split; [eassumption|].
      split; [exact SCF|].
      rewrite <- (fd_stream_openS s t n off fl cx E). exact SC10.
    -  
      intros R1 m6 w10 w11 w12 MU6 WM6 MI6 SC6. subst r.
      assert (EN : SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n) = (-1, None)).
      { destruct (fd_info_cases (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)) as [E | (off & fl & cx & E)]; [exact E|].
        rewrite E in FI. congruence. }
      assert (FR6 : rw_cells psegsS m6 (sp + -48) _) by (eapply rw_cells_transport; [exact FR4| exact MU6| exact WM6| dj]).
      assert (ST6 : stk psegsS m6 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST4| exact MU6| exact WM6| dj]).
      assert (STO6 : stk psegsS m6 (sp + -64) (sp + -48)) by (eapply stk_transport_disjoint; [exact STO4| exact MU6| exact WM6| dj]).
      assert (MU16 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent); (A, A + 20)] m m6)
        by mtr MU14 MU6.
      assert (MUC6 : munch [(sp - 80, sp + -64); (sp + -48, sp); (A, A + 20)] m2 m6) by mtr MUC4 MU6.
      assert (WMC6 : wmono psegsS m2 m6) by (eapply wmono_trans; [exact WMC4| exact WM6]).
      assert (WM16 : wmono psegsS m m6) by (eapply wmono_trans; [exact WM14| exact WM6]).
      assert (SCF : TrampSysStmtS.sys_cells m6 (DslZlibS.zt_sys t)).
      { eapply sys_cells_munchFD; [exact SC2| exact MUC6| exact WMC6|]. cbn [disjoint_from].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. repeat split; try exact I; lia. }
      clear FR4 ST4 STO4 MUC4 MU14 WMC4 WM14 MU6 WM6 SC4 MI4 MUC6 WMC6 SC2 OUT.
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (STL : stk psegsS m6 lo (sp + -48)) by (eapply stk_merge; [exact ST6| exact STO6| lia]).
      release_frame FR6 STL sp. zstep. zstep.
      apply evt_done. unfold dsl_ser_fd_postS. do 15 eexists.
      split; [reflexivity|]. split; [exact MU16|]. split; [exact WM16|]. split; [exact MI6|]. split; [eassumption|].
      split; [exact SCF|].
      rewrite <- (fd_stream_noneS s t n EN). exact SC6.
  Qed.
End KF.
