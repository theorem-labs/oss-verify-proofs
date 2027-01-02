(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk Arr Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_serbytes H_seru32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require U2Kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).

Definition SU_SER_FD : Z := AddrUS.f_dsl_serialize.

Definition dsl_ser_fd_postSU (x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (F : bvmap 5 word) (fc : bv 32) (ra : word) (sp lo A : Z) (s : list Z) (t : DslZlibS.zt) (n : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x28 x29 x30 x31 : word) (m' : mem),
    ms' = MS (mkR ra (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 0) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             F (ret_pc ra) fc None m' (seg_rom psegsUS)
    /\ munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m'
    /\ wmono psegsUS m m' /\ mem_inv psegsUS m' /\ stk psegsUS m' lo sp
    /\ TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys t)
    /\ scells m' A (s ++ ZSerS.ser_fdS t n).

 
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
  TrampSysStmtSU.sys_cells m s -> munch W m m' -> wmono psegsUS m m' ->
  disjoint_from W (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) (TrampSysStmt.SYS_END AddrUS.d_fabsent - TrampSysStmt.PLAN_TAB AddrUS.d_fabsent) ->
  TrampSysStmtSU.sys_cells m' s.
Proof.
  intros W m m' s SC MU WM D. unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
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

 
Lemma fd_stream_none : forall s t n, SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n) = (-1, None) ->
  ((s ++ map bv_unsigned [Z_to_bv 8 70]) ++ ser_u32 (ZSerS.zsers_i32 n))
    ++ map bv_unsigned [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (Z.b2z (Z.land (-1) 18446744073709551615 <? 1))))]
  = s ++ ZSerS.ser_fdS t n.
Proof.
  intros s t n E. unfold ZSerS.ser_fdS. rewrite E. cbv beta iota zeta. rewrite ser_u32_i32.
  change (map bv_unsigned [Z_to_bv 8 70]) with [70].
  change (map bv_unsigned [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (Z.b2z (Z.land (-1) 18446744073709551615 <? 1))))]) with [0].
  change (-1 =? 0) with false. cbv beta iota. unfold ser_tag, ser_u8. change (70 mod 256) with 70. change (0 mod 256) with 0.
  rewrite app_nil_r, <- !app_assoc. reflexivity.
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

Lemma zx8_byte : forall cx, map bv_unsigned [Z_to_bv 8 (bv_unsigned (zx8 (Z_to_bv 64 cx)))] = [cx mod 256].
Proof.
  intros cx. cbn [map]. f_equal. unfold zx8. rewrite !Z_to_bv_unsigned. unfold bv_wrap.
  change (bv_modulus 8) with 256. change (bv_modulus 64) with 18446744073709551616. change (2 ^ 8) with 256.
  Z.div_mod_to_equations; lia.
Qed.

 
Lemma fd_stream_open : forall s t n off fl cx, SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n) = (0, Some (off, fl, cx)) ->
  (((((((s ++ map bv_unsigned [Z_to_bv 8 70]) ++ ser_u32 (ZSerS.zsers_i32 n))
       ++ map bv_unsigned [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (Z.b2z (Z.land 0 18446744073709551615 <? 1))))])
      ++ ser_u32 (bv_swrap 32 (Z.land off 18446744073709551615 + 0)))
     ++ ser_u32 (Z.shiftr (bv_signed (Z_to_bv 64 off)) 32))
    ++ ser_u32 (bv_swrap 32 (bv_unsigned (Z_to_bv 64 fl))))
   ++ map bv_unsigned [Z_to_bv 8 (bv_unsigned (zx8 (Z_to_bv 64 cx)))])
  = s ++ ZSerS.ser_fdS t n.
Proof.
  intros s t n off fl cx E. unfold ZSerS.ser_fdS. rewrite E. cbv beta iota zeta.
  rewrite ser_u32_i32, ser_u32_lo, ser_u32_hi, ser_u32_fl, zx8_byte.
  change (map bv_unsigned [Z_to_bv 8 70]) with [70].
  change (map bv_unsigned [Z_to_bv 8 (bv_unsigned (Z_to_bv 64 (Z.b2z (Z.land 0 18446744073709551615 <? 1))))]) with [1].
  change (0 =? 0) with true. cbv beta iota. unfold ser_tag, ser_u8, ser_i64. change (70 mod 256) with 70. change (1 mod 256) with 1.
  rewrite fd_le8_split. rewrite <- !app_assoc. reflexivity.
Qed.

 
Local Ltac dj :=
  lazymatch goal with |- disjoint_from _ _ (Z.of_nat ?k) => let v := eval vm_compute in (Z.of_nat k) in change (Z.of_nat k) with v | _ => idtac end;
  cbn [disjoint_from app]; repeat rewrite unsigned_lit by lia; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.

Section KF.
  Hypothesis FD : TrampSysStmtSU.tramp_sysm_fd_infoSU_stmt.

  Lemma dsl_ser_fd_specSU : forall (sp lo A n : Z) (s : list Z) (t : DslZlibS.zt) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    mem_inv psegsUS m -> stk psegsUS m lo sp -> lo + 80 <= sp -> sp mod 16 = 0 -> bv_unsigned x1 mod 2 = 0 ->
    AddrUS.img_hi <= lo -> 164 <= bv_unsigned x4 -> bv_unsigned x4 - 164 + 4 <= lo ->
    A mod 8 = 0 -> 0 < A -> A + 24 <= 2^64 -> sp <= A ->
    scells m A s -> TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys t) ->
    evt psegsUS (dsl_ser_fd_postSU x3 x4 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 F fc x1 sp lo A s t n m)
      (MS (mkR x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 6) x11 (Z_to_bv 64 n) (Z_to_bv 64 A)
               x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          F (Z_to_bv 64 SU_SER_FD) fc None m (seg_rom psegsUS)).
  Proof.
    intros until x31. intros MI ST LO AL RA IH TP ER A8 A0 AB ASP SC SYS.
    assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
    assert (SPR : 0 <= sp <= 2^64) by (destruct ST as (? & ? & _); lia).
    unfold scells in SC.
    pose proof (munch_refl [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m) as MU.
    pose proof (munch_refl [(sp - 64, sp)] m) as MUF.
    pose proof (wmono_refl psegsUS m) as WM.
    unfold SU_SER_FD.
     
    zstep. carve_frame 64%nat ST. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep.
    br_f Br. try clear Br.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
     
    assert (SYS1 : TrampSysStmtSU.sys_cells m1 (DslZlibS.zt_sys t)).
    { eapply sys_cells_munchFD; [exact SYS| exact MUF| exact WM|]. cbn [disjoint_from]. split; [| exact I].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
     
    destruct (proj1 (Startup_kit.rw_cells_app psegsUS m1 (sp + -64) [C8 (Z_to_bv 64 0); CB 4 _; C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)] _) FR)
      as [FRL FRr].
    pose proof (stk_of_rw_cells psegsUS m1 _ _ FRL) as STO1.
    destruct (proj1 (Startup_kit.rw_cells_app psegsUS m1 (sp + -64) [C8 (Z_to_bv 64 0)] _) FRL) as [O1 FRL2].
    destruct (proj1 (Startup_kit.rw_cells_app psegsUS m1 _ [CB 4 _] _) FRL2) as [_ FRL3].
    destruct (proj1 (Startup_kit.rw_cells_app psegsUS m1 _ [C4 (Z_to_bv 64 0)] _) FRL3) as [O3 O2].
    cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in FRr, STO1, O3, O2.
    replace (sp + -64 + 20) with (sp + -44) in FRr, STO1 by lia.
    replace (sp + -64 + 8 + 4) with (sp + -52) in O3, O2 by lia.
    replace (sp + -52 + 4) with (sp + -48) in O2 by lia.
    clear FRL FRL2 FRL3.
     
    unfold TrampSysStmtSU.tramp_sysm_fd_infoSU_stmt, TrampSysStmt.tramp_sysm_fd_info_stmt in FD.
    epose proof (FD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F fc m1 (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n) lo
                    (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 0)) as L1.
    revert L1. destruct (SysState.sysm_fd_info (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)) as [r info] eqn:FI. intros L1.
    eapply evt_cut.
    { eapply L1.
      - unfold TrampSysStmt.sys_pre. rewrite unsigned_lit by lia.
        split; [exact SYS1|]. split; [exact ST|]. split; [lia|]. split; [exact MI|].
        split; [unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia| exact TP].
      - f_equal. apply swrap32_i32.
      - apply zsers_i32_range.
      - rewrite unsigned_lit by lia. intros _. split; [exact O1|]. unfold TrampSysStmt.buf_apart. right.
        rewrite unsigned_lit by lia. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - rewrite unsigned_lit by lia. intros _. split; [exact O2|]. unfold TrampSysStmt.buf_apart. right.
        rewrite unsigned_lit by lia. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - rewrite unsigned_lit by lia. intros _. split; [exact O3|]. unfold TrampSysStmt.buf_apart. right.
        rewrite unsigned_lit by lia. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
      - rewrite !unsigned_lit by lia. lia.
      - rewrite !unsigned_lit by lia. lia.
      - rewrite !unsigned_lit by lia. lia. }
    intros ms2 PO2. unfold TrampSysStmt.sys_post in PO2.
    destruct PO2 as (u0 & u1 & u2 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m2 & -> & MU2 & WM2 & MI2 & ST2 & SC2 & OUT).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x300))) by (cbn; lia).
    rewrite !unsigned_lit in MU2, ST2, OUT by lia.
     
    assert (FRr2 : rw_cells psegsUS m2 (sp + -44) _) by (eapply rw_cells_transport; [exact FRr| exact MU2| exact WM2| dj]).
    assert (SCa : rw_cells psegsUS m2 A _) by (eapply rw_cells_transport; [exact SC| exact MU2| exact WM2| dj]).
    assert (STO2 : stk psegsUS m2 (sp + -64) (sp + -44)) by (eapply U2Kit.stk_wmono; [exact STO1| lia| exact WM2]).
    assert (MU12 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m2).
    { eapply munch_trans; [exact MU| eapply munch_weaken; [| exact MU2]]. unfold sub_fp. cbn [outside app].
      intros x (H1 & H2 & H3 & _). repeat rewrite unsigned_lit by lia. repeat split; try exact I; try exact H2; lia. }
    assert (WM12 : wmono psegsUS m m2) by (eapply wmono_trans; eassumption).
    clear MU MU2 WM WM2 MUF FR FRr SC STO1 O1 O2 O3 SYS SYS1 ST MI.
    pose proof (munch_refl [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2) as MUC.
    pose proof (wmono_refl psegsUS m2) as WMC.
    rewrite swrap32_i32.
     
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ (sp + -44) [CB 3 _] _) FRr2) as [_ BT].
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [C1 _] _) BT) as [BT1 _]. clear BT.
    apply rw_cells_bytes_at in BT1. cbn [cells_size csize cells_bytes cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in BT1.
    replace (sp + -44 + 3) with (sp + -41) in BT1 by lia.
    eapply evt_cut.
    { eapply (dsl_ser_bytes_spec A (sp + -41) 1 s _ _ F fc); [exact A8| exact A0| exact AB| exact BT1| lia| reflexivity| lia| exact MI2| exact SCa]. }
    intros ms3 PO3. destruct PO3 as (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & m3 & -> & MU3 & WM3 & MI3 & SC3).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x320))) by (cbn; lia).
    match goal with H : rw_cells psegsUS ?mx (sp + -44) _ |- _ => rename H into FRp end.
    match goal with H : stk psegsUS ?mx lo (sp + -64) |- _ => rename H into STp end.
    match goal with H : stk psegsUS ?mx (sp + -64) (sp + -44) |- _ => rename H into STOp end.
    assert (FR3 : rw_cells psegsUS m3 (sp + -44) _) by (eapply rw_cells_transport; [exact FRp| exact MU3| exact WM3| dj]).
    assert (ST3 : stk psegsUS m3 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact STp| exact MU3| exact WM3| dj]).
    assert (STO3 : stk psegsUS m3 (sp + -64) (sp + -44)) by (eapply stk_transport_disjoint; [exact STOp| exact MU3| exact WM3| dj]).
    match goal with H : munch _ m2 ?mx |- _ => rename H into MUCp end.
    match goal with H : wmono psegsUS m2 ?mx |- _ => rename H into WMCp end.
    match goal with H : munch _ m ?mx |- _ => rename H into MU12p end.
    match goal with H : wmono psegsUS m ?mx |- _ => rename H into WM12p end.
    assert (MUC3 : munch [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2 m3).
    { eapply munch_trans; [exact MUCp| eapply munch_weaken; [| exact MU3]]. unfold sub_fp. cbn [outside]. tauto. }
    assert (MU13 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m3).
    { eapply munch_trans; [exact MU12p| eapply munch_weaken; [| exact MU3]]. unfold sub_fp. cbn [outside]. tauto. }
    assert (WMC3 : wmono psegsUS m2 m3) by (eapply wmono_trans; eassumption).
    assert (WM13 : wmono psegsUS m m3) by (eapply wmono_trans; eassumption).
    clear FRp STp STOp MUCp WMCp MU12p WM12p MU3 WM3 BT1 SCa MI2.
     
    zstep. zstep. zstep.
    eapply evt_cut.
    { eapply (dsl_ser_u32_spec (sp + -64) lo A (ZSerS.zsers_i32 n) _ m3 F fc); [exact MI3| exact ST3| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                                             | exact A8| exact A0| exact AB| right; lia| exact SC3]. }
    intros ms4 PO4. destruct PO4 as (z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & m4 & -> & MU4 & WM4 & MI4 & ST4 & SC4).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x32c))) by (cbn; lia).
    unfold scells in SC4.
    assert (FR4 : rw_cells psegsUS m4 (sp + -44) _) by (eapply rw_cells_transport; [exact FR3| exact MU4| exact WM4| dj]).
    assert (STO4 : stk psegsUS m4 (sp + -64) (sp + -44)) by (eapply stk_transport_disjoint; [exact STO3| exact MU4| exact WM4| dj]).
    assert (MUC4 : munch [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2 m4).
    { eapply munch_trans; [exact MUC3| eapply munch_weaken; [| exact MU4]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
    assert (MU14 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m4).
    { eapply munch_trans; [exact MU13| eapply munch_weaken; [| exact MU4]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
    assert (WMC4 : wmono psegsUS m2 m4) by (eapply wmono_trans; eassumption).
    assert (WM14 : wmono psegsUS m m4) by (eapply wmono_trans; eassumption).
    clear FR3 ST3 STO3 MUC3 MU13 WMC3 WM13 MU4 WM4 SC3 MI3.
     
    zstep. sb_fix. zstep. zstep. zstep. zstep.
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ (sp + -44) [CB 3 _] _) FR4) as [_ BT].
    pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [C1 _] _) BT) as [BT1 _]. clear BT.
    apply rw_cells_bytes_at in BT1. cbn [cells_size csize cells_bytes cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in BT1.
    replace (sp + -44 + 3) with (sp + -41) in BT1 by lia.
    eapply evt_cut.
    { eapply (dsl_ser_bytes_spec A (sp + -41) 1 _ _ _ F fc); [exact A8| exact A0| exact AB| exact BT1| lia| reflexivity| lia| exact MI4| exact SC4]. }
    intros ms6 PO6. destruct PO6 as (w5 & w6 & w7 & w11 & w12 & w13 & w14 & w15 & w16 & w17 & m6 & -> & MU6 & WM6 & MI6 & SC6).
    rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x340))) by (cbn; lia).
    unfold scells in SC6.
    assert (FR6 : rw_cells psegsUS m6 (sp + -44) _) by (eapply rw_cells_transport; [exact FR4| exact MU6| exact WM6| dj]).
    assert (ST6 : stk psegsUS m6 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST4| exact MU6| exact WM6| dj]).
    assert (STO6 : stk psegsUS m6 (sp + -64) (sp + -44)) by (eapply stk_transport_disjoint; [exact STO4| exact MU6| exact WM6| dj]).
    assert (MUC6 : munch [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2 m6).
    { eapply munch_trans; [exact MUC4| eapply munch_weaken; [| exact MU6]]. unfold sub_fp. cbn [outside]. tauto. }
    assert (MU16 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m6).
    { eapply munch_trans; [exact MU14| eapply munch_weaken; [| exact MU6]]. unfold sub_fp. cbn [outside]. tauto. }
    assert (WMC6 : wmono psegsUS m2 m6) by (eapply wmono_trans; eassumption).
    assert (WM16 : wmono psegsUS m m6) by (eapply wmono_trans; eassumption).
    clear FR4 ST4 STO4 MUC4 MU14 WMC4 WM14 MU6 WM6 SC4 MI4 BT1.
     
    assert (SCF : TrampSysStmtSU.sys_cells m6 (DslZlibS.zt_sys t)).
    { eapply sys_cells_munchFD; [exact SC2| exact MUC6| exact WMC6|]. cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
     
    destruct (fd_info_cases (DslZlibS.zt_sys t) (ZSerS.zsers_i32 n)) as [E | (off & fl & cx & E)]; rewrite E in FI; injection FI as <- <-.
    -  
      zstep. br_t Br. try clear Br.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (STL : stk psegsUS m6 lo (sp + -44)) by (eapply stk_merge; [exact ST6| exact STO6| lia]).
      release_frame FR6 STL sp. zstep.
      apply evt_done. unfold dsl_ser_fd_postSU. do 15 eexists.
      split; [reflexivity|]. split; [exact MU16|]. split; [exact WM16|]. split; [exact MI6|]. split; [exact STL|]. split; [exact SCF|].
      unfold scells. rewrite <- (fd_stream_none s t n E). exact SC6.
    -  
      zstep. br_f Br. try clear Br. clear SCF.
      destruct OUT as (O1 & O2 & O3). rewrite !unsigned_lit in O2, O3 by lia.
      specialize (O1 ltac:(lia)). specialize (O2 ltac:(lia)). specialize (O3 ltac:(lia)).
      assert (OFF : rw_cells psegsUS m6 (sp + -64) [C8 (Z_to_bv 64 off)]) by (eapply rw_cells_transport; [exact O1| exact MUC6| exact WMC6| dj]).
      assert (FL : rw_cells psegsUS m6 (sp + -48) [C4 (Z_to_bv 64 fl)]) by (eapply rw_cells_transport; [exact O2| exact MUC6| exact WMC6| dj]).
      assert (CX : rw_cells psegsUS m6 (sp + -52) [C4 (Z_to_bv 64 cx)]) by (eapply rw_cells_transport; [exact O3| exact MUC6| exact WMC6| dj]).
      clear O1 O2 O3.
       
      zstep. zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m6 F fc); [exact MI6| exact ST6| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                              | exact A8| exact A0| exact AB| right; lia| exact SC6]. }
      intros ms7 PO7. destruct PO7 as (v5 & v6 & v7 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & m7 & -> & MU7 & WM7 & MI7 & ST7 & SC7).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x354))) by (cbn; lia).
      unfold scells in SC7.
      assert (FR7 : rw_cells psegsUS m7 (sp + -44) _) by (eapply rw_cells_transport; [exact FR6| exact MU7| exact WM7| dj]).
      assert (STO7 : stk psegsUS m7 (sp + -64) (sp + -44)) by (eapply stk_transport_disjoint; [exact STO6| exact MU7| exact WM7| dj]).
      assert (FL7 : rw_cells psegsUS m7 (sp + -48) [C4 (Z_to_bv 64 fl)]) by (eapply rw_cells_transport; [exact FL| exact MU7| exact WM7| dj]).
      assert (CX7 : rw_cells psegsUS m7 (sp + -52) [C4 (Z_to_bv 64 cx)]) by (eapply rw_cells_transport; [exact CX| exact MU7| exact WM7| dj]).
      assert (MUC7 : munch [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2 m7).
      { eapply munch_trans; [exact MUC6| eapply munch_weaken; [| exact MU7]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
      assert (MU17 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m7).
      { eapply munch_trans; [exact MU16| eapply munch_weaken; [| exact MU7]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
      assert (WMC7 : wmono psegsUS m2 m7) by (eapply wmono_trans; eassumption).
      assert (WM17 : wmono psegsUS m m7) by (eapply wmono_trans; eassumption).
      clear FR6 ST6 STO6 FL CX OFF MUC6 MU16 WMC6 WM16 MU7 WM7 SC6 MI6.
       
      zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m7 F fc); [exact MI7| exact ST7| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                              | exact A8| exact A0| exact AB| right; lia| exact SC7]. }
      intros ms8 PO8. destruct PO8 as (q5 & q6 & q7 & q11 & q12 & q13 & q14 & q15 & q16 & q17 & m8 & -> & MU8 & WM8 & MI8 & ST8 & SC8).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x360))) by (cbn; lia).
      unfold scells in SC8.
      assert (FR8 : rw_cells psegsUS m8 (sp + -44) _) by (eapply rw_cells_transport; [exact FR7| exact MU8| exact WM8| dj]).
      assert (STO8 : stk psegsUS m8 (sp + -64) (sp + -44)) by (eapply stk_transport_disjoint; [exact STO7| exact MU8| exact WM8| dj]).
      assert (FL8 : rw_cells psegsUS m8 (sp + -48) [C4 (Z_to_bv 64 fl)]) by (eapply rw_cells_transport; [exact FL7| exact MU8| exact WM8| dj]).
      assert (CX8 : rw_cells psegsUS m8 (sp + -52) [C4 (Z_to_bv 64 cx)]) by (eapply rw_cells_transport; [exact CX7| exact MU8| exact WM8| dj]).
      assert (MUC8 : munch [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2 m8).
      { eapply munch_trans; [exact MUC7| eapply munch_weaken; [| exact MU8]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
      assert (MU18 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m8).
      { eapply munch_trans; [exact MU17| eapply munch_weaken; [| exact MU8]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
      assert (WMC8 : wmono psegsUS m2 m8) by (eapply wmono_trans; eassumption).
      assert (WM18 : wmono psegsUS m m8) by (eapply wmono_trans; eassumption).
      clear FR7 ST7 STO7 FL7 CX7 MUC7 MU17 WMC7 WM17 MU8 WM8 SC7 MI7.
       
      zstep. zstep. zstep.
      eapply evt_cut.
      { eapply (dsl_ser_u32_spec (sp + -64) lo A _ _ m8 F fc); [exact MI8| exact ST8| lia| clear - AL; Z.div_mod_to_equations; lia| vm_compute; reflexivity
                                                              | exact A8| exact A0| exact AB| right; lia| exact SC8]. }
      intros ms9 PO9. destruct PO9 as (p5 & p6 & p7 & p11 & p12 & p13 & p14 & p15 & p16 & p17 & m9 & -> & MU9 & WM9 & MI9 & ST9 & SC9).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x36c))) by (cbn; lia).
      unfold scells in SC9.
      assert (FR9 : rw_cells psegsUS m9 (sp + -44) _) by (eapply rw_cells_transport; [exact FR8| exact MU9| exact WM9| dj]).
      assert (STO9 : stk psegsUS m9 (sp + -64) (sp + -44)) by (eapply stk_transport_disjoint; [exact STO8| exact MU9| exact WM9| dj]).
      assert (CX9 : rw_cells psegsUS m9 (sp + -52) [C4 (Z_to_bv 64 cx)]) by (eapply rw_cells_transport; [exact CX8| exact MU9| exact WM9| dj]).
      assert (MUC9 : munch [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2 m9).
      { eapply munch_trans; [exact MUC8| eapply munch_weaken; [| exact MU9]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
      assert (MU19 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m9).
      { eapply munch_trans; [exact MU18| eapply munch_weaken; [| exact MU9]]. unfold sub_fp. cbn [outside]. intros x Hx. repeat split; try exact I; lia. }
      assert (WMC9 : wmono psegsUS m2 m9) by (eapply wmono_trans; eassumption).
      assert (WM19 : wmono psegsUS m m9) by (eapply wmono_trans; eassumption).
      clear FR8 ST8 STO8 FL8 CX8 MUC8 MU18 WMC8 WM18 MU9 WM9 SC8 MI8.
       
      assert (CXr : rw_cells psegsUS m9 (sp + -52)
                      [C1 (Z_to_bv 8 (bv_unsigned (Z_to_bv 64 cx))); CB 3 (Z_to_le_bytes 3 (Z.shiftr (bv_unsigned (Z_to_bv 64 cx)) 8))]).
      { eapply InitMem.rw_cells_recast; [exact CX9| | reflexivity| reflexivity]. cbn [cells_wf cell_wf]. split; [exact I| split; [apply length_Z_to_le_bytes| exact I]]. }
      clear CX9.
       
      zstep. zstep. try sb_fix. zstep. zstep. zstep. zstep.
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ (sp + -44) [CB 3 _] _) FR9) as [_ BT].
      pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [C1 _] _) BT) as [BT1 _]. clear BT.
      apply rw_cells_bytes_at in BT1. cbn [cells_size csize cells_bytes cbytes app Nat.add Z.of_nat Pos.of_succ_nat Pos.succ] in BT1.
      replace (sp + -44 + 3) with (sp + -41) in BT1 by lia.
      eapply evt_cut.
      { eapply (dsl_ser_bytes_spec A (sp + -41) 1 _ _ _ F fc); [exact A8| exact A0| exact AB| exact BT1| lia| reflexivity| lia| exact MI9| exact SC9]. }
      intros ms10 PO10. destruct PO10 as (k5 & k6 & k7 & k11 & k12 & k13 & k14 & k15 & k16 & k17 & m10 & -> & MU10 & WM10 & MI10 & SC10).
      rewrite (ret_pc_even (addr! (AddrUS.f_dsl_serialize + 0x384))) by (cbn; lia).
      unfold scells in SC10.
      assert (FR10 : rw_cells psegsUS m10 (sp + -44) _) by (eapply rw_cells_transport; [exact FR9| exact MU10| exact WM10| dj]).
      assert (ST10 : stk psegsUS m10 lo (sp + -64)) by (eapply stk_transport_disjoint; [exact ST9| exact MU10| exact WM10| dj]).
      assert (STO10 : stk psegsUS m10 (sp + -64) (sp + -44)) by (eapply stk_transport_disjoint; [exact STO9| exact MU10| exact WM10| dj]).
      assert (MUC10 : munch [(sp - 80, sp + -64); (sp + -44, sp); (A, A + 20)] m2 m10).
      { eapply munch_trans; [exact MUC9| eapply munch_weaken; [| exact MU10]]. unfold sub_fp. cbn [outside]. tauto. }
      assert (MU110 : munch [(sp - 80, sp); (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (A, A + 20)] m m10).
      { eapply munch_trans; [exact MU19| eapply munch_weaken; [| exact MU10]]. unfold sub_fp. cbn [outside]. tauto. }
      assert (WMC10 : wmono psegsUS m2 m10) by (eapply wmono_trans; eassumption).
      assert (WM110 : wmono psegsUS m m10) by (eapply wmono_trans; eassumption).
      assert (SCF : TrampSysStmtSU.sys_cells m10 (DslZlibS.zt_sys t)).
      { eapply sys_cells_munchFD; [exact SC2| exact MUC10| exact WMC10|]. cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia. }
       
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
      assert (STL : stk psegsUS m10 lo (sp + -44)) by (eapply stk_merge; [exact ST10| exact STO10| lia]).
      release_frame FR10 STL sp. zstep.
      apply evt_done. unfold dsl_ser_fd_postSU. do 15 eexists.
      split; [reflexivity|]. split; [exact MU110|]. split; [exact WM110|]. split; [exact MI10|]. split; [exact STL|]. split; [exact SCF|].
      unfold scells. rewrite <- (fd_stream_open s t n off fl cx E). exact SC10.
  Qed.
End KF.
