(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState SysStateBody.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_convs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_get F_tramp_sysm_calls F_tramp_sysm_file_digest.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A32_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A32.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Definition FMT_statS : list Z :=
  str "sys_stat present=%d size=%lu h=%016llx fds=%d calls=r%u/w%u/s%u/o%u/c%u/f%u" ++ [10; 0].
Definition stat_lineS (p z h n c0 c1 c2 c3 c4 c5 : Z) : list Z :=
  s"sys_stat present=" ++ sdecZ p ++ s" size=" ++ udecZ z ++ s" h=" ++ hex16 h ++ s" fds=" ++ sdecZ n
  ++ s" calls=r" ++ udecZ c0 ++ s"/w" ++ udecZ c1 ++ s"/s" ++ udecZ c2 ++ s"/o" ++ udecZ c3 ++ s"/c" ++ udecZ c4
  ++ s"/f" ++ udecZ c5 ++ [10].
 
Lemma x16_open : forall h, 0 <= h < 2^64 ->
  concat (if 16 <=? zlength (Printf_model.hex_digits 32 h) + (if h =? 0 then 1 else 0) then []
          else [zrepeat 48 (16 - (zlength (Printf_model.hex_digits 32 h) + (if h =? 0 then 1 else 0)))])
  ++ concat (if h =? 0 then [[48]] else []) ++ Printf_model.hex_digits 32 h = hex16 h.
Proof.
  intros h H. rewrite <- (Printf_convs.concat_x16_pieces h H). unfold Printf_convs.x16_pieces. cbv zeta.
  cbn [app concat]. rewrite !concat_app. cbn [concat]. rewrite app_nil_r. reflexivity.
Qed.
Lemma line_statS : forall p z h n c0 c1 c2 c3 c4 c5,
  -2^31 <= p < 2^31 -> 0 <= z < 2^64 -> 0 <= h < 2^64 -> -2^31 <= n < 2^31 ->
  0 <= c0 < 2^32 -> 0 <= c1 < 2^32 -> 0 <= c2 < 2^32 -> 0 <= c3 < 2^32 -> 0 <= c4 < 2^32 -> 0 <= c5 < 2^32 ->
  renders FMT_statS [PA_i p; PA_lu z; PA_lu h; PA_i n; PA_u c0; PA_u c1; PA_u c2; PA_u c3; PA_u c4; PA_u c5]
    (stat_lineS p z h n c0 c1 c2 c3 c4 c5).
Proof.
  intros p z h n c0 c1 c2 c3 c4 c5 R1 R2 R3 R4 R5 R6 R7 R8 R9 R10. unfold FMT_statS, stat_lineS. pp_line.
  rewrite (x16_open h R3). reflexivity.
Qed.

 
Lemma udigits_len : forall f v k, 0 <= v < 10 ^ Z.of_nat k -> (length (DslBytes.udigits_aux v f) <= k)%nat.
Proof.
  induction f as [|f IH]; intros v k R; cbn [DslBytes.udigits_aux]; [cbn [length]; lia|].
  destruct (Z.eqb_spec v 0) as [->|NZ]; [cbn [length]; lia|].
  destruct k as [|k]; [cbn in R; lia|].
  rewrite length_app. cbn [length].
  assert (R' : 0 <= v / 10 < 10 ^ Z.of_nat k).
  { rewrite Nat2Z.inj_succ, Z.pow_succ_r in R by lia.
    split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; lia. }
  specialize (IH (v / 10) k R'). lia.
Qed.
Lemma udecZ_len : forall v k, 0 <= v < 10 ^ Z.of_nat k -> (1 <= k)%nat -> (length (udecZ v) <= k)%nat.
Proof. intros v k R K. unfold udecZ. destruct (v =? 0); [cbn [length]; lia| apply udigits_len; exact R]. Qed.
Lemma sdecZ_len : forall v k, 0 <= v < 10 ^ Z.of_nat k -> (1 <= k)%nat -> (length (sdecZ v) <= k)%nat.
Proof.
  intros v k R K. unfold sdecZ. destruct (Z.ltb_spec v 0); [lia|]. apply udecZ_len; assumption.
Qed.
Lemma hex_aux_len : forall k v acc, length (DslBytes.hex_aux k v acc) = (k + length acc)%nat.
Proof. induction k as [|k IH]; intros v acc; cbn [DslBytes.hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia. Qed.
Lemma hex16_len : forall v, length (hex16 v) = 16%nat.
Proof. intros v. unfold hex16. rewrite hex_aux_len. reflexivity. Qed.

Lemma stat_lineS_len : forall p z h n c0 c1 c2 c3 c4 c5,
  0 <= p <= 1 -> 0 <= z < 2^64 -> 0 <= n <= 64 ->
  0 <= c0 < 2^32 -> 0 <= c1 < 2^32 -> 0 <= c2 < 2^32 -> 0 <= c3 < 2^32 -> 0 <= c4 < 2^32 -> 0 <= c5 < 2^32 ->
  1 <= zlength (stat_lineS p z h n c0 c1 c2 c3 c4 c5) <= 239.
Proof.
  intros p z h n c0 c1 c2 c3 c4 c5 R1 R2 R4 R5 R6 R7 R8 R9 R10.
  assert (P1 : 10 ^ Z.of_nat 1 = 10) by reflexivity.
  assert (P2 : 10 ^ Z.of_nat 2 = 100) by reflexivity.
  assert (P10 : 10 ^ Z.of_nat 10 = 10000000000) by reflexivity.
  assert (P20 : 10 ^ Z.of_nat 20 = 100000000000000000000) by reflexivity.
  pose proof (sdecZ_len p 1 ltac:(rewrite P1; lia) ltac:(lia)) as L1.
  pose proof (udecZ_len z 20 ltac:(rewrite P20; lia) ltac:(lia)) as L2.
  pose proof (hex16_len h) as L3.
  pose proof (sdecZ_len n 2 ltac:(rewrite P2; lia) ltac:(lia)) as L4.
  pose proof (udecZ_len c0 10 ltac:(rewrite P10; lia) ltac:(lia)) as L5.
  pose proof (udecZ_len c1 10 ltac:(rewrite P10; lia) ltac:(lia)) as L6.
  pose proof (udecZ_len c2 10 ltac:(rewrite P10; lia) ltac:(lia)) as L7.
  pose proof (udecZ_len c3 10 ltac:(rewrite P10; lia) ltac:(lia)) as L8.
  pose proof (udecZ_len c4 10 ltac:(rewrite P10; lia) ltac:(lia)) as L9.
  pose proof (udecZ_len c5 10 ltac:(rewrite P10; lia) ltac:(lia)) as L10.
  unfold stat_lineS, zlength. cbv delta [DslBytes.byte] in *.
  generalize dependent (sdecZ p). generalize dependent (udecZ z). generalize dependent (hex16 h).
  generalize dependent (sdecZ n). generalize dependent (udecZ c0). generalize dependent (udecZ c1).
  generalize dependent (udecZ c2). generalize dependent (udecZ c3). generalize dependent (udecZ c4).
  generalize dependent (udecZ c5). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma stat_lineS_bytes : forall p z h n c0 c1 c2 c3 c4 c5,
  Forall (fun ch => 0 <= ch < 256) (stat_lineS p z h n c0 c1 c2 c3 c4 c5).
Proof.
  intros. unfold stat_lineS.
  repeat first [apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_hex16| apply bytes_ok_s| apply bytes_ok_nil
               | apply bytes_ok_app| apply bytes_ok_cons; [lia|]].
Qed.

 
 
 
Lemma present_range : forall s, 0 <= SysState.sysm_file_present s <= 1.
Proof. intros s. unfold SysState.sysm_file_present. destruct (SysState.s_absent s); lia. Qed.
Lemma size_range : forall s, SysState.sys_wf s -> 0 <= SysState.sysm_file_size s < 2^64.
Proof.
  intros s W. unfold SysState.sysm_file_size. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & SZ & _).
  destruct (SysState.s_absent s); lia.
Qed.
Lemma fnv1a_range : forall bs h, 0 <= h < 2^64 -> 0 <= SysState.fnv1a h bs < 2^64.
Proof.
  induction bs as [|b r IH]; intros h H; cbn [SysState.fnv1a]; [exact H|].
  apply IH. unfold SysState.m64. apply Z.mod_pos_bound. lia.
Qed.
Lemma digest_range : forall s, 0 <= SysState.sysm_file_digest s < 2^64.
Proof. intros s. unfold SysState.sysm_file_digest. apply fnv1a_range. unfold SysState.FNV_OFFSET. lia. Qed.
Lemma nfds_range : forall s, 0 <= SysState.sysm_nfds s <= 64.
Proof.
  intros s. unfold SysState.sysm_nfds, SysState.nfds_open, SysState.NFD.
  pose proof (List.filter_length_le (fun d => negb (SysState.d_used d =? 0)) (firstn (Z.to_nat 64) (SysState.s_fds s))) as H.
  rewrite length_firstn in H. lia.
Qed.
Lemma calls_range : forall s k, SysState.sys_wf s -> 0 <= SysState.sysm_calls s k < 2^32.
Proof.
  intros s k W. destruct W as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & CL & _).
  unfold SysState.sysm_calls, SysState.nthz. destruct (k <? SysState.NKINDS); [| lia].
  destruct (Nat.lt_ge_cases (Z.to_nat k) (length (SysState.s_calls s))) as [L|L].
  - exact (proj1 (Forall_nth _ _) CL _ 0 L).
  - rewrite nth_overflow by exact L. lia.
Qed.

 
Lemma sx32z_low : forall c, 0 <= c < 2^32 -> bv_unsigned (Z_to_bv 64 (TrampSysStmt.sx32z c)) mod 2^32 = c.
Proof.
  intros c R. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64).
  rewrite mod64_mod32G. unfold TrampSysStmt.sx32z. rewrite (Z.mod_small c (2 ^ 32)) by lia.
  destruct (Z.ltb_spec c (2 ^ 31)).
  - apply Z.mod_small; lia.
  - replace (c - 2 ^ 32) with (c + (-1) * 2 ^ 32) by lia. rewrite Z_mod_plus_full. apply Z.mod_small; lia.
Qed.
Lemma arg_i_ok : forall i, -2^31 <= i < 2^31 -> Pf_iface.arg_static (Z_to_bv 64 i) (PA_i i).
Proof.
  intros i R. cbn [Pf_iface.arg_static]. split; [exact R|].
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2 ^ 64). apply mod64_mod32G.
Qed.
Lemma arg_lu_ok : forall u, 0 <= u < 2^64 -> Pf_iface.arg_static (Z_to_bv 64 u) (PA_lu u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply unsigned_lit. lia. Qed.
Lemma arg_u_ok : forall u, 0 <= u < 2^32 -> Pf_iface.arg_static (Z_to_bv 64 (TrampSysStmt.sx32z u)) (PA_u u).
Proof. intros u R. cbn [Pf_iface.arg_static]. split; [exact R|]. apply sx32z_low. exact R. Qed.

 
Lemma zt_same : forall t : DslZlibS.zt,
  DslZlibS.zt_set_errno (DslZlibS.zt_set_sys t (DslZlibS.zt_sys t)) (DslZlibS.zt_errno t) = t.
Proof. intros t. destruct t. reflexivity. Qed.
Lemma mf_t : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mf_refl0 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d d.
Proof.
  intros d P. assert (E : sd_t d (d_t d) = d) by (destruct d; reflexivity).
  pose proof (mf_t d (d_t d) P) as M. rewrite E in M. exact M.
Qed.

 
Lemma presS_of_munch_out32 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

 
Lemma rw4 : forall (m : word -> option byte) A (a b c e : word),
  rw_cells psegsS m A [C8 a] -> rw_cells psegsS m (A + 8) [C8 b] -> rw_cells psegsS m (A + 16) [C8 c] ->
  rw_cells psegsS m (A + 24) [C8 e] -> rw_cells psegsS m A [C8 a; C8 b; C8 c; C8 e].
Proof.
  intros m A a b c e H0 H1 H2 H3.
  change [C8 a; C8 b; C8 c; C8 e] with ([C8 a] ++ [C8 b] ++ [C8 c] ++ [C8 e]).
  apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact H0|]. cbn [cells_size csize Nat.add].
  apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [replace (A + Z.of_nat 8) with (A + 8) by lia; exact H1|].
  cbn [cells_size csize Nat.add].
  apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [replace (A + Z.of_nat 8 + Z.of_nat 8) with (A + 16) by lia; exact H2|].
  cbn [cells_size csize Nat.add]. replace (A + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (A + 24) by lia. exact H3.
Qed.

 
 
 
Definition GW (SP : Z) : list (Z * Z) := [(SP, SP); (TrampSysStmt.PLAN_TAB AddrPS.d_fabsent, TrampSysStmt.SYS_END AddrPS.d_fabsent)].

Lemma gcall : forall (f : Z) (val : SysState.sysS -> Z),
  TrampSysStmt.sysm_getter_stmt psegsS AddrPS.d_fabsent f val ->
  forall (Q : machine_state -> Prop) (s : SysState.sysS) (lo SP : Z) (m0 m : word -> option byte)
    (ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= SP < 2^64 -> lo <= SP ->
  (TrampSysStmt.SYS_END AddrPS.d_fabsent <= SP \/ SP <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) -> 164 <= bv_unsigned tp ->
  TrampSysStmtS.sys_cells m s -> stk psegsS m lo SP -> mem_inv psegsS m -> munch (GW SP) m0 m -> wmono psegsS m0 m ->
  (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte),
     TrampSysStmtS.sys_cells m' s -> stk psegsS m' lo SP -> mem_inv psegsS m' -> munch (GW SP) m0 m' -> wmono psegsS m0 m' ->
     evt psegsS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (val s)) y11 y12 y13 y14 y15 y16 y17
                      s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                   t3 t4 t5 t6) F (Z_to_bv 64 f) fc None m (seg_rom psegsS)).
Proof.
  intros f val G Q s lo SP m0 m ra gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc SPR LOS SEP TP SC ST MI MU0 WM0 K.
  assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; lia).
  eapply evt_cut.
  { apply (G ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
             F fc m s lo).
    unfold TrampSysStmt.sys_pre. rewrite SPU.
    refine (conj SC (conj ST (conj _ (conj MI (conj _ TP))))); lia. }
  cbv beta. intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM
                        & MI' & ST' & SC').
  rewrite SPU in MU, ST'. cbn [app] in MU. replace (SP - 0) with SP in MU by lia.
  apply K; try assumption.
  - exact (munch_trans _ _ _ _ MU0 MU).
  - exact (wmono_trans psegsS _ _ _ WM0 WM).
Qed.

Lemma gcall_calls : forall (k : Z),
  0 <= k < 2^31 ->
  forall (Q : machine_state -> Prop) (s : SysState.sysS) (lo SP : Z) (m0 m : word -> option byte)
    (ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32),
  0 <= SP < 2^64 -> lo <= SP ->
  (TrampSysStmt.SYS_END AddrPS.d_fabsent <= SP \/ SP <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent) -> 164 <= bv_unsigned tp ->
  TrampSysStmtS.sys_cells m s -> stk psegsS m lo SP -> mem_inv psegsS m -> munch (GW SP) m0 m -> wmono psegsS m0 m ->
  (forall (y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word) (m' : word -> option byte),
     TrampSysStmtS.sys_cells m' s -> stk psegsS m' lo SP -> mem_inv psegsS m' -> munch (GW SP) m0 m' -> wmono psegsS m0 m' ->
     evt psegsS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp y5 y6 y7 s0 s1 (Z_to_bv 64 (TrampSysStmt.sx32z (SysState.sysm_calls s k)))
                      y11 y12 y13 y14 y15 y16 y17 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31)
                  F (ret_pc ra) fc None m' (seg_rom psegsS))) ->
  evt psegsS Q (MS (mkR ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 k) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9
                   s10 s11 t3 t4 t5 t6) F (Z_to_bv 64 AddrPS.f_tramp_sysm_calls) fc None m (seg_rom psegsS)).
Proof.
  intros k KR Q s lo SP m0 m ra gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
         F fc SPR LOS SEP TP SC ST MI MU0 WM0 K.
  assert (SPU : bv_unsigned (Z_to_bv 64 SP) = SP) by (apply unsigned_lit; lia).
  pose proof F_tramp_sysm_calls.tramp_sysm_calls_spec as G.
  unfold TrampSysStmt.tramp_sysm_calls_stmt in G.
  eapply evt_cut.
  { apply (G ra (Z_to_bv 64 SP) gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 k) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
             t3 t4 t5 t6 F fc m s k lo); [| reflexivity| exact KR].
    unfold TrampSysStmt.sys_pre. rewrite SPU.
    refine (conj SC (conj ST (conj _ (conj MI (conj _ TP))))); lia. }
  cbv beta. intros ms' (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m' & -> & MU & WM
                        & MI' & ST' & SC').
  rewrite SPU in MU, ST'. cbn [app] in MU. replace (SP - 0) with SP in MU by lia.
  apply K; try assumption.
  - exact (munch_trans _ _ _ _ MU0 MU).
  - exact (wmono_trans psegsS _ _ _ WM0 WM).
Qed.

Section Arm32S.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable zstepS    : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj Z.
  Variable zkill_def : zstrm -> deflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_inf : zstrm -> inflate_state -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zkill_gz  : GzStateS.gzst -> MD PState bptr DslZlibS.zt DslZlibS.zobj unit.
  Variable zser_def  : DslZlibS.zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf  : DslZlibS.zt -> Z -> zstrm -> inflate_state -> list Z.
  Variable zser_gz   : DslZlibS.zt -> Z -> GzStateS.gzst -> list Z.
  Variable zser_fd   : DslZlibS.zt -> Z -> list Z.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> zstrm -> deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> zstrm -> inflate_state -> Prop.
  Variable gz_rhinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable gz_whinv  : mem -> (N -> option block) -> Z -> GzStateS.gzst -> Prop.
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis Z32S : zstepS 32%N = SysArmsS.op_sys_stat ps_so set_so_ps.
  Hypothesis BK32S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 32%N.
  Hypothesis BKK32S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 32%N.
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawS librep.

  Theorem stat_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 32%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GROOM _.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((32 =? 27)%N) with false. change ((28 <=? 32)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))) | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z32S. unfold SysArmsS.op_sys_stat.
    rewrite <- S_T_ENTRY_arm. unfold wz in *.
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
     
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta zeta.
    set (sy := DslZlibS.zt_sys (d_t d)).
     
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336) by (apply unsigned_lit; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
    destruct (stk_split psegsS m (ac_lo F) (ac_sp F - 336) (ac_sp F) ST ltac:(lia)) as [STL STH].
     
    pose proof SYS as SYSW. unfold TrampSysStmtS.sys_cells, TrampSysStmt.sys_cells in SYSW.
    destruct SYSW as (_ & _ & _ & _ & _ & WFS).
    pose proof (present_range sy) as PRR. pose proof (size_range sy WFS) as SZR. pose proof (digest_range sy) as DGR.
    pose proof (nfds_range sy) as NFR.
    pose proof (calls_range sy 0 WFS) as C0R. pose proof (calls_range sy 1 WFS) as C1R. pose proof (calls_range sy 2 WFS) as C2R.
    pose proof (calls_range sy 3 WFS) as C3R. pose proof (calls_range sy 4 WFS) as C4R. pose proof (calls_range sy 5 WFS) as C5R.
     
    pose proof (rw_cells_split_CB psegsS m (ac_sp F - 336) [] 232 loc [] [32; 200]%nat LOC ltac:(reflexivity)) as LS.
    cbn [mk_CB_cells app] in LS.
    lazymatch type of LS with rw_cells _ _ _ (Cells.CB 32 ?b0 :: Cells.CB 200 ?b1 :: _) =>
      set (l0 := b0) in LS; set (l1 := b1) in LS end.
    pose proof (rw_cells_cb_wordsS m (ac_sp F - 336) [] 4 l0 [Cells.CB 200 l1] LS) as LS2. clear LS.
    cbn [zcells zjunks app map] in LS2.
    lazymatch type of LS2 with rw_cells _ _ _ (C8 ?w0 :: C8 ?w1 :: C8 ?w2 :: C8 ?w3 :: Cells.CB 200 _ :: []) =>
      set (u0 := w0) in LS2; set (u1 := w1) in LS2; set (u2 := w2) in LS2; set (u3 := w3) in LS2 end.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS2) as [U0 LS3]. cbn [cells_size csize Nat.add] in LS3. clear LS2.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS3) as [U1 LS4]. cbn [cells_size csize Nat.add] in LS4. clear LS3.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS4) as [U2 LS5]. cbn [cells_size csize Nat.add] in LS5. clear LS4.
    pose proof (proj1 (rw_cells_app psegsS _ _ [_] _) LS5) as [U3 UHI]. cbn [cells_size csize Nat.add] in UHI. clear LS5.
    replace (ac_sp F - 336 + Z.of_nat 8) with (ac_sp F - 336 + 8) in U1 by lia.
    replace (ac_sp F - 336 + Z.of_nat 8 + Z.of_nat 8) with (ac_sp F - 336 + 16) in U2 by lia.
    replace (ac_sp F - 336 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (ac_sp F - 336 + 24) in U3 by lia.
    replace (ac_sp F - 336 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8 + Z.of_nat 8) with (ac_sp F - 336 + 32) in UHI by lia.
     
    assert (SEP : TrampSysStmt.SYS_END AddrPS.d_fabsent <= ac_sp F - 336 \/ ac_sp F - 336 <= TrampSysStmt.PLAN_TAB AddrPS.d_fabsent)
      by (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia).
    assert (TPG : 164 <= bv_unsigned (Z_to_bv 64 RATP)) by (rewrite TPR; unfold RATP; lia).
    pose proof (munch_refl (GW (ac_sp F - 336)) m) as MU0. pose proof (wmono_refl psegsS m) as WM0.
    apply PA_fr_lib.implM_prefix'. apply s32_s0.
    eapply (gcall _ _ F_tramp_sysm_get.tramp_sysm_file_present_spec _ sy (ac_lo F) (ac_sp F - 336) m m);
      [lia| lia| exact SEP| exact TPG| exact SYS| exact STL| exact MEMI| exact MU0| exact WM0|].
    intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m1 SC1 ST1 MI1 MU1 WM1.
    rewrite (ret_pc_even S_T_RET_PRES) by (unfold S_T_RET_PRES; cbn; lia). apply s32_s1.
    eapply (gcall _ _ F_tramp_sysm_get.tramp_sysm_file_size_spec _ sy (ac_lo F) (ac_sp F - 336) m m1);
      [lia| lia| exact SEP| exact TPG| exact SC1| exact ST1| exact MI1| exact MU1| exact WM1|].
    clear SC1 ST1 MI1 MU1 WM1. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m2 SC2 ST2 MI2 MU2 WM2.
    rewrite (ret_pc_even S_T_RET_SIZE) by (unfold S_T_RET_SIZE; cbn; lia). apply s32_s2.
    eapply (gcall _ _ F_tramp_sysm_file_digest.tramp_sysm_file_digest_spec _ sy (ac_lo F) (ac_sp F - 336) m m2);
      [lia| lia| exact SEP| exact TPG| exact SC2| exact ST2| exact MI2| exact MU2| exact WM2|].
    clear SC2 ST2 MI2 MU2 WM2. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m3 SC3 ST3 MI3 MU3 WM3.
    rewrite (ret_pc_even S_T_RET_DIG) by (unfold S_T_RET_DIG; cbn; lia). apply s32_s3.
    eapply (gcall _ _ F_tramp_sysm_get.tramp_sysm_nfds_spec _ sy (ac_lo F) (ac_sp F - 336) m m3);
      [lia| lia| exact SEP| exact TPG| exact SC3| exact ST3| exact MI3| exact MU3| exact WM3|].
    clear SC3 ST3 MI3 MU3 WM3. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m4 SC4 ST4 MI4 MU4 WM4.
    rewrite (ret_pc_even S_T_RET_NFDS) by (unfold S_T_RET_NFDS; cbn; lia). apply s32_s4.
    eapply (gcall_calls 0 ltac:(lia) _ sy (ac_lo F) (ac_sp F - 336) m m4);
      [lia| lia| exact SEP| exact TPG| exact SC4| exact ST4| exact MI4| exact MU4| exact WM4|].
    clear SC4 ST4 MI4 MU4 WM4. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m5 SC5 ST5 MI5 MU5 WM5.
    rewrite (ret_pc_even S_T_RET_C0) by (unfold S_T_RET_C0; cbn; lia). apply s32_s5.
    eapply (gcall_calls 1 ltac:(lia) _ sy (ac_lo F) (ac_sp F - 336) m m5);
      [lia| lia| exact SEP| exact TPG| exact SC5| exact ST5| exact MI5| exact MU5| exact WM5|].
    clear SC5 ST5 MI5 MU5 WM5. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m6 SC6 ST6 MI6 MU6 WM6.
    rewrite (ret_pc_even S_T_RET_C1) by (unfold S_T_RET_C1; cbn; lia). apply s32_s6.
    eapply (gcall_calls 2 ltac:(lia) _ sy (ac_lo F) (ac_sp F - 336) m m6);
      [lia| lia| exact SEP| exact TPG| exact SC6| exact ST6| exact MI6| exact MU6| exact WM6|].
    clear SC6 ST6 MI6 MU6 WM6. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m7 SC7 ST7 MI7 MU7 WM7.
    rewrite (ret_pc_even S_T_RET_C2) by (unfold S_T_RET_C2; cbn; lia). apply s32_s7.
    eapply (gcall_calls 3 ltac:(lia) _ sy (ac_lo F) (ac_sp F - 336) m m7);
      [lia| lia| exact SEP| exact TPG| exact SC7| exact ST7| exact MI7| exact MU7| exact WM7|].
    clear SC7 ST7 MI7 MU7 WM7. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m8 SC8 ST8 MI8 MU8 WM8.
    rewrite (ret_pc_even S_T_RET_C3) by (unfold S_T_RET_C3; cbn; lia). apply s32_s8.
    eapply (gcall_calls 4 ltac:(lia) _ sy (ac_lo F) (ac_sp F - 336) m m8);
      [lia| lia| exact SEP| exact TPG| exact SC8| exact ST8| exact MI8| exact MU8| exact WM8|].
    clear SC8 ST8 MI8 MU8 WM8. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m9 SC9 ST9 MI9 MU9 WM9.
    rewrite (ret_pc_even S_T_RET_C4) by (unfold S_T_RET_C4; cbn; lia). apply s32_s9.
    eapply (gcall_calls 5 ltac:(lia) _ sy (ac_lo F) (ac_sp F - 336) m m9);
      [lia| lia| exact SEP| exact TPG| exact SC9| exact ST9| exact MI9| exact MU9| exact WM9|].
    clear SC9 ST9 MI9 MU9 WM9. intros ? ? ? ? ? ? ? ? ? ? ? ? ? ? m10 SC10 ST10 MI10 MU10 WM10.
    rewrite (ret_pc_even S_T_RET_C5) by (unfold S_T_RET_C5; cbn; lia).
     
    assert (DGW : forall A n, ac_sp F - 336 <= A -> A + n <= ac_sp F -> 0 <= n -> disjoint_from (GW (ac_sp F - 336)) A n).
    { intros A n H1 H2 H3. unfold GW. cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END.
      split; [lia| split; [lia| exact I]]. }
    eapply (s32_s10 _ (ac_sp F - 336) m10 FR fc u0 u1 u2 u3); [lia| lia| | | | | exact MI10|].
    1: eapply (rw_cells_transport psegsS); [exact U0| exact MU10| exact WM10| apply DGW; cbn; lia].
    1: eapply (rw_cells_transport psegsS); [exact U1| exact MU10| exact WM10| apply DGW; cbn; lia].
    1: eapply (rw_cells_transport psegsS); [exact U2| exact MU10| exact WM10| apply DGW; cbn; lia].
    1: eapply (rw_cells_transport psegsS); [exact U3| exact MU10| exact WM10| apply DGW; cbn; lia].
    intros m11 V0 V1 V2 V3 MUs WMs MI11.
    pose proof (wmono_trans psegsS _ _ _ WM10 WMs) as WM11.
     
    set (WS := [(ac_sp F - 336, ac_sp F - 336 + 32)]).
    assert (OUTH : forall a, a < ATOP -> (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) ->
              outside (WS ++ minvc_sysS.sys_winS) a).
    { intros a H1 H2. unfold WS, minvc_sysS.sys_winS. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch (WS ++ minvc_sysS.sys_winS) m m11).
    { unfold WS, minvc_sysS.sys_winS. cbn [app].
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU10) (munch_weaken _ _ _ _ _ MUs)).
      - intros x Hx. unfold GW. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _).
        split; [lia| split; [exact X2| exact I]].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X1| exact I]. }
    assert (ERR11 : rw_cells psegsS m11 RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))]).
    { eapply (rw_cells_transport psegsS); [| exact MUs| exact WMs|].
      - eapply (rw_cells_transport psegsS); [exact ERR| exact MU10| exact WM10|].
        unfold GW. cbn [disjoint_from cells_size csize]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| exact I]].
      - cbn [disjoint_from cells_size csize]. unfold RERRNO. split; [lia| exact I]. }
    assert (STa : stk psegsS m11 (ac_lo F) (ac_sp F - 336)).
    { eapply (stk_transport_disjoint psegsS); [exact ST10| exact MUs| exact WMs|]. cbn [disjoint_from]. split; [lia| exact I]. }
    assert (STb : stk psegsS m11 (ac_sp F - 336) (ac_sp F - 336 + 32)).
    { pose proof (stk_of_rw_cells psegsS m11 _ _ (rw4 m11 _ _ _ _ _ V0 V1 V2 V3)) as X. cbn [cells_size csize Nat.add] in X.
      replace (ac_sp F - 336 + Z.of_nat 32) with (ac_sp F - 336 + 32) in X by lia. exact X. }
    assert (STc : stk psegsS m11 (ac_sp F - 336 + 32) (ac_sp F)).
    { destruct (stk_split psegsS m (ac_sp F - 336) (ac_sp F - 336 + 32) (ac_sp F) STH ltac:(lia)) as [_ X].
      eapply (stk_transport_disjoint psegsS); [| exact MUc| exact (wmono_trans psegsS _ _ _ WM10 WMs)|].
      - exact X.
      - unfold WS, minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST11 : stk psegsS m11 (ac_lo F) (ac_sp F)).
    { refine (stk_merge psegsS m11 (ac_lo F) (ac_sp F - 336) (ac_sp F) STa
                (stk_merge psegsS m11 (ac_sp F - 336) (ac_sp F - 336 + 32) (ac_sp F) STb STc ltac:(lia)) ltac:(lia)). }
    assert (SYS11 : TrampSysStmtS.sys_cells m11 sy).
    { eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsS _ m10 m11 MUs WMs)| | exact SC10].
      intros a Ha. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in Ha. split; [lia| exact I]. }
    assert (V11 : VAT psegsS m11 (ac_sp F + S_V_OFF) c).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V| exact MUc| exact WM11|].
      unfold WS, minvc_sysS.sys_winS. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LR11 : librep m11 d (pws c) LA LBL).
    { assert (ED : d_t d = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) sy) (DslZlibS.zt_errno (d_t d)))
        by (unfold sy; symmetry; apply zt_same).
      apply (LR_TSYS m m11 d d (pws c) LA LBL sy (DslZlibS.zt_errno (d_t d)) LR); try reflexivity; try exact ED; try (destruct (LR_ZTINV _ _ _ _ _ LR) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EZ); exact EZ).
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
        destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
        unfold WS, minvc_sysS.sys_winS. cbn [outside app].
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MC11 : MemInvSc librep hp F d st m11 c).
    { eapply (minvc_sysS.minvc_sysS librep hp F d d st m m11 WS c c LA LBL sy
                (DslZlibS.zt_errno (d_t d)) AOK NL); try reflexivity.
      all: first [ exact MUc | exact WM11 | exact MI11 | exact ST11 | exact SYS11 | exact ERR11 | exact V11 | exact LR11
                 | exact REL | exact WF
                 | (unfold WS, PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                 | (unfold sy; symmetry; apply zt_same) ]. }
     
    apply evt_done.
    set (pv := SysState.sysm_file_present sy). set (zv := SysState.sysm_file_size sy). set (hv := SysState.sysm_file_digest sy).
    set (nv := SysState.sysm_nfds sy).
    set (k0 := SysState.sysm_calls sy 0). set (k1 := SysState.sysm_calls sy 1). set (k2 := SysState.sysm_calls sy 2).
    set (k3 := SysState.sysm_calls sy 3). set (k4 := SysState.sysm_calls sy 4). set (k5 := SysState.sysm_calls sy 5).
    change (s"sys_stat present=" ++ sdecZ pv ++ s" size=" ++ udecZ zv ++ s" h=" ++ hex16 hv ++ s" fds=" ++ sdecZ nv
            ++ s" calls=r" ++ udecZ k0 ++ s"/w" ++ udecZ k1 ++ s"/s" ++ udecZ k2 ++ s"/o" ++ udecZ k3 ++ s"/c" ++ udecZ k4
            ++ s"/f" ++ udecZ k5 ++ [10])
      with (stat_lineS pv zv hv nv k0 k1 k2 k3 k4 k5).
    assert (OB1 : d_out_bytes d = d_out_bytes d) by reflexivity.
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    set (stw := [Z_to_bv 64 (TrampSysStmt.sx32z k2); Z_to_bv 64 (TrampSysStmt.sx32z k3); Z_to_bv 64 (TrampSysStmt.sx32z k4);
                 Z_to_bv 64 (TrampSysStmt.sx32z k5)]).
    assert (BSTW : bytes_at psegsS m11 (ac_sp F - 336) (u64s stw)).
    { change (u64s stw) with (cells_bytes [C8 (Z_to_bv 64 (TrampSysStmt.sx32z k2)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k3));
                                           C8 (Z_to_bv 64 (TrampSysStmt.sx32z k4)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k5))]).
      apply rw_cells_bytes_at. exact (rw4 m11 _ _ _ _ _ V0 V1 V2 V3). }
    assert (ASTAT : Pf_iface.args_static
                      ([Z_to_bv 64 pv; Z_to_bv 64 zv; Z_to_bv 64 hv; Z_to_bv 64 nv;
                        Z_to_bv 64 (TrampSysStmt.sx32z k0); Z_to_bv 64 (TrampSysStmt.sx32z k1)] ++ stw)
                      [PA_i pv; PA_lu zv; PA_lu hv; PA_i nv; PA_u k0; PA_u k1; PA_u k2; PA_u k3; PA_u k4; PA_u k5]).
    { unfold stw. cbn [Pf_iface.args_static app].
      split; [apply arg_i_ok; unfold pv; lia|]. split; [apply arg_lu_ok; exact SZR|].
      split; [apply arg_lu_ok; exact DGR|]. split; [apply arg_i_ok; unfold nv; lia|].
      split; [apply arg_u_ok; exact C0R|]. split; [apply arg_u_ok; exact C1R|].
      split; [apply arg_u_ok; exact C2R|]. split; [apply arg_u_ok; exact C3R|].
      split; [apply arg_u_ok; exact C4R|]. split; [apply arg_u_ok; exact C5R| exact I]. }
    eapply implMD_bind.
    { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d st m11 c FMT_statS
                (stat_lineS pv zv hv nv k0 k1 k2 k3 k4 k5)
                [PA_i pv; PA_lu zv; PA_lu hv; PA_i nv; PA_u k0; PA_u k1; PA_u k2; PA_u k3; PA_u k4; PA_u k5] S_FMT_STAT stw []);
        first [ exact AOK| exact MC11| exact FRM| exact SPD16| exact BSTW| exact ASTAT | (apply rw_cells_nilG; lia)
              | (apply line_statS; lia)
              | (apply stat_lineS_len; lia) | apply stat_lineS_bytes
              | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
              | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
              | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
              | (unfold stw, zlength; cbn [length Z.of_nat]; unfold S_V_OFF; lia)
              | lia
              | (match goal with |- ?G => idtac "S32_NOTE_LEFT" G end; fail 1) ]. }
    cbv beta. intros [] d6 st6 ms6 PO6.
    destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & mN & -> & FRM6 & Ed6
                     & MC6 & FC6 & PR6 & MU6 & WM6).
    cbn [snd] in Ed6, MC6. subst d6.
    apply implMD_ret.
    rewrite (ret_pc_even S_T_RET_NOTE) by (unfold S_T_RET_NOTE; cbn; lia).
    eapply (s32_s11 _ mN FR6 fc6).
    apply evt_done.
     
    pose proof (stat_lineS_len pv zv hv nv k0 k1 k2 k3 k4 k5 ltac:(unfold pv; lia) SZR ltac:(unfold nv; lia)
                  C0R C1R C2R C3R C4R C5R) as LL.
    assert (SV11 : rw_cells psegsS m11 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_transport psegsS); [exact SV| exact MUc| exact WM11|].
      unfold WS, minvc_sysS.sys_winS. cbn [disjoint_from app]. rewrite cells_size_map_C8G, LSV.
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_SAVES_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (SV6 : rw_cells psegsS mN (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
    { eapply (rw_cells_presSG F (winVS F)); [exact SV11| exact PR6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
      intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
    assert (UHI11 : rw_cells psegsS m11 (ac_sp F - 336 + 32) [Cells.CB 200 l1]).
    { eapply (rw_cells_transport psegsS); [exact UHI| exact MUc| exact WM11|].
      unfold WS, minvc_sysS.sys_winS. cbn [disjoint_from app cells_size csize].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LOW6 : rw_cells psegsS mN (ac_sp F - 336)
                     [C8 (Z_to_bv 64 (TrampSysStmt.sx32z k2)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k3));
                      C8 (Z_to_bv 64 (TrampSysStmt.sx32z k4)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k5)); Cells.CB 200 l1]).
    { eapply (rw_cells_presSG F (winVS F)); [| exact PR6| unfold S_DS_FRAME; lia|].
      - change [C8 (Z_to_bv 64 (TrampSysStmt.sx32z k2)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k3));
                C8 (Z_to_bv 64 (TrampSysStmt.sx32z k4)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k5)); Cells.CB 200 l1]
          with ([C8 (Z_to_bv 64 (TrampSysStmt.sx32z k2)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k3));
                 C8 (Z_to_bv 64 (TrampSysStmt.sx32z k4)); C8 (Z_to_bv 64 (TrampSysStmt.sx32z k5))] ++ [Cells.CB 200 l1]).
        apply (proj2 (rw_cells_app psegsS _ _ _ _)). split; [exact (rw4 m11 _ _ _ _ _ V0 V1 V2 V3)|].
        cbn [cells_size csize Nat.add]. replace (ac_sp F - 336 + Z.of_nat 32) with (ac_sp F - 336 + 32) by lia. exact UHI11.
      - intros q Hq X. cbn [cells_size csize Nat.add] in Hq. unfold winVS, S_V_OFF in *. lia. }
    assert (LOC6 : exists loc', rw_cells psegsS mN (ac_sp F - 336) [Cells.CB 232 loc']).
    { pose proof (rw_cells_merge psegsS mN (ac_sp F - 336) [] _ [] (ltac:(rewrite app_nil_r; exact LOW6))) as X.
      cbn [app cells_size csize Nat.add] in X. eexists. exact X. }
    destruct LOC6 as (loc' & LOC6).
    assert (PR011 : presS F (winArmS F) m m11).
    { apply (presS_of_munch_out32 F _ _ m m11 MUc WM11). intros a Ha HC.
      unfold WS, minvc_sysS.sys_winS. cbn [app].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_FRAME in *.
        split; [| split; [lia| split; [lia| exact I]]].
        destruct (Z_lt_le_dec a (ac_sp F - 336 + 32)) as [LT|GE]; [| lia].
        exfalso. apply H2. right. unfold winDS, S_DS_FRAME, S_DS_SAVES_OFF. lia.
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; lia.
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [unfold S_DS_FRAME; lia|]. split.
        + intros X. apply H2. unfold plib_wS. left.
          unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
        + split; [| exact I]. intros X. apply H2. unfold plib_wS. right; left. unfold ralloc_static. right; left. exact X. }
    assert (PRA6 : presS F (winArmS F) m mN).
    { eapply PA_fr_lib.presS_trans; [exact PR011|]. eapply presS_monoG; [exact PR6| intros q X; left; exact X]. }
    assert (MF6 : mf (0 + 1) d (note_siteGS.vnote_d_S true (stat_lineS pv zv hv nv k0 k1 k2 k3 k4 k5) d)).
    { eapply mf_trans; [exact (mf_refl0 d PC0)| apply PA_model.vnote_d_mf; [lia| exact PC0]| lia| lia]. }
    unfold arm_postS.
    do 31 eexists. split; [reflexivity|].
    split; [exact FRM6|]. split; [unfold DSL_OK; lia|].
    split; [eexists; exact MC6|].
    split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
    eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem S_A32_proof : S_A32.S_A32_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A32.S_A32_stmt.
    exact (ArmBudS.arm_stmtSxB_of0 zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 32%N
             stat_S_core BK32S BKK32S).
  Qed.
End Arm32S.
