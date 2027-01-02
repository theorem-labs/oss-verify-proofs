(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS SysState.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP TrampSysStmtSU LawTsysSU ExitKitUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require TrampSysStmt GzLocaleP GzCloseS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require towrite_proof_r2 towrite_proof_r2_proof u8_pre_ofA_r2 u8_pre_ofA_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model P_vnote minvc_sysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require kill_stmtSU hput_siteSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require LR_FILE_FD_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A33_walk.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A33.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require Import note_siteGSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

Lemma SU33_ENTRY_arm : SU33_ENTRY = SU_ARM_ENTRY 33.
Proof. vm_compute. reflexivity. Qed.
Lemma SU33_EXIT_depi : SU33_EXIT = SU_DEPI.
Proof. reflexivity. Qed.
Lemma RERRNO_tp33 : RATP + -164 = RERRNO.
Proof. unfold RATP, RERRNO. lia. Qed.
Lemma errno_addr_tp33 : errno_addr (Z_to_bv 64 RATP) = RERRNO.
Proof. vm_compute. reflexivity. Qed.

 
Definition FMT_fdopenSU : list Z := str "fd_open acc=%u flags=%02x fd=%d err=%d" ++ [10; 0].
Definition fdopen_lineSU (acc : N) (fb r err : Z) : list Z :=
  s"fd_open acc=" ++ udecN acc ++ s" flags=" ++ hex_aux 2 fb [] ++ s" fd=" ++ sdecZ r ++ s" err=" ++ sdecZ err ++ [10].

 
Lemma hex2_facts33 : forall fb, 0 <= fb < 64 ->
  hex_aux 2 fb [] = DslZlib.hex2 fb /\ length (hex_aux 2 fb []) = 2%nat /\ Forall (fun c => 0 <= c < 256) (hex_aux 2 fb []).
Proof.
  intros fb R.
  assert (H : forallb (fun b => (if list_eq_dec Z.eq_dec (hex_aux 2 b []) (DslZlib.hex2 b) then true else false)
                                && Nat.eqb (length (hex_aux 2 b [])) 2
                                && forallb (fun c => (0 <=? c) && (c <? 256)) (hex_aux 2 b [])) (map Z.of_nat (seq 0 64)) = true)
    by (vm_compute; reflexivity).
  rewrite forallb_forall in H.
  specialize (H fb ltac:(apply in_map_iff; exists (Z.to_nat fb); split; [lia| apply in_seq; lia])).
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  destruct (list_eq_dec Z.eq_dec (hex_aux 2 fb []) (DslZlib.hex2 fb)) as [E|]; [|discriminate H1].
  apply Nat.eqb_eq in H2. split; [exact E| split; [exact H2|]].
  apply Forall_forall. intros c Hc. rewrite forallb_forall in H3. specialize (H3 c Hc).
  apply andb_true_iff in H3 as [A B]. apply Z.leb_le in A. apply Z.ltb_lt in B. lia.
Qed.

 
Lemma x2_concat33 : forall fb, 0 <= fb < 64 ->
  concat (if 2 <=? zlength (hex_digits 32 fb) + (if fb =? 0 then 1 else 0) then []
          else [zrepeat 48 (2 - (zlength (hex_digits 32 fb) + (if fb =? 0 then 1 else 0)))])
  ++ concat (if fb =? 0 then [[48]] else []) ++ hex_digits 32 fb = DslZlib.hex2 fb.
Proof.
  intros fb R.
  assert (H : forallb (fun b => if list_eq_dec Z.eq_dec
      (concat (if 2 <=? zlength (hex_digits 32 b) + (if b =? 0 then 1 else 0) then []
               else [zrepeat 48 (2 - (zlength (hex_digits 32 b) + (if b =? 0 then 1 else 0)))])
       ++ concat (if b =? 0 then [[48]] else []) ++ hex_digits 32 b) (DslZlib.hex2 b) then true else false)
      (map Z.of_nat (seq 0 64)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H fb ltac:(apply in_map_iff; exists (Z.to_nat fb); split; [lia| apply in_seq; lia])).
  match type of H with (if ?c then _ else _) = _ => destruct c as [E|]; [exact E| discriminate H] end.
Qed.

Lemma line_fdopenSU : forall (acc : N) fb r err, Z.of_N acc < 3 -> 0 <= fb < 64 -> -2^31 <= r < 2^31 -> -2^31 <= err < 2^31 ->
  renders FMT_fdopenSU [PA_u (Z.of_N acc); PA_u fb; PA_i r; PA_i err] (fdopen_lineSU acc fb r err).
Proof.
  intros acc fb r err A B R E. unfold FMT_fdopenSU, fdopen_lineSU.
  rewrite (proj1 (hex2_facts33 fb B)). pp_zline.
  all: rewrite x2_concat33 by lia; reflexivity.
Qed.

Lemma udigits_aux_length33 : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length33 : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length33 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length33 : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof. intros v. unfold sdecZ. pose proof (udecZ_length33 (- v)). pose proof (udecZ_length33 v). destruct (v <? 0); cbn [length]; lia. Qed.

Lemma fdopen_lineSU_len : forall acc fb r err, 0 <= fb < 64 -> 1 <= zlength (fdopen_lineSU acc fb r err) <= 239.
Proof.
  intros acc fb r err B. unfold fdopen_lineSU, zlength, udecN. cbv delta [DslBytes.byte].
  pose proof (udecZ_length33 (Z.of_N acc)) as L1. pose proof (proj1 (proj2 (hex2_facts33 fb B))) as L2.
  pose proof (sdecZ_length33 r) as L3. pose proof (sdecZ_length33 err) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (Z.of_N acc)). generalize dependent (hex_aux 2 fb []).
  generalize dependent (sdecZ r). generalize dependent (sdecZ err). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma fdopen_lineSU_bytes : forall acc fb r err, 0 <= fb < 64 -> Forall (fun ch => 0 <= ch < 256) (fdopen_lineSU acc fb r err).
Proof.
  intros acc fb r err B. unfold fdopen_lineSU, udecN.
  pose proof (proj2 (proj2 (hex2_facts33 fb B))) as HB.
  repeat first [ exact HB | apply bytes_ok_sdecZ| apply bytes_ok_udecZ| apply bytes_ok_s| apply bytes_ok_nil| apply bytes_ok_app
               | apply bytes_ok_cons; [lia|]].
Qed.

 
Lemma first_free_range33 : forall l i j, SysState.first_free l i = Some j -> i <= j < i + Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; intros i j H; cbn in H; [discriminate H|].
  destruct (SysState.d_used x =? 0); [injection H as <-; cbn [length]; lia|].
  apply IH in H. cbn [length]. lia.
Qed.
Lemma open_commit_r33 : forall s fl, fst (SysState.open_commit s fl) = -1 \/
  SysState.FD_BASE <= fst (SysState.open_commit s fl) < SysState.FD_BASE + SysState.NFD.
Proof.
  intros s fl. unfold SysState.open_commit. cbv zeta.
  match goal with |- context [SysState.first_free (firstn ?n (SysState.s_fds ?s')) 0] =>
    destruct (SysState.first_free (firstn n (SysState.s_fds s')) 0) eqn:FF end; cbn [fst]; [right| left; reflexivity].
  apply first_free_range33 in FF. rewrite length_firstn in FF. unfold SysState.FD_BASE, SysState.NFD in *. lia.
Qed.
Lemma open_check_range33 : forall s fl, 0 <= SysState.open_check s fl < 256.
Proof.
  intros s fl. unfold SysState.open_check, SysState.EINVAL, SysState.EMFILE, SysState.ENOENT, SysState.EEXIST.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; lia.
Qed.
Lemma sysm_open_r33 : forall s fl r e' s', SysState.sysm_open s 0 fl = (r, e', s') ->
  (r = -1 \/ SysState.FD_BASE <= r < SysState.FD_BASE + SysState.NFD) /\ 0 <= e' < 256 /\ (0 <= r -> e' = 0).
Proof.
  intros s fl r e' s' H. unfold SysState.sysm_open in H. pose proof (open_check_range33 s fl) as OC.
  destruct (negb (SysState.open_check s fl =? 0)).
  - injection H as <- <- <-. split; [left; reflexivity| split; [exact OC| lia]].
  - pose proof (open_commit_r33 s fl) as R. destruct (SysState.open_commit s fl) as [fd s1].
    injection H as <- <- <-. cbn [fst] in R. split; [exact R| split; [lia| reflexivity]].
Qed.

 
Lemma flags_range33 : forall acc fb, 0 <= acc < 3 -> 0 <= fb < 64 -> 0 <= SysArmsS.fd_open_flags acc fb < 2^31.
Proof.
  intros acc fb A B.
  assert (H : forallb (fun a => forallb (fun f => (0 <=? SysArmsS.fd_open_flags a f) && (SysArmsS.fd_open_flags a f <? 2^31))
                                         (map Z.of_nat (seq 0 64))) (map Z.of_nat (seq 0 3)) = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. specialize (H acc ltac:(apply in_map_iff; exists (Z.to_nat acc); split; [lia| apply in_seq; lia])).
  rewrite forallb_forall in H. specialize (H fb ltac:(apply in_map_iff; exists (Z.to_nat fb); split; [lia| apply in_seq; lia])).
  apply andb_true_iff in H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma land63_range33 : forall b, 0 <= b -> 0 <= Z.land b 63 < 64.
Proof. intros b H. change 63 with (Z.ones 6). rewrite Z.land_ones by lia. change (2^6) with 64. apply Z.mod_pos_bound. lia. Qed.



Lemma sys_cells_store33 : forall m m' lo hi (z : SysState.sysS), TrampSysStmtSU.sys_cells m z -> munch [(lo, hi)] m m' ->
  wmono psegsUS m m' ->
  (hi <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent \/ TrampSysStmt.SYS_END AddrUS.d_fabsent <= lo) -> TrampSysStmtSU.sys_cells m' z.
Proof.
  intros m m' lo hi z SC MU WM GT.
  unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
  pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM| cbn; split; [lia| exact I]].
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
    replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity. lia.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
    replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity). lia.
  - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. cbn [disjoint_from]. split; [| exact I].
    replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity. lia.
  - exact WF.
Qed.

 
Definition chb_m (d : DS) : Z := if d_fe d <=? d_pc d then 0 else znth (d_prog d) (d_pc d).
Definition chd_m (d : DS) : DS := if d_fe d <=? d_pc d then d else sd_pc d (d_pc d + 1).

Lemma sd_pc_same33 : forall (d : DS), sd_pc d (d_pc d) = d.
Proof. intros d. destruct d. reflexivity. Qed.
Lemma vm_rel_sd_pc33 : forall hp PAY CFG (d : DS) c x, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_pc d x) (set_pc c x).
Proof. intros hp PAY CFG d c x R. destruct d. unfold vm_rel in *. cbn in *. tauto. Qed.
Lemma vm_wf_sd_pc33 : forall (d : DS) x, vm_wf d -> d_op_off d <= x <= d_fe d -> vm_wf (sd_pc d x).
Proof. intros d x W R. destruct d. destruct W. constructor; cbn in *; try assumption; lia. Qed.
Lemma chb_m_range33 : forall d, vm_wf d -> 0 <= chb_m d < 256.
Proof.
  intros d WF. pose proof (vw_prog _ WF) as WP. unfold chb_m. destruct (d_fe d <=? d_pc d); [lia|].
  unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
  destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) eqn:EN.
  - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (Forall_forall _ _) WP _ (nth_error_In _ _ EN)).
  - rewrite nth_overflow by (apply nth_error_None; exact EN). lia.
Qed.
Lemma u8_val_model33 : forall (d : DS) c, mv_pc c = d_pc d -> mv_frame_end c = d_fe d ->
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> u8_val c (to_bytes (d_prog d)) = chb_m d.
Proof.
  intros d c E1 E2 FB PC. unfold u8_val, chb_m. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; assumption.
Qed.
Lemma vm_rel_chd33 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (chd_m d) (set_pc c (u8_pc c)).
Proof.
  intros hp PAY CFG d c R. pose proof R as (E1 & E2 & E3 & E4 & E5 & _). unfold chd_m, u8_pc. rewrite E3, E5.
  destruct (Z.leb_spec (d_fe d) (d_pc d)); destruct (Z.ltb_spec (d_pc d) (d_fe d)); try lia.
  - pose proof (vm_rel_sd_pc33 hp PAY CFG d c (d_pc d) R) as R'. rewrite sd_pc_same33 in R'. exact R'.
  - apply vm_rel_sd_pc33. exact R.
Qed.
Lemma vm_wf_chd33 : forall (d : DS), vm_wf d -> vm_wf (chd_m d).
Proof.
  intros d WF. pose proof (vw_cur _ WF) as CUR. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [exact WF|].
  apply vm_wf_sd_pc33; [exact WF| lia].
Qed.
Lemma chd_fields33 : forall (d : DS), d_arena (chd_m d) = d_arena d /\ d_h (chd_m d) = d_h d /\ d_t (chd_m d) = d_t d
  /\ d_blocks (chd_m d) = d_blocks d /\ d_prog (chd_m d) = d_prog d /\ d_cfg (chd_m d) = d_cfg d
  /\ d_sched32 (chd_m d) = d_sched32 d /\ d_alloc_n (chd_m d) = d_alloc_n d /\ d_steps (chd_m d) = d_steps d
  /\ d_out_bytes (chd_m d) = d_out_bytes d /\ d_fe (chd_m d) = d_fe d /\ d_op_off (chd_m d) = d_op_off d.
Proof. intros d. unfold chd_m. destruct (d_fe d <=? d_pc d); [repeat split| destruct d; repeat split]. Qed.
Lemma mf_sd_pc33 : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.
Lemma mf_chd33 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (chd_m d).
Proof.
  intros d H. unfold chd_m. destruct (Z.leb_spec (d_fe d) (d_pc d)); [apply mf_refl; lia| apply mf_sd_pc33; lia].
Qed.
Lemma choice_val33 : forall b (n : N), 0 <= b -> Z.of_N (Z.to_N b mod n) = b mod Z.of_N n.
Proof. intros b n H. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

 
Lemma dinv_chd33 : forall (d : DS), dinv d -> dinv (chd_m d).
Proof.
  intros d DI. pose proof (vm_wf_chd33 d (di_wf _ DI)) as W. unfold chd_m in *.
  destruct (d_fe d <=? d_pc d); [exact DI|].
  destruct DI as [W0 L A H B I]. destruct d. constructor; cbn in *; assumption.
Qed.
Lemma vm_rel_t33 : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_t d t) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_t33 : forall (d : DS) t, vm_wf d -> vm_wf (sd_t d t).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma dinv_t33 : forall (d : DS) t, dinv d -> dinv (sd_t d t).
Proof. intros d t DI. pose proof (vm_wf_t33 d t (di_wf _ DI)) as W. destruct DI as [W0 L A H B I]. destruct d. constructor; cbn in *; assumption. Qed.
Lemma mf_t33 : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_t d t).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.

 
Lemma u8DS_mf33 : forall (d : DS), d_pc d <= d_fe d -> mf 0 d (snd (u8DS d)).
Proof.
  intros d LE. unfold u8DS. destruct (d_fe d <=? d_pc d) eqn:E; cbn [snd].
  - apply mf_refl; lia.
  - apply Z.leb_gt in E. destruct d; cbn in *. constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma kill_gz_mf33 : forall (X dk : DS), kill_frame_gz X dk -> d_pc X <= d_fe X -> mf GZCLOSE_TICKS_S X dk.
Proof.
  intros X dk [E _ T] LE. rewrite E. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpec.GZCLOSE_TICKS_S, GzCloseM.GZCLOSE_TICKS_S in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.
Lemma sd_h_mf33 : forall k (d dd : DS) h, mf k d dd -> mf k d (sd_h dd h).
Proof. intros k d dd h M. destruct M. destruct dd. constructor; cbn in *; assumption. Qed.
Lemma cs_mapC8_33 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Ltac tls_apart33 R :=
  lazymatch type of R with
  | ?lo <= ?x < ?hi =>
      let E := fresh "E" in
      assert (E : orb (Z.leb hi (RATP - 48)) (Z.leb (RATP - 40) lo) = true) by (vm_compute; reflexivity);
      apply orb_true_iff in E; destruct E as [E|E]; apply Z.leb_le in E; lia
  end.

Section Pres33.
  Context {rc : runConstT}.
   
  Lemma presSU_of_munch_out33 : forall F (Wn : Z -> Prop) W (m m' : mem), munch W m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F Wn a -> outside W a) -> presSU F Wn m m'.
  Proof using.
    intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
  Qed.
  Lemma presSU_mono33 : forall F (W W' : Z -> Prop) m m', (forall a, W a -> W' a) -> presSU F W m m' -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' HW P a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|[H|H]]; [left; split; [exact H1| intros X; apply H2, HW, X]| right; left; exact H| right; right; exact H].
  Qed.
   
  Lemma loc_presSU33 : forall F (m m' : mem), ExitKitUS.exit_kitSU m -> presSU F (winArmSU F) m m' ->
    GzLocaleP.LOCALE_OK psegsUS m' (Z_to_bv 64 RATP).
  Proof using.
    intros F m m' (_ & _ & LO) PR.
    apply (ExitKitUS.LOCALE_OK_magreeSU (pclientSU F (winArmSU F)) m m'); [exact PR| | exact LO].
    intros a Ha. unfold ExitKitUS.locale_tlsSU in Ha. right; right. split.
    - assert (E : andb (Z.leb PRELRO_LO (RATP - 48)) (Z.leb (RATP - 40) GLOBALS_TOP) = true) by (vm_compute; reflexivity).
      apply andb_true_iff in E. destruct E as [E1 E2]. apply Z.leb_le in E1. apply Z.leb_le in E2. lia.
    - unfold plib_wSU. intros [R|[R|[R|R]]]; [tls_apart33 R| | tls_apart33 R| tls_apart33 R].
      unfold RMalloc_iface.ralloc_static in R. destruct R as [R|[R|[R|R]]]; tls_apart33 R.
  Qed.
End Pres33.

Section Arm33SU.
  Context {rc : runConstT}.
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
   
  Variable GZCLOSE_STACK_SU : Z.
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_BYTES : LR_BYTES_lawSU librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawSU librep.
  Hypothesis LR_TSYS : LawTsysSU.LR_TSYS_lawSU librep.
  Hypothesis OPEN : TrampSysStmtSU.tramp_sysm_openSU_stmt.
  Hypothesis NOTE : note_siteGSU_stmt.
  Hypothesis HPUT_SU : hput_siteSU.hput_siteSU_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis FILE_FD : LR_FILE_FD_lawSU.LR_FILE_FD_lawSU KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp GZCLOSE_STACK_SU.
  Hypothesis GZS_LE : 0 <= GZCLOSE_STACK_SU <= GzCloseS.GZCLOSE_STACK_S.
  Hypothesis Z33S : zstepS 33%N = SysArmsS.op_fd_open raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK33S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 33%N.
  Hypothesis BKK33S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 33%N.

   
  Lemma hput_depth33 : hput_siteSU.HPUT_DEPTH_SU GZCLOSE_STACK_SU <= 20592.
  Proof using GZS_LE.
    pose proof GZS_LE as G. unfold GzCloseS.GZCLOSE_STACK_S in G. unfold hput_siteSU.HPUT_DEPTH_SU.
    assert (CK : (kill_stmtSU.KILL_STACK_SU <=? 20480) = true) by (vm_compute; reflexivity). apply Z.leb_le in CK. lia.
  Qed.

   
  Lemma presSU_V_of_munch33 : forall F st L (Wl : list (Z * Z)) (m m' : mem),
    RHEAP st (ac_lb F ++ L) m -> ATOP <= ac_sp F - SU_DS_FRAME ->
    munch Wl m m' -> wmono psegsUS m m' -> Forall (fun iv : Z * Z => forall a, fst iv <= a < snd iv -> winVSU F a) Wl ->
    presSU F (winVSU F) m m'.
  Proof using.
    intros F st L Wl m m' HP SPA MU WM FW a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X]. apply MU. rewrite wa_unsigned by lia.
    assert (OUT : forall x, ~ winVSU F x -> outside Wl x).
    { intros x Hx. clear MU. induction Wl as [|[l h] W IH]; cbn; [exact I|]. inversion FW as [|iv W' F1 F2]; subst. cbn in F1.
      split; [| apply IH; exact F2]. intros R. apply Hx. apply F1. exact R. }
    apply OUT. unfold pclientSU, winVSU, PRELRO_LO, GLOBALS_TOP, SU_V_OFF, SU_DS_FRAME in *.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; [exact H2| |].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (_ & _ & _ & R4 & _). lia.
    - lia.
  Qed.

   
  Lemma u8_stepSU33 : forall {B : Type} (k : Z -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
      (F : actxSU) (d : DS) st (m : mem) c (Q : B * DS -> PState -> machine_state -> Prop) (sp : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    (forall (m' : mem) (y11 y12 y13 : word),
       MemInvSUc librep hp F (chd_m d) st m' (set_pc c (u8_pc c)) ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m m' -> wmono psegsUS m m' ->
       presSU F (winVSU F) m m' -> 0 <= chb_m d < 256 -> mf 0 d (chd_m d) ->
       implM psegsUS (k (chb_m d) (chd_m d)) st Q
         (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (chb_m d)) y11 y12 y13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD dsl_u8 k d) st Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_DSL_U8) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM.
    intros B k F d st m c Q sp x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC K.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_prog _ WF) as WP. pose proof (vw_cur _ WF) as CUR.
    pose proof (chb_m_range33 d WF) as B0R.
    match goal with |- implM _ _ _ _ ?ms0 => set (MS0 := ms0) end.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (chb_m d, chd_m d) /\ s' = st /\ ms' = MS0).
    { unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
      unfold chb_m, chd_m. destruct (d_fe d <=? d_pc d); reflexivity. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    destruct (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3)
      as (WFC & UPRE & PAY0 & PAYT).
    apply PA_fr_lib.implM_prefix'. unfold MS0, wz, U_DSL_U8.
    eapply evt_mono.
    { apply (dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact UPRE]. }
    intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & U8R).
    rewrite (u8_val_model33 d c E3 E5 WP ltac:(lia)).
    pose proof (chd_fields33 d) as (FA & FH & FT & FB & FP & FC & FS & FN & FST & FO & FFE & FOO).
    assert (WBW : PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    apply K.
    - eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (chd_m d) st m m' _ c (set_pc c (u8_pc c)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply vm_rel_chd33; exact REL) | (apply vm_wf_chd33; exact WF)
              | reflexivity | assumption | (apply Z.eq_le_incl; assumption) | apply Z.le_refl | lia | idtac ].
      eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU| exact WM|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| unfold SU_V_OFF; lia].
    - exact MU.
    - exact WM.
    - eapply presSU_V_of_munch33; [exact HP| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn. intros q Hq. unfold winVSU, SU_V_OFF in *. lia.
    - exact B0R.
    - apply mf_chd33. lia.
  Qed.

  

  Lemma choice_stepSU33 : forall (n : N) {B : Type} (k : N -> MD PState bptr DslZlibS.zt DslZlibS.zobj B)
      (F : actxSU) (d : DS) st (m : mem) c (Q : B * DS -> PState -> machine_state -> Prop) (sp : Z)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    suactx_ok F -> MemInvSUc librep hp F d st m c ->
    (forall (m' : mem) (y11 y12 y13 : word),
       MemInvSUc librep hp F (chd_m d) st m' (set_pc c (u8_pc c)) ->
       munch [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] m m' -> wmono psegsUS m m' ->
       presSU F (winVSU F) m m' -> 0 <= chb_m d < 256 -> mf 0 d (chd_m d) ->
       implM psegsUS (k (if (n =? 0)%N then 0%N else (Z.to_N (chb_m d) mod n)%N) (chd_m d)) st Q
         (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (chb_m d)) y11 y12 y13 x14 x15 x16 x17
                  x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (ret_pc x1) fc None m' (seg_rom psegsUS))) ->
    implM psegsUS (bindD (dsl_choice n) k d) st Q
      (MS (mkR x1 (wz sp) x3 x4 x5 x6 x7 x8 x9 (wz (ac_sp F + SU_V_OFF)) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31) FR (wz U_DSL_U8) fc None m (seg_rom psegsUS)).
  Proof using LR_FRAME LR_VM.
    intros n B k F d st m c Q sp x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 FR fc AOK MC K.
    pose proof MC as (LA & LBL & V & REL & WF & CH & SCR & HP & CB & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR
                      & SYS & SB & MEMI & ST & AUX & G23).
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & _).
    pose proof (vw_prog _ WF) as WP. pose proof (vw_cur _ WF) as CUR.
    pose proof (chb_m_range33 d WF) as B0R.
    match goal with |- implM _ _ _ _ ?ms0 => set (MS0 := ms0) end.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((if (n =? 0)%N then 0%N else (Z.to_N (chb_m d) mod n)%N), chd_m d)
                                                  /\ s' = st /\ ms' = MS0).
    { unfold dsl_choice.
      eapply implMD_bind with (Q1 := fun r s' ms' => r = (chb_m d, chd_m d) /\ s' = st /\ ms' = MS0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold chb_m, chd_m. destruct (d_fe d <=? d_pc d); reflexivity.
      - intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros a d' s' ms' (EA & -> & ->). injection EA as -> ->.
    destruct (u8_pre_ofA_r2_proof.u8_pre_ofA_r2_proof hp F d st m c LA LBL AOK V REL WF CH HP IB1 IB2 IB3)
      as (WFC & UPRE & PAY0 & PAYT).
    apply PA_fr_lib.implM_prefix'. unfold MS0, wz, U_DSL_U8.
    eapply evt_mono.
    { apply (dsl_u8_spec (ac_sp F + SU_V_OFF) c (to_bytes (d_prog d)) m FR fc x1 (Z_to_bv 64 sp) x3 x4 x5 x6 x7 x8 x9
               x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31);
        [exact V| (unfold u8ro; rewrite E1; exact PAY)| exact MEMI| exact UPRE]. }
    intros ms' (y11 & y12 & y13 & m' & -> & MU & WM & MI' & V' & U8R).
    rewrite (u8_val_model33 d c E3 E5 WP ltac:(lia)).
    pose proof (chd_fields33 d) as (FA & FH & FT & FB & FP & FC & FS & FN & FST & FO & FFE & FOO).
    assert (WBW : PA_fr_lib.wbelow [(ac_sp F + SU_V_OFF + 16, ac_sp F + SU_V_OFF + 24)] (ac_lo F) (ac_sp F + SU_V_OFF + 648)).
    { unfold PA_fr_lib.wbelow. repeat constructor; cbn; unfold ARM_STACK_SU, SU_DS_FRAME, SU_V_OFF in *; lia. }
    apply K.
    - eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d (chd_m d) st m m' _ c (set_pc c (u8_pc c)));
        first [ exact AOK| exact MC| exact MU| exact WM| exact WBW| exact MI'| exact V'
              | (apply vm_rel_chd33; exact REL) | (apply vm_wf_chd33; exact WF)
              | reflexivity | assumption | (apply Z.eq_le_incl; assumption) | apply Z.le_refl | lia | idtac ].
      eapply (stk_transport_disjoint psegsUS); [exact ST| exact MU| exact WM|].
      eapply (PA_fr_lib.wbelow_disjoint _ (ac_sp F + SU_V_OFF + 16) (ac_sp F + SU_V_OFF + 24));
        [unfold PA_fr_lib.wbelow; repeat constructor; cbn; lia| unfold SU_V_OFF; lia].
    - exact MU.
    - exact WM.
    - eapply presSU_V_of_munch33; [exact HP| unfold ARM_STACK_SU, SU_DS_FRAME in *; lia| exact MU| exact WM|].
      apply Forall_cons; [| apply Forall_nil]. cbn. intros q Hq. unfold winVSU, SU_V_OFF in *. lia.
    - exact B0R.
    - apply mf_chd33. lia.
  Qed.

   
  Theorem su33_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 33%N.
  Proof using FILE_FD GZS_LE HPUT_SU LR_BYTES LR_FRAME LR_KINDS LR_TSYS LR_VM LR_ZSTRM NOTE OPEN Z33S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FC FSZ GR XK.
    pose proof AOK as (A16 & ALO & ALS & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    set (SPD := ac_sp F - SU_DS_FRAME) in *.
    assert (ESPD0 : SPD + SU_DS_FRAME = ac_sp F) by (subst SPD; lia).
    assert (ESPD : SPD + 352 = ac_sp F) by exact ESPD0.
    assert (ALS' : ac_lo F + 65536 <= SPD) by exact ALS.
    pose proof hput_depth33 as HD.
     
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((33 =? 27)%N) with false. change ((28 <=? 33)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    first [ rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia))))    
          | rewrite (proj2 (Z.ltb_ge _ _) (FSZ ltac:(lia))) ].
    rewrite Z33S. unfold SysArmsS.op_fd_open.
    rewrite <- SU33_ENTRY_arm. unfold wz in *.
    assert (ND : (SU_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (SPD16 : SPD mod 16 = 0) by (unfold SPD, SU_DS_FRAME; clear - A16; rewrite Zminus_mod, A16; reflexivity).
    set (frame := CB 248 loc :: map C8 sv).
    assert (FRM : rw_cells psegsUS m SPD frame).
    { subst frame. change (CB 248 loc :: map C8 sv) with ([CB 248 loc] ++ map C8 sv).
      apply (proj2 (rw_cells_app psegsUS _ _ [_] _)). split; [exact LOC|]. exact SV. }
    assert (FRS : Z.of_nat (cells_size frame) = SU_DS_FRAME).
    { subst frame. cbn [cells_size csize]. rewrite cs_mapC8_33, LSV. reflexivity. }
    assert (SPDR : bv_unsigned (Z_to_bv 64 SPD) = SPD) by (apply unsigned_lit; unfold SU_TR_FRAME in AAB; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
     
    apply PA_fr_lib.implM_prefix'. apply su33_s0. apply evt_done.
    eapply (choice_stepSU33 3%N _ F d st m c _ SPD); [exact AOK| exact MC|].
    intros m1 y11 y12 y13 MC1 MU1 WM1 PR1 B1R MF1. cbv beta.
    rewrite (ret_pc_even SU33_RET_U8A) by (unfold SU33_RET_U8A; cbn; lia).
    change ((3 =? 0)%N) with false. cbv iota.
    set (d1 := chd_m d) in *. set (c1 := set_pc c (u8_pc c)) in *.
     
    apply PA_fr_lib.implM_prefix'. apply su33_s1. apply evt_done.
    eapply (u8_stepSU33 _ F d1 st m1 c1 _ SPD); [exact AOK| exact MC1|].
    intros m2 z11 z12 z13 MC2 MU2 WM2 PR2 B2R MF2. cbv beta.
    rewrite (ret_pc_even SU33_RET_U8B) by (unfold SU33_RET_U8B; cbn; lia).
    set (d2 := chd_m d1) in *. set (c2 := set_pc c1 (u8_pc c1)) in *.
    set (b1 := chb_m d) in *. set (b2 := chb_m d1) in *.
    set (acc := (Z.to_N b1 mod 3)%N).
    assert (ACC : Z.of_N acc = b1 mod 3) by (apply choice_val33; lia).
    assert (ACR : 0 <= Z.of_N acc < 3) by (rewrite ACC; apply Z.mod_pos_bound; lia).
    pose proof (land63_range33 b2 ltac:(lia)) as FBR.
    pose proof (flags_range33 (Z.of_N acc) (Z.land b2 63) ACR FBR) as FLR.
    pose proof (chd_fields33 d) as (FA1 & FH1 & FT1 & FB1 & FP1 & FC1 & FS1 & FN1 & FST1 & FO1 & FFE1 & FOO1).
    pose proof (chd_fields33 d1) as (FA2 & FH2 & FT2 & FB2 & FP2 & FC2 & FS2 & FN2 & FST2 & FO2 & FFE2 & FOO2).
    fold d1 in FA1, FH1, FT1, FB1, FP1, FC1, FS1, FN1, FST1, FO1, FFE1, FOO1.
    fold d2 in FA2, FH2, FT2, FB2, FP2, FC2, FS2, FN2, FST2, FO2, FFE2, FOO2.
     
    cbv zeta.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    destruct (SysState.sysm_open (DslZlibS.zt_sys (d_t d2)) 0 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b2 63)))
      as [[r e'] s'] eqn:OPN.
    pose proof (sysm_open_r33 _ _ _ _ _ OPN) as (RR & ER & EOK).
    apply PA_fr_lib.implMD_modify_bind.
    set (d3 := sd_t d2 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) s') e')).
     
    destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZB).
    destruct (stk_split psegsUS m2 (ac_lo F) SPD (ac_sp F) ST ltac:(lia)) as [STL STH].
     
    apply PA_fr_lib.implM_prefix'.
    rewrite <- RERRNO_tp33 in ERR.
    eapply (su33_s2 _ RATP b1 b2 _ m2 FR fc);
      [ unfold RATP; lia | rewrite RERRNO_tp33; unfold RERRNO; lia | lia | lia | exact MEMI | exact ERR |].
    intros m3 w11 w12 w13 CE3 MU3 WM3 MI3.
    replace (b1 mod 3) with (Z.of_N acc) by exact ACC.
    rewrite RERRNO_tp33 in CE3, MU3.
    assert (SYS3 : TrampSysStmtSU.sys_cells m3 (DslZlibS.zt_sys (d_t d2))).
    { eapply sys_cells_store33; [exact SYS| exact MU3| exact WM3|]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
    assert (STL3 : stk psegsUS m3 (ac_lo F) SPD).
    { eapply (stk_transport_disjoint psegsUS); [exact STL| exact MU3| exact WM3|]. cbn [disjoint_from]. unfold RERRNO. split; [lia| exact I]. }
    eapply evt_cut.
    { pose proof OPEN as U.
      unfold TrampSysStmtSU.tramp_sysm_openSU_stmt, TrampSysStmt.tramp_sysm_open_stmt in U.
      specialize (U (Z_to_bv 64 SU33_RET_OPEN) (Z_to_bv 64 SPD) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + SU_V_OFF)) (Z_to_bv 64 RERRNO)
                    (Z_to_bv 64 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b2 63))) w11 w12 w13 a4 a5 a6 a7
                    (Z_to_bv 64 b1) (Z_to_bv 64 (Z.land b2 63)) (Z_to_bv 64 (Z.of_N acc)) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    FR fc m3 (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 0) (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b2 63)) (ac_lo F)).
      assert (E0 : bv_unsigned (Z_to_bv 64 0) = 0) by reflexivity. rewrite E0, OPN in U.
      rewrite ?RERRNO_tp33. apply U.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS3 (conj STL3 (conj _ (conj MI3 (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - unfold TrampSysStmt.errno_pre. rewrite SPDR, errno_addr_tp33.
        refine (conj CE3 (conj _ _)); unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia.
      - reflexivity.
      - lia. }
    cbv beta. intros ms4 (u5 & u6 & u7 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & u28 & u29 & u30 & u31 & m4
                          & -> & MU4 & WM4 & MI4 & STK4 & SYS4 & ERR4).
    rewrite (ret_pc_even SU33_RET_OPEN) by (unfold SU33_RET_OPEN; cbn; lia).
    unfold TrampSysStmt.errno_ivl in MU4. rewrite SPDR, errno_addr_tp33 in MU4. rewrite SPDR in STK4.
    rewrite errno_addr_tp33 in ERR4.
    pose proof (wmono_trans psegsUS _ _ _ WM3 WM4) as WM24.
    assert (OUTH : forall a, a < ATOP -> (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) ->
              outside [(SPD - 32, SPD);
                       (TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent);
                       (RERRNO, RERRNO + 4)] a).
    { intros a H1 H2. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MUc : munch ([(SPD - 32, SPD)] ++ minvc_sysSU.sys_winSU) m2 m4).
    { unfold minvc_sysSU.sys_winSU. cbn [app].
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU3) (munch_weaken _ _ _ _ _ MU4)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X3| exact I].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & _). split; [exact X1| split; [exact X2| split; [exact X3| exact I]]]. }
    assert (STH4 : stk psegsUS m4 SPD (ac_sp F)).
    { eapply (stk_transport_disjoint psegsUS); [exact STH| exact MUc| exact WM24|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsUS m4 (ac_lo F) SPD (ac_sp F) STK4 STH4 ltac:(lia)).
    assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V| exact MUc| exact WM24|].
      unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_V_OFF.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (FRM2 : rw_cells psegsUS m2 SPD frame).
    { eapply (rw_cells_transport psegsUS); [| exact MU2| exact WM2| rewrite FRS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia].
      eapply (rw_cells_transport psegsUS); [exact FRM| exact MU1| exact WM1| rewrite FRS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia]. }
    assert (FRM4 : rw_cells psegsUS m4 SPD frame).
    { eapply (rw_cells_transport psegsUS); [exact FRM2| exact MUc| exact WM24|].
      rewrite FRS. unfold minvc_sysSU.sys_winSU. cbn [disjoint_from app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_FRAME.
      split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (LR4 : librep m4 d3 (pws c2) LA LBL).
    { apply (LR_TSYS m2 m4 d2 d3 (pws c2) LA LBL s' e' LR); try reflexivity; try (clear - ER; lia).
      intros a Ha. apply MUc.
        assert (AR : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
        { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
          - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). clear - Hr R1 R4 R5 AL AH. lia.
          - apply PA_fr_lib.In_lib_arena in Hb.
            pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                          ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). clear - Hr R1 R4 R5 AL AH. lia. }
        rewrite wa_unsigned by (unfold PDSL_STATICS in AR; lia).
        unfold minvc_sysSU.sys_winSU. cbn [app].
        destruct AR as [[A1 A2]|A3]; [apply OUTH; lia|].
        cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS in *.
        split; [lia| split; [lia| split; [lia| exact I]]]. }
    assert (MC3 : MemInvSUc librep hp F d3 st m4 c2).
    { eapply (minvc_sysSU.minvc_sysSU librep hp F d2 d3 st m2 m4 [(SPD - 32, SPD)] c2 c2 LA LBL s' e' AOK NL); try reflexivity.
      all: first [ exact MUc | exact WM24 | exact MI4 | exact ST4 | exact SYS4 | exact ERR4 | exact V4 | exact LR4
                 | exact (vm_rel_t33 hp _ _ d2 c2 _ REL) | exact (vm_wf_t33 d2 _ WF)
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF, ARM_STACK_SU in *; lia) ]. }
     
    assert (PR24 : presSU F (winArmSU F) m2 m4).
    { apply (presSU_of_munch_out33 F _ _ m2 m4 MUc WM24). intros a Ha HC.
      unfold minvc_sysSU.sys_winSU. cbn [app].
      unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - cbn [outside]. fold SPD in H1. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *.
        split; [lia| split; [lia| split; [lia| exact I]]].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        apply OUTH; clear - Hr R1 R4 R5 AL AH; lia.
      - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
        split; [lia|]. split.
        + intros X. apply H2. unfold plib_wSU. left.
          unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
        + split; [| exact I]. intros X. apply H2. unfold plib_wSU. right; left. unfold ralloc_static. right; left. exact X. }
    assert (PRA4 : presSU F (winArmSU F) m m4).
    { eapply PA_fr_lib.presSU_trans; [eapply presSU_mono33; [intros q X; left; exact X| exact PR1]|].
      eapply PA_fr_lib.presSU_trans; [eapply presSU_mono33; [intros q X; left; exact X| exact PR2]| exact PR24]. }
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    assert (MF3 : mf (0 + 0 + 0) d d3).
    { eapply mf_trans; [eapply mf_trans; [exact MF1| exact MF2| lia| lia]| | lia| lia].
      apply mf_t33. pose proof (mf_pc _ _ _ MF2) as P2. pose proof (mf_fe _ _ _ MF2) as E2. pose proof (mf_pc _ _ _ MF1) as P1. pose proof (mf_fe _ _ _ MF1) as E1. lia. }
    assert (PC3 : d_pc d3 <= d_fe d3) by (pose proof (mf_pc _ _ _ MF3); pose proof (mf_fe _ _ _ MF3); unfold d3 in *; destruct d2; cbn in *; lia).
    assert (OB3 : d_out_bytes d3 = d_out_bytes d) by (transitivity (d_out_bytes d2); [unfold d3; destruct d2; reflexivity| rewrite FO2; exact FO1]).
    assert (DI3 : dinv d3) by (apply dinv_t33; apply dinv_chd33; apply dinv_chd33; exact DI).
    assert (RRg : -2^31 <= r < 2^31) by (destruct RR as [-> | RR]; unfold SysState.FD_BASE, SysState.NFD in *; lia).
     
    destruct (Z.ltb_spec r 0) as [RN|RP].
    -  
      rewrite <- RERRNO_tp33 in ERR4.
      eapply (su33_s3n _ RATP r e' m4 FR fc); [lia| lia| exact MI4| exact ERR4|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2
                  F SPD d3 st m4 c2 FMT_fdopenSU (fdopen_lineSU acc (Z.land b2 63) r e')
                  [PA_u (Z.of_N acc); PA_u (Z.land b2 63); PA_i r; PA_i e'] SU33_FMT [] frame).
          1: (exact AOK).
          1: (exact MC3).
          1: (exact FRM4).
          1: (rewrite FRS; lia).
          1: (exact SPD16).
          1: (lia).
          1: (lia).
          1: (cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_TR_FRAME in AAB; lia).
          1: (vm_compute; reflexivity).
          1: (cbn [Pf_iface.args_static app]; split; [apply SU_A15_lib.arg_u_ofSU; lia|]; split; [apply SU_A15_lib.arg_u_ofSU; lia|]; split; [apply SU_A15_lib.arg_i_ofSU; lia|]; split; [apply SU_A15_lib.arg_i_ofSU; lia| exact I]).
          1: (apply line_fdopenSU; lia).
          1: (vm_compute; reflexivity).
          1: (apply fdopen_lineSU_len; exact FBR).
          1: (apply fdopen_lineSU_bytes; exact FBR).
          1: (unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia).
          1: (rewrite OB3; lia).
          1: (exact FC). }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR46 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := fdopen_lineSU acc (Z.land b2 63) r e') in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply fdopen_lineSU_len; exact FBR).
      apply implMD_ret.
      rewrite (ret_pc_even SU33_RET_NOTE_N) by (unfold SU33_RET_NOTE_N; cbn; lia).
      eapply su33_s4n.
      rewrite SU33_EXIT_depi.
      apply evt_done.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6]. cbn [cells_size csize Nat.add] in SV6.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV6 by (unfold SU_DS_SAVES_OFF; lia).
      assert (PR06 : presSU F (winArmSU F) m m6).
      { eapply PA_fr_lib.presSU_trans; [exact PRA4|]. eapply presSU_mono33; [| exact PR46]. intros q X; left; exact X. }
      assert (MF6 : mf (0 + 0 + 0 + 1) d (PA_model.vnote_d true l1 d3)).
      { eapply mf_trans; [exact MF3| apply PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC6|].
      split; [unfold DSL_LIBERR; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|].
      split; [exact LO6|].
      split; [exact PR06|].
      eapply mf_arm_frame; [exact MF6| first [ (vm_compute; discriminate) | (unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia) ]].
    -  
      pose proof (EOK RP) as E'0. subst e'.
      assert (RFD : SysState.FD_BASE <= r < SysState.FD_BASE + SysState.NFD) by (destruct RR as [-> | RR]; [lia| exact RR]).
      eapply (su33_s3p _ r m4 FR fc); [lia|].
      apply evt_done.
      eapply implMD_bind.
      { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2
                  F SPD d3 st m4 c2 FMT_fdopenSU (fdopen_lineSU acc (Z.land b2 63) r 0)
                  [PA_u (Z.of_N acc); PA_u (Z.land b2 63); PA_i r; PA_i 0] SU33_FMT [] frame).
          1: (exact AOK).
          1: (exact MC3).
          1: (exact FRM4).
          1: (rewrite FRS; lia).
          1: (exact SPD16).
          1: (lia).
          1: (lia).
          1: (cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_TR_FRAME in AAB; lia).
          1: (vm_compute; reflexivity).
          1: (cbn [Pf_iface.args_static app]; split; [apply SU_A15_lib.arg_u_ofSU; lia|]; split; [apply SU_A15_lib.arg_u_ofSU; lia|]; split; [apply SU_A15_lib.arg_i_ofSU; lia|]; split; [apply SU_A15_lib.arg_i_ofSU; lia| exact I]).
          1: (apply line_fdopenSU; lia).
          1: (vm_compute; reflexivity).
          1: (apply fdopen_lineSU_len; exact FBR).
          1: (apply fdopen_lineSU_bytes; exact FBR).
          1: (unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF; lia).
          1: (rewrite OB3; lia).
          1: (exact FC). }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & p0 & p1' & p2' & p3' & p4' & p5' & p6' & p7' & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                       & MC6 & FRM6 & PR46 & MU6 & WM6).
      cbn [snd] in Ed6. subst d6. cbn [snd] in MC6.
      set (l1 := fdopen_lineSU acc (Z.land b2 63) r 0) in *.
      set (d6 := PA_model.vnote_d true l1 d3) in *.
      assert (LL1 : 1 <= zlength l1 <= 239) by (subst l1; apply fdopen_lineSU_len; exact FBR).
      assert (PR06 : presSU F (winArmSU F) m m6).
      { eapply PA_fr_lib.presSU_trans; [exact PRA4|]. eapply presSU_mono33; [| exact PR46]. intros q X; left; exact X. }
      assert (MF6 : mf (0 + 0 + 0 + 1) d d6).
      { eapply mf_trans; [exact MF3| apply PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
      assert (DI6 : dinv d6) by (apply PA_model.vnote_d_dinv; [lia| rewrite OB3; lia| exact DI3]).
      assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF6); pose proof (mf_fe _ _ _ MF6); lia).
      assert (AN6 : d_alloc_n d6 <= d_alloc_n d + 1) by (pose proof (mf_alloc_n _ _ _ MF6); lia).
      rewrite (ret_pc_even SU33_RET_NOTE_P) by (unfold SU33_RET_NOTE_P; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (su33_s4p _ r m6 FR6 fc6); [unfold SysState.FD_BASE, SysState.NFD in RFD; lia|].
      apply evt_done.
       
      destruct (proj1 (MemInvSUc_NL librep hp F d6 st6 m6 _) MC6) as (LA6 & LBL6 & NL6 & LR6).
      pose proof NL6 as (_ & _ & _ & _ & _ & HP6 & _).
      assert (MCP : MemInvSUc (LR_FILE_FD_lawSU.librepPendFSU librep r) hp F d6 st6 m6
                      (P_vnote.vnote_vmc_f true l1 c2 (zlength l1) (P_vnote.vnote_emitted c2 (zlength l1)))).
      { apply (proj2 (MemInvSUc_NL (LR_FILE_FD_lawSU.librepPendFSU librep r) hp F d6 st6 m6 _)).
        exists LA6, LBL6. split; [exact NL6|]. split; [exact LR6|].
        eapply (SU_A33_H.fd_word_apart33 gz_defrep gz_infrep gz_rhinv gz_whinv librep hp LR_KINDS LR_BYTES LR_ZSTRM);
          [exact LR6| exact HP6| unfold SysState.FD_BASE, SysState.NFD in RFD; lia]. }
      assert (LOC6 : GzLocaleP.LOCALE_OK psegsUS m6 (Z_to_bv 64 RATP)) by exact (loc_presSU33 F m m6 XK PR06).
      eapply implMD_bind.
      { eapply (HPUT_SU (LR_FILE_FD_lawSU.librepPendFSU librep r) F d6 st6 m6 _ K_FD (DslZlibS.ZO_fd r) (r + 1) r SPD frame).
          1: (exact (FILE_FD r RFD ltac:(unfold SysState.FD_BASE, SysState.NFD in RFD; lia))).
          1: (exact AOK).
          1: (exact MCP).
          1: (exact DI6).
          1: (exact FRM6).
          1: (rewrite FRS; lia).
          1: (exact SPD16).
          1: (lia).
          1: (lia).
          1: (reflexivity).
          1: (intros g Eg; discriminate Eg).
          1: (unfold SysState.FD_BASE, SysState.NFD in RFD; lia).
          1: (unfold SU33_RET_HPUT; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity).
          1: (exact FC6).
          1: ((unfold hbytes_ok, hput_eS; cbn; intros bs1 [Hb|Hb]; discriminate Hb)).
          1: (exact LOC6).
          1: (unfold GzCloseM.GZCLOSE_TICKS_S; lia). }
      cbv beta. intros slot d7 st7 ms7 PO7. unfold hput_siteSU.hput_postSU in PO7. cbv beta iota in PO7.
      destruct PO7 as (ra7 & v0 & v1 & v2 & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & v3 & v4 & v5 & v6 & FR7 & fc7 & m7 & dk & c7
                       & -> & FC7 & MC7 & FRM7 & PR67 & Eslot & KFG & DIK & Ed7 & DI7 & SLT & PWv).
      apply implMD_ret.
      rewrite (ret_pc_even SU33_RET_HPUT) by (unfold SU33_RET_HPUT; cbn; lia).
      eapply su33_s5.
      rewrite SU33_EXIT_depi.
      apply evt_done.
      pose proof (proj1 (rw_cells_app psegsUS _ _ [_] _) FRM7) as [LO7 SV7]. cbn [cells_size csize Nat.add] in SV7.
      replace (SPD + Z.of_nat 248) with (SPD + SU_DS_SAVES_OFF) in SV7 by (unfold SU_DS_SAVES_OFF; lia).
      assert (PR07 : presSU F (winArmSU F) m m7).
      { eapply PA_fr_lib.presSU_trans; [exact PR06|]. eapply presSU_mono33; [| exact PR67]. intros q X; left; exact X. }
      pose proof (u8DS_mf33 d6 PC6) as M2.
      set (d1u := snd (u8DS d6)) in *.
      assert (PC1 : d_pc d1u <= d_fe d1u) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
      assert (M3' : mf 0 d1u (hclr slot d1u)) by (unfold hclr; apply sd_h_mf33; apply mf_refl; [lia| exact PC1]).
      pose proof (kill_gz_mf33 (hclr slot d1u) dk KFG PC1) as M3.
      assert (MF7 : mf (0 + 0 + 0 + 1 + (0 + (0 + GZCLOSE_TICKS_S))) d d7).
      { rewrite Ed7. apply sd_h_mf33. eapply mf_trans; [exact MF6| | lia| unfold GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M2| | lia| unfold GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M3'| exact M3| lia| unfold GZCLOSE_TICKS_S; lia]. }
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC7|].
      split; [unfold DSL_OK; lia|].
      split; [eexists; exact MC7|].
      split; [exact SV7|].
      split; [exact LO7|].
      split; [exact PR07|].
      eapply mf_arm_frame; [exact MF7| unfold GZCLOSE_TICKS_S, ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem SU_A33_proof : SU_A33.SU_A33_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK33S BKK33S FILE_FD GZS_LE HPUT_SU LR_BYTES LR_FRAME LR_KINDS LR_TSYS LR_VM LR_ZSTRM NOTE OPEN Z33S.
    unfold SU_A33.SU_A33_stmt.
    eapply arm_stmtSUxB_of0; [exact su33_core | exact BK33S | exact BKK33S].
  Qed.
End Arm33SU.
