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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_convs Printf_lines Printf_zconvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Bytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import SSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_ifaceP TrampSysStmt TrampSysStmtS SysCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require F_tramp_sysm_open.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep VmCells DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import KillFrameS HdropModelS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require F_printf_iface Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require PA_fr_lib PA_model minvc_sysS minvc_sysF P_aflag.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzqArmLibP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sites Require note_siteGS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require kill_stmtS hput_siteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ExitKitP GzLocaleP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require Import S_A33_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Seg Require S_A33.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ArmBudS LawTsysS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import ArmStmtS.    

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Definition FMT_fdopenS : list Z := str "fd_open acc=%u flags=%02x fd=%d err=%d" ++ [10; 0].
Definition fdopen_lineS (acc : N) (fb r err : Z) : list Z :=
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

Lemma line_fdopenS : forall (acc : N) fb r err, Z.of_N acc < 3 -> 0 <= fb < 64 -> -2^31 <= r < 2^31 -> -2^31 <= err < 2^31 ->
  renders FMT_fdopenS [PA_u (Z.of_N acc); PA_u fb; PA_i r; PA_i err] (fdopen_lineS acc fb r err).
Proof.
  intros acc fb r err A B R E. unfold FMT_fdopenS, fdopen_lineS.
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

Lemma fdopen_lineS_len : forall acc fb r err, 0 <= fb < 64 -> 1 <= zlength (fdopen_lineS acc fb r err) <= 239.
Proof.
  intros acc fb r err B. unfold fdopen_lineS, zlength, udecN. cbv delta [DslBytes.byte].
  pose proof (udecZ_length33 (Z.of_N acc)) as L1. pose proof (proj1 (proj2 (hex2_facts33 fb B))) as L2.
  pose proof (sdecZ_length33 r) as L3. pose proof (sdecZ_length33 err) as L4.
  cbv delta [DslBytes.byte] in L1, L2, L3, L4.
  generalize dependent (udecZ (Z.of_N acc)). generalize dependent (hex_aux 2 fb []).
  generalize dependent (sdecZ r). generalize dependent (sdecZ err). intros.
  repeat rewrite length_app. cbn [DslBytes.s Datatypes.length Nat.add]. lia.
Qed.
Lemma fdopen_lineS_bytes : forall acc fb r err, 0 <= fb < 64 -> Forall (fun ch => 0 <= ch < 256) (fdopen_lineS acc fb r err).
Proof.
  intros acc fb r err B. unfold fdopen_lineS, udecN.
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
  Forall (fun b => 0 <= b < 256) (d_prog d) -> 0 <= d_pc d -> P_aflag.u8_val c (to_bytes (d_prog d)) = chb_m d.
Proof.
  intros d c E1 E2 FB PC. unfold P_aflag.u8_val, chb_m. rewrite E1, E2.
  destruct (Z.ltb_spec (d_pc d) (d_fe d)); destruct (Z.leb_spec (d_fe d) (d_pc d)); try lia; try reflexivity.
  apply PA_fr_lib.zbyte_at_to_bytes; assumption.
Qed.
Lemma vm_rel_chd33 : forall hp PAY CFG (d : DS) c, vm_rel hp PAY CFG d c ->
  vm_rel hp PAY CFG (chd_m d) (set_pc c (P_aflag.u8_pc c)).
Proof.
  intros hp PAY CFG d c R. pose proof R as (E1 & E2 & E3 & E4 & E5 & _). unfold chd_m, P_aflag.u8_pc. rewrite E3, E5.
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

 
Lemma astat33 : forall (acc fb r e : Z) (w6 w7 : word), 0 <= acc < 3 -> 0 <= fb < 64 -> -2^31 <= r < 2^31 -> -2^31 <= e < 2^31 ->
  Pf_iface.args_static ([Z_to_bv 64 acc; Z_to_bv 64 fb; Z_to_bv 64 r; Z_to_bv 64 e; w6; w7] ++ [])
    [PA_u acc; PA_u fb; PA_i r; PA_i e].
Proof.
  intros acc fb r e w6 w7 A B R E.
  cbn [Pf_iface.args_static Pf_iface.arg_static app].
  repeat split; try exact I;
    first [ lia
          | (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64); apply mod64_mod32G)
          | (rewrite Z_to_bv_unsigned; unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 64) with (2 ^ 64);
             rewrite Z.mod_small by lia; first [reflexivity | lia]) ].
Qed.

 
Lemma presS_of_munch_out33 : forall F (Wn : Z -> Prop) W (m m' : word -> option byte), munch W m m' -> wmono psegsS m m' ->
  (forall a, 0 <= a < 2^64 -> pclientS F Wn a -> outside W a) -> presS F Wn m m'.
Proof.
  intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
  apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
Qed.

Section Arm33S.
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
  #[local] Abbreviation KD := (ZArmsD.zkillD_def raw_malloc raw_free).
  #[local] Abbreviation KI := (ZArmsD.zkillD_inf raw_malloc raw_free).
  #[local] Abbreviation KG := (ZArmsD.zkillD_gz raw_malloc raw_free).

  Hypothesis LR_FRAME : LR_FRAME_lawS librep.
  Hypothesis LR_VM : LR_VM_lawS librep.
  Hypothesis LR_KINDS : LR_KINDS_lawS gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawS hp.
  Hypothesis TW : F_printf_iface.towrite_stmt.
  Hypothesis note_siteGS : note_siteGS.note_siteGS_stmt.
  Hypothesis LR_TSYS : LawTsysS.LR_TSYS_lawS librep.
  Hypothesis Z33S : zstepS 33%N = SysArmsS.op_fd_open raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK33S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 33%N.
  Hypothesis BKK33S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 33%N.
  Hypothesis TOPEN : TrampSysStmtS.tramp_sysm_open_stmtS.
  Hypothesis KILLS : kill_stmtS.KILL_S_stmt KD KI KG librep hp.
  Hypothesis HPUT : hput_siteS.hput_siteS_stmt KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp.
   
  Hypothesis KFILE_FD : forall (fd : Z),
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE <= fd <
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.FD_BASE + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.SysState.NFD ->
    fd + 1 < 2^64 ->
    hput_siteS.pend_lawsS KD KI KG gz_defrep gz_infrep gz_rhinv gz_whinv librep hp
      (fun m d ps LA LBL => librep m d ps LA LBL
         /\ (forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None ->
               ~ (exists fd', h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd')) -> nthN j ps 0 <> fd + 1))
      K_FD (ZO_fd fd) (fd + 1) fd.
  Hypothesis LR_BYTES : LR_BYTES_lawS librep.
  Hypothesis LR_ZSTRM : LR_ZSTRM_lawS librep.

   
  Lemma arena_floor33 : forall (s : PState) (LB0 LA LBL : list block) (m : mem) (b : block),
      RHEAP s (LB0 ++ LA ++ LBL) m -> In b (lib_arena LA) -> 4096 <= blk_addr b.
  Proof using.
    intros s LB0 LA LBL m b HR Hb. eapply LibRepP.rheap_floor; [exact HR|].
    apply in_or_app; right; apply in_or_app; left.
    unfold lib_arena in Hb. rewrite <- (firstn_skipn (length LA - 3) LA). apply in_or_app; left; exact Hb.
  Qed.

   
  Lemma words_floor33 : forall (s : PState) (LB0 : list block) (m : mem) (d : DS)
      (ps : list Z) (LA LBL : list block) (j : N) (o : DslZlibS.zobj),
      librep m d ps LA LBL -> RHEAP s (LB0 ++ LA ++ LBL) m -> (j < 16)%N ->
      h_p (nthN j (d_h d) h_empty) = Some o -> (forall fd, o <> ZO_fd fd) -> 4096 <= nthN j ps 0.
  Proof using LR_BYTES LR_KINDS LR_ZSTRM.
    intros s LB0 m d ps LA LBL j o HL HR Hj Ho NF.
    destruct o as [bs|bs|z ds|z st|g|fd].
    - destruct (LR_BYTES m d ps LA LBL j (ZO_raw bs) bs HL Hj Ho (or_introl eq_refl)) as (_ & _ & p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - destruct (LR_BYTES m d ps LA LBL j (ZO_zbuf bs) bs HL Hj Ho (or_intror eq_refl)) as (_ & _ & p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - destruct (LR_ZSTRM m d ps LA LBL j (ZO_def z ds) HL Hj Ho (or_introl (ex_intro _ z (ex_intro _ ds eq_refl))))
        as (p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - destruct (LR_ZSTRM m d ps LA LBL j (ZO_inf z st) HL Hj Ho (or_intror (ex_intro _ z (ex_intro _ st eq_refl))))
        as (p & A & t & IN & EQ & _).
      pose proof (arena_floor33 s LB0 LA LBL m _ HR IN) as FL. unfold blk_addr in FL. cbn [fst snd] in FL. lia.
    - pose proof (proj1 (proj2 (LR_KINDS m d ps LA LBL HL)) j g Hj Ho) as GH.
      unfold GzStateP.gz_handle_inv, GzStateP.gzrep in GH.
      destruct GH as ((pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & BI & _) & _).
      unfold GzStateP.blk_is in BI. destruct BI as (k & Lk & Ak & _).
      apply LibBlkMap.bmap_In in Lk.
      assert (FL : 4096 <= blk_addr k).
      { eapply LibRepP.rheap_floor; [exact HR|]. apply in_or_app; right; apply in_or_app; right; exact Lk. }
      lia.
    - exfalso. exact (NF fd eq_refl).
  Qed.

   
  Lemma fd_word_apart33 : forall (s : PState) (LB0 : list block) (m : mem) (d : DS)
      (ps : list Z) (LA LBL : list block) (fd : Z),
      librep m d ps LA LBL -> RHEAP s (LB0 ++ LA ++ LBL) m -> fd + 1 < 4096 ->
      forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None ->
        ~ (exists fd', h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd')) -> nthN j ps 0 <> fd + 1.
  Proof using LR_BYTES LR_KINDS LR_ZSTRM.
    intros s LB0 m d ps LA LBL fd HL HR FB j Hj HN HNF.
    case_eq (h_p (nthN j (d_h d) h_empty)); [intros o E | intros E; exfalso; exact (HN E)].
    assert (NF : forall fd', o <> ZO_fd fd') by (intros fd' EQ; apply HNF; exists fd'; rewrite E, EQ; reflexivity).
    pose proof (words_floor33 s LB0 m d ps LA LBL j o HL HR Hj E NF). lia.
  Qed.

  Theorem fd_open_S_core : arm_stmtSx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 33%N.
  Proof.
    unfold arm_stmtSx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GROOM XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof ATOP_lo as AL.
    unfold ARM_STACK_S, S_TR_FRAME, S_DS_FRAME in *.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((33 =? 27)%N) with false. change ((28 <=? 33)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z33S. unfold SysArmsS.op_fd_open.
    rewrite <- S_O_ENTRY_arm. unfold wz in *.
    assert (SPD16 : (ac_sp F - 336) mod 16 = 0) by (rewrite Zminus_mod, A16; reflexivity).
    assert (ND : (S_VNOTE_DEPTH <=? 65536) = true) by (vm_compute; reflexivity). apply Z.leb_le in ND.
    assert (PC0 : d_pc d <= d_fe d) by exact RM1.
    destruct (proj1 (MemInvSc_NL librep hp F d st m c) MC) as (LA & LBL & NL & LR).
    pose proof NL as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3
                      & ERR & UP & UR & SYS & SB & MEMI & ST & AUX & GZ).
    pose proof REL as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & E12 & E13 & E14 & E15 & E16 & E17 & E18 & E19 & E20
                       & E21 & E22 & E23 & E24 & E25 & E26 & HSR & E27 & E28).
    pose proof (vw_prog _ WF) as WP.
    pose proof (vw_cur _ WF) as WCUR.
     
    set (b1 := chb_m d). set (d1 := chd_m d). set (b2 := chb_m d1). set (d2 := chd_m d1).
    match goal with |- implM _ _ _ _ ?MS0 => set (ms0 := MS0) end.
    unfold dsl_choice.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = ((Z.to_N b1 mod 3)%N, d1) /\ s' = st /\ ms' = ms0).
    { eapply implMD_bind with (Q1 := fun r s' ms' => r = (b1, d1) /\ s' = st /\ ms' = ms0).
      - unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
        unfold b1, d1, chb_m, chd_m. destruct (d_fe d <=? d_pc d); try rewrite sd_pc_same33; reflexivity.
      - intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
        apply implMD_ret. apply evt_done. split; [reflexivity| split; reflexivity]. }
    intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->.
    eapply implMD_bind with (Q1 := fun r s' ms' => r = (b2, d2) /\ s' = st /\ ms' = ms0).
    { unfold dsl_u8. apply implMD_pure. apply evt_done. split; [| split; reflexivity].
      unfold b2, d2, chb_m, chd_m. destruct (d_fe d1 <=? d_pc d1); try rewrite sd_pc_same33; reflexivity. }
    intros aa d' s' ms' (EA & -> & ->). injection EA as -> ->. subst ms0.
    set (acc := (Z.to_N b1 mod 3)%N).
    pose proof (chb_m_range33 d WF) as B1R. pose proof (chb_m_range33 d1 (vm_wf_chd33 d WF)) as B2R. fold b2 in B2R.
    assert (ACC : Z.of_N acc = b1 mod 3) by (apply choice_val33; lia).
    assert (ACR : 0 <= Z.of_N acc < 3) by (rewrite ACC; apply Z.mod_pos_bound; lia).
    pose proof (land63_range33 b2 ltac:(lia)) as FBR.
    pose proof (flags_range33 (Z.of_N acc) (Z.land b2 63) ACR FBR) as FLR.
    pose proof (chd_fields33 d) as (FA1 & FH1 & FT1 & FB1 & FP1 & FC1 & FS1 & FN1 & FST1 & FO1 & FFE1 & FOO1).
    pose proof (chd_fields33 d1) as (FA2 & FH2 & FT2 & FB2 & FP2 & FC2 & FS2 & FN2 & FST2 & FO2 & FFE2 & FOO2).
    fold d1 in FA1, FH1, FT1, FB1, FP1, FC1, FS1, FN1, FST1, FO1, FFE1, FOO1.
    fold d2 in FA2, FH2, FT2, FB2, FP2, FC2, FS2, FN2, FST2, FO2, FFE2, FOO2.
     
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; left; exact INB)) as BR.
    unfold rblock_range in BR.
    assert (WFC : vmc_wf c).
    { eapply (PA_fr_lib.vm_rel_wf hp (ac_pay F) (ac_cfg F) d c REL WF).
      all: try (clear - IB1 IB2 IB3 BR E1 E2 E3 E4 E5 E6 E7 E8 E9 E10 E11 E12 PAY CFG AL ALO ARS ATR AB47 PKC WF;
                unfold zlength in *; lia).
      all: try (unfold zlength in *; lia).
      - pose proof (PA_fr_lib.arena_head_range st _ m _ _ _ CH HP
                      ltac:(intros b Hb; apply in_or_app; right; apply in_or_app; left; exact Hb)) as HR. lia.
      - exact (proj1 (PA_fr_lib.VAT_lengths _ _ _ V)). }
    assert (U8P : P_aflag.u8_pre (ac_sp F + S_V_OFF) c (to_bytes (d_prog d))).
    { unfold P_aflag.u8_pre. split; [exact WFC|].
      split; [unfold S_V_OFF; clear - A16; Z.div_mod_to_equations; lia|].
      split; [unfold S_V_OFF; lia|]. split; [unfold VSIZE, S_V_OFF; lia|].
      split; [rewrite PA_fr_lib.to_bytes_length, E2; reflexivity|].
      split; [rewrite E3, E5; lia|]. split; [rewrite E5, E2; unfold zlength in *; lia|].
      split; [rewrite E1; unfold zlength in *; lia|].
      left. unfold S_V_OFF in *. rewrite ?E1, ?E2. unfold zlength in *. lia. }
    assert (VHI : AddrPS.img_hi <= ac_sp F + S_V_OFF).
    { first [ lia | (unfold S_V_OFF in *; lia) | (match goal with |- ?G => idtac "VHI_LEFT" G end; fail 1) ]. }
    set (c1 := set_pc c (P_aflag.u8_pc c)).
    apply PA_fr_lib.implM_prefix'.
    eapply (s33_s0 _ (ac_sp F + S_V_OFF) c (to_bytes (d_prog d)) m FR fc (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))));
      [ exact VHI | exact V | (unfold u8ro; rewrite E1; exact PAY) | exact MEMI | exact U8P | exact ERR |].
    intros m1 z11 z12 z13 z14 V1 MI1 CE1 MU1 WM1.
    set (c2 := set_pc c1 (P_aflag.u8_pc c1)) in *.
    pose proof (vm_rel_chd33 hp _ _ d c REL) as REL1. fold d1 c1 in REL1.
    pose proof (vm_rel_chd33 hp _ _ d1 c1 REL1) as REL2. fold d2 c2 in REL2.
    pose proof REL1 as (E1' & E2' & E3' & E4' & E5' & _).
    assert (UV1 : P_aflag.u8_val c (to_bytes (d_prog d)) = b1).
    { apply u8_val_model33; [exact E3| exact E5| exact WP| first [lia | (match goal with |- ?G => idtac "UV1_LEFT" G end; fail 1)]]. }
    assert (UV2 : P_aflag.u8_val c1 (to_bytes (d_prog d)) = b2).
    { rewrite <- FP1. apply u8_val_model33; [exact E3'| exact E5'| rewrite FP1; exact WP|].
      pose proof (vw_cur _ (vm_wf_chd33 d WF)) as WCUR1. fold d1 in WCUR1.
      first [lia | (match goal with |- ?G => idtac "UV2_LEFT" G end; fail 1)]. }
    rewrite UV1, UV2.
    replace (b1 mod 3) with (Z.of_N acc) by exact ACC.
    unfold oflags33.
    apply evt_done.
     
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd]. cbv beta.
    destruct (SysState.sysm_open (DslZlibS.zt_sys (d_t d2)) 0 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b2 63)))
      as [[r e'] s'] eqn:OPN.
    pose proof (sysm_open_r33 _ _ _ _ _ OPN) as (RR & ER & EOK).
    apply PA_fr_lib.implMD_modify_bind.
    set (d3 := sd_t d2 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) s') e')).
     
    assert (STV : stk psegsS m1 (ac_lo F) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact ST| exact MU1| exact WM1|].
      cbn [disjoint_from]. unfold S_V_OFF, RERRNO, RATP in *.
      first [ (split; [lia| split; [lia| exact I]]) | (match goal with |- ?G => idtac "STV_LEFT" G end; fail 1) ]. }
    destruct (stk_split psegsS m1 (ac_lo F) (ac_sp F - 336) (ac_sp F) STV ltac:(lia)) as [STL1 STH1].
    assert (SYS1 : TrampSysStmtS.sys_cells m1 (DslZlibS.zt_sys (d_t d2))).
    { rewrite FT2, FT1.
      eapply SysCellsP.sys_cells_magree; [exact (DrvAgree.magree_of_munch psegsS _ m m1 MU1 WM1)| | exact SYS].
      intros a Ha. cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF in *.
      first [ (split; [lia| split; [lia| exact I]]) | (match goal with |- ?G => idtac "SYS1_LEFT" G end; fail 1) ]. }
    assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
    { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
      reflexivity. }
    assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - 336)) = ac_sp F - 336)
      by (apply unsigned_lit; clear - ALO ARS AL ATR AB47; unfold S_TR_FRAME in *; lia).
    assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
     
    apply PA_fr_lib.implM_prefix'.
    eapply evt_cut.
    { pose proof TOPEN as G. unfold TrampSysStmtS.tramp_sysm_open_stmtS, TrampSysStmt.tramp_sysm_open_stmt in G.
      specialize (G (Z_to_bv 64 S_O_RET_OPEN) (Z_to_bv 64 (ac_sp F - 336)) (Z_to_bv 64 (ac_gp F)) (Z_to_bv 64 RATP)
                    t0 t1 t2 (Z_to_bv 64 (ac_sp F + S_V_OFF)) (Z_to_bv 64 (Z.of_N acc))
                    (Z_to_bv 64 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b2 63))) z11 z12 z13 z14 a5 a6 a7
                    (Z_to_bv 64 (Z.land b2 63)) (Z_to_bv 64 (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b2 63)))
                    (Z_to_bv 64 RERRNO) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
                    FR fc m1 (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 0)
                    (SysArmsS.fd_open_flags (Z.of_N acc) (Z.land b2 63)) (ac_lo F)).
      change (bv_unsigned (Z_to_bv 64 0)) with 0 in G. rewrite OPN in G. apply G.
      - unfold TrampSysStmt.sys_pre. rewrite SPDR, TPR.
        refine (conj SYS1 (conj STL1 (conj _ (conj MI1 (conj _ _))))).
        + lia.
        + unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END. lia.
        + unfold RATP. lia.
      - unfold TrampSysStmt.errno_pre. rewrite EA, SPDR.
        refine (conj CE1 (conj _ _)); unfold RERRNO, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END; lia.
      - reflexivity.
      - lia. }
    cbv beta. intros ms4 (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & m4
                          & -> & MU4 & WM4 & MI4 & STK4 & SYS4 & ERR4).
    rewrite (ret_pc_even S_O_RET_OPEN) by (unfold S_O_RET_OPEN; cbn; lia).
    rewrite SPDR in MU4, STK4. rewrite EA in ERR4. unfold TrampSysStmt.errno_ivl in MU4. rewrite EA in MU4.
    pose proof (wmono_trans psegsS _ _ _ WM1 WM4) as WM14.
     
    assert (MUc : munch ([(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 - 32, ac_sp F - 336)]
                         ++ minvc_sysS.sys_winS) m m4).
    { unfold minvc_sysS.sys_winS. cbn [app].
      refine (munch_trans _ _ _ _ (munch_weaken _ _ _ _ _ MU1) (munch_weaken _ _ _ _ _ MU4)).
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & _).
        split; [exact X1| split; [exact X4| exact I]].
      - intros x Hx. cbn [outside app] in Hx |- *. destruct Hx as (X1 & X2 & X3 & X4 & _).
        split; [exact X2| split; [exact X3| split; [exact X4| exact I]]]. }
    assert (STH4 : stk psegsS m4 (ac_sp F - 336) (ac_sp F)).
    { eapply (stk_transport_disjoint psegsS); [exact STH1| exact MU4| exact WM4|].
      cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO.
      first [ (clear - ALO ARS AL ATR AB47; unfold S_TR_FRAME in *; split; [lia| split; [lia| split; [lia| exact I]]])
            | (split; [lia| split; [lia| split; [lia| exact I]]]) | (match goal with |- ?G => idtac "STH4_LEFT" G end; fail 1) ]. }
    assert (ST4 : stk psegsS m4 (ac_lo F) (ac_sp F)) by exact (stk_merge psegsS m4 (ac_lo F) (ac_sp F - 336) (ac_sp F) STK4 STH4 ltac:(lia)).
    assert (V4 : VAT psegsS m4 (ac_sp F + S_V_OFF) c2).
    { unfold VAT in *. eapply (rw_cells_transport psegsS); [exact V1| exact MU4| exact WM4|].
      cbn [disjoint_from app]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF.
      first [ (clear - ALO ARS AL ATR AB47; unfold S_TR_FRAME in *; split; [lia| split; [lia| split; [lia| exact I]]])
            | (split; [lia| split; [lia| split; [lia| exact I]]]) | (match goal with |- ?G => idtac "V4_LEFT" G end; fail 1) ]. }
    assert (D3A : d_arena d3 = d_arena d) by (transitivity (d_arena d2); [unfold d3; destruct d2; reflexivity| rewrite FA2; exact FA1]).
    assert (D3H : d_h d3 = d_h d) by (transitivity (d_h d2); [unfold d3; destruct d2; reflexivity| rewrite FH2; exact FH1]).
    assert (D3B : d_blocks d3 = d_blocks d) by (transitivity (d_blocks d2); [unfold d3; destruct d2; reflexivity| rewrite FB2; exact FB1]).
    assert (D3P : d_prog d3 = d_prog d) by (transitivity (d_prog d2); [unfold d3; destruct d2; reflexivity| rewrite FP2; exact FP1]).
    assert (D3C : d_cfg d3 = d_cfg d) by (transitivity (d_cfg d2); [unfold d3; destruct d2; reflexivity| rewrite FC2; exact FC1]).
    assert (D3S : d_sched32 d3 = d_sched32 d) by (transitivity (d_sched32 d2); [unfold d3; destruct d2; reflexivity| rewrite FS2; exact FS1]).
    assert (D3N : d_alloc_n d3 = d_alloc_n d) by (transitivity (d_alloc_n d2); [unfold d3; destruct d2; reflexivity| rewrite FN2; exact FN1]).
    assert (D3ST : d_steps d3 = d_steps d) by (transitivity (d_steps d2); [unfold d3; destruct d2; reflexivity| rewrite FST2; exact FST1]).
    assert (D3O : d_out_bytes d3 = d_out_bytes d) by (transitivity (d_out_bytes d2); [unfold d3; destruct d2; reflexivity| rewrite FO2; exact FO1]).
    assert (D3T : d_t d3 = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e').
    { transitivity (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) s') e');
        [unfold d3; destruct d2; reflexivity| rewrite FT2, FT1; reflexivity]. }
    assert (PWS : pws c2 = pws c) by (unfold c2, c1; destruct c; reflexivity).
    assert (CAR : mv_arena c2 = mv_arena c) by (unfold c2, c1; destruct c; reflexivity).
    assert (CHH : mv_h c2 = mv_h c) by (unfold c2, c1; destruct c; reflexivity).
    assert (LR4 : librep m4 d3 (pws c2) LA LBL).
    { rewrite PWS. apply (LR_TSYS m m4 d d3 (pws c) LA LBL s' e' LR D3H D3B D3A D3T); [| clear - ER; lia].
      intros a Ha. apply MUc.
      assert (AR : 0 <= a < ATOP /\ (a < AddrPS.img_lo \/ AddrPS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
      { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
        - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5).
          clear - Hr R1 R4 R5 AL. lia.
        - apply PA_fr_lib.In_lib_arena in Hb.
          pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                        ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5).
          clear - Hr R1 R4 R5 AL. lia. }
      rewrite wa_unsigned by (clear - AR AL; unfold PDSL_STATICS in AR; pose proof ATOP_hi; lia).
      unfold minvc_sysS.sys_winS. cbn [outside app].
      unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS, S_V_OFF in *.
      destruct AR as [[A1 A2]|A3]; repeat split; try exact I;
        first [ (clear - A1 A2 ALO ARS AL; lia) | (clear - A3 ALO ARS AL; lia) | lia
              | (match goal with |- ?G => idtac "LR4_LEFT" G end; fail 1)]. }
    assert (MC3 : MemInvSc librep hp F d3 st m4 c2).
    { eapply (minvc_sysS.minvc_sysS librep hp F d d3 st m m4
                [(ac_sp F + S_V_OFF + 16, ac_sp F + S_V_OFF + 24); (ac_sp F - 336 - 32, ac_sp F - 336)] c c2 LA LBL s' e' AOK NL).
      all: first [ exact MUc | exact WM14 | exact MI4 | exact ST4 | exact SYS4 | exact ERR4 | exact V4 | exact LR4
                 | exact D3A | exact D3H | exact D3T | exact D3B | exact D3P | exact D3C | exact D3S | exact D3N | exact D3ST
                 | exact CAR | exact CHH
                 | exact (vm_rel_t33 hp _ _ d2 c2 _ REL2) | exact (vm_wf_t33 d2 _ (vm_wf_chd33 d1 (vm_wf_chd33 d WF)))
                 | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold S_V_OFF; lia)
                 | (match goal with |- ?G => idtac "MC3_LEFT" G end; fail 1) ]. }
     
    assert (PRV4 : presS F (winVS F) m m4).
    { apply (presS_of_munch_out33 F _ _ m m4 MUc WM14). intros a Ha HC.
      unfold minvc_sysS.sys_winS. cbn [app outside].
      unfold pclientS in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
      - unfold winVS, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_DS_FRAME, S_V_OFF in *.
        repeat split; try exact I;
          first [ (clear - H1 H2 ALO ARS AL; lia) | lia | (match goal with |- ?G => idtac "PRV4_A" G end; fail 1)].
      - pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
        unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, S_V_OFF in *.
        repeat split; try exact I;
          first [ (clear - Hr R1 R4 R5 ALO ARS AL; lia) | lia | (match goal with |- ?G => idtac "PRV4_B" G end; fail 1)].
      - unfold PRELRO_LO, GLOBALS_TOP in H1.
        repeat split; try exact I;
          first [ (clear - H1 ALO ARS AL ATR AB47; unfold S_V_OFF in *; lia)
                | (intros X; apply H2; unfold plib_wS; left;
                   unfold PLIB_W_LO, PLIB_W_HI, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *; clear - H1 X; lia)
                | (intros X; apply H2; unfold plib_wS; right; left; unfold ralloc_static; right; left; exact X)
                | (unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *; clear - H1; lia)
                | (unfold S_V_OFF in *; lia)
                | (match goal with |- ?G => idtac "PRV4_C" G end; fail 1) ]. }
     
    assert (PC1 : d_pc d1 <= d_fe d1).
    { pose proof (mf_chd33 d PC0) as M1. fold d1 in M1. pose proof (mf_pc _ _ _ M1) as MP1. pose proof (mf_fe _ _ _ M1) as MQ1.
      clear - MP1 MQ1 PC0. lia. }
    assert (MF3 : mf (0 + 0 + 0) d d3).
    { pose proof (mf_chd33 d PC0) as M1. fold d1 in M1. pose proof (mf_chd33 d1 PC1) as M2. fold d2 in M2.
      eapply mf_trans; [eapply mf_trans; [exact M1| exact M2| lia| lia]| | lia| lia].
      apply mf_t33. pose proof (mf_pc _ _ _ M2) as MP2. pose proof (mf_fe _ _ _ M2) as MQ2.
      pose proof (mf_pc _ _ _ M1) as MP1. pose proof (mf_fe _ _ _ M1) as MQ1. clear - MP1 MQ1 MP2 MQ2 PC0 PC1. lia. }
    assert (PC3 : d_pc d3 <= d_fe d3)
      by (pose proof (mf_pc _ _ _ MF3) as X1; pose proof (mf_fe _ _ _ MF3) as X2; clear - X1 X2 PC0; lia).
    assert (DI3 : dinv d3) by (apply dinv_t33; apply dinv_chd33; apply dinv_chd33; exact DI).
    assert (RRg : -2^31 <= r < 2^31) by (destruct RR as [-> | RR]; unfold SysState.FD_BASE, SysState.NFD in *; lia).
     
    clear - LR_FRAME LR_VM LR_KINDS LR_BYTES LR_ZSTRM TW note_siteGS HPUT KFILE_FD
            AOK A16 ALO ARS ATR AB47 INB PKC AL RM1 RM2 RM3 ND SPD16 FRM SV LOC LSV XK
            MC3 PRV4 ERR4 D3O D3N MF3 PC3 DI3 RR ER EOK FBR ACR B1R B2R RRg.
     
    destruct (Z.ltb_spec r 0) as [RN|RP].
    -  
      eapply (s33_err _ r e' m4 FR fc); [lia| lia| exact ERR4|].
      apply evt_done.
      try rewrite (proj2 (Z.ltb_lt r 0) RN).
      match goal with |- context [znote _ _ ?L] => change L with (fdopen_lineS acc (Z.land b2 63) r e') end.
      pose proof (astat33 (Z.of_N acc) (Z.land b2 63) r e' y16 y17 ACR FBR RRg ltac:(clear - ER; lia)) as ASTAT.
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d3 st m4 c2 FMT_fdopenS (fdopen_lineS acc (Z.land b2 63) r e')
                  [PA_u (Z.of_N acc); PA_u (Z.land b2 63); PA_i r; PA_i e'] S_FMT_OPEN [] []);
          first [ exact AOK| exact MC3| exact FRM| exact SPD16| (apply rw_cells_nilG; lia)
                | (apply line_fdopenS; lia)
                | (apply fdopen_lineS_len; exact FBR) | (apply fdopen_lineS_bytes; exact FBR)
                | exact ASTAT
                | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
                | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG; lia)
                | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
                | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia)
                | (rewrite D3O; lia)
                | lia
                | (match goal with |- ?G => idtac "S33_NOTE_N_LEFT" G end; fail 1) ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & mN & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      apply implMD_ret.
      rewrite (ret_pc_even S_O_RET_NOTE_E) by (unfold S_O_RET_NOTE_E; cbn; lia).
      eapply s33_errdone.
      apply evt_done.
      assert (PRV6 : presS F (winVS F) m mN) by (eapply PA_fr_lib.presS_trans; [exact PRV4| exact PR6]).
      assert (SV6 : rw_cells psegsS mN (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [exact SV| exact PRV6| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
      assert (LOC6 : rw_cells psegsS mN (ac_sp F - 336) [Cells.CB 232 loc]).
      { eapply (rw_cells_presSG F (winVS F)); [exact LOC| exact PRV6| unfold S_DS_FRAME; lia|].
        intros q Hq X. cbn [cells_size csize Nat.add] in Hq. unfold winVS, S_V_OFF in *. lia. }
      assert (PRA6 : presS F (winArmS F) m mN) by (eapply presS_monoG; [exact PRV6| intros q X; left; exact X]).
      pose proof (fdopen_lineS_len acc (Z.land b2 63) r e' FBR) as LL.
      assert (MF6 : mf (0 + 0 + 0 + 1) d (note_siteGS.vnote_d_S true (fdopen_lineS acc (Z.land b2 63) r e') d3)).
      { eapply mf_trans; [exact MF3| apply PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM6|]. split; [unfold DSL_LIBERR; lia|].
      split; [eexists; exact MC6|].
      split; [exact SV6|]. split; [exact LOC6|]. split; [exact PRA6|].
      eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      pose proof (EOK RP) as E'0. subst e'.
      assert (RFD : SysState.FD_BASE <= r < SysState.FD_BASE + SysState.NFD) by (destruct RR as [-> | RR]; [lia| exact RR]).
      assert (RFD' : 0 <= r < 2^31 - 1) by (unfold SysState.FD_BASE, SysState.NFD in RFD; lia).
      eapply (s33_ok _ r m4 FR fc); [lia|].
      apply evt_done.
      try rewrite (proj2 (Z.ltb_ge r 0) RP).
      match goal with |- context [znote _ _ ?L] => change L with (fdopen_lineS acc (Z.land b2 63) r 0) end.
      pose proof (astat33 (Z.of_N acc) (Z.land b2 63) r 0 y16 y17 ACR FBR RRg ltac:(clear - RRg; lia)) as ASTAT.
      eapply implMD_bind.
      { eapply (note_siteGS librep hp LR_FRAME LR_VM TW F (ac_sp F - 336) d3 st m4 c2 FMT_fdopenS (fdopen_lineS acc (Z.land b2 63) r 0)
                  [PA_u (Z.of_N acc); PA_u (Z.land b2 63); PA_i r; PA_i 0] S_FMT_OPEN [] []);
          first [ exact AOK| exact MC3| exact FRM| exact SPD16| (apply rw_cells_nilG; lia)
                | (apply line_fdopenS; lia)
                | (apply fdopen_lineS_len; exact FBR) | (apply fdopen_lineS_bytes; exact FBR)
                | exact ASTAT
                | (match goal with |- Pf_iface.fmt_static _ _ = true => vm_compute; reflexivity end)
                | (match goal with |- fp_calls _ _ _ = [] => vm_compute; reflexivity end)
                | (change (u64s []) with (cells_bytes []); apply rw_cells_bytes_at; apply rw_cells_nilG; lia)
                | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
                | (match goal with |- context [zlength ?l] => change (zlength l) with 0 end; unfold S_V_OFF; lia)
                | (rewrite D3O; lia)
                | lia
                | (match goal with |- ?G => idtac "S33_NOTE_P_LEFT" G end; fail 1) ]. }
      cbv beta. intros [] d6 st6 ms6 PO6.
      destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & mN & -> & FRM6 & Ed6
                       & MC6 & FC6 & PR6 & MU6 & WM6).
      cbn [snd] in Ed6, MC6. subst d6.
      set (l1 := fdopen_lineS acc (Z.land b2 63) r 0) in *.
      pose proof (fdopen_lineS_len acc (Z.land b2 63) r 0 FBR) as LL. fold l1 in LL.
      set (d6 := note_siteGS.vnote_d_S true l1 d3) in *.
      lazymatch type of MC6 with MemInvSc _ _ _ _ _ _ ?c6 => set (cN := c6) in * end.
      assert (MF6 : mf (0 + 0 + 0 + 1) d d6).
      { eapply mf_trans; [exact MF3| apply PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
      assert (DI6 : dinv d6) by (apply PA_model.vnote_d_dinv; [lia| rewrite D3O; lia| exact DI3]).
      assert (PC6 : d_pc d6 <= d_fe d6) by (pose proof (mf_pc _ _ _ MF6); pose proof (mf_fe _ _ _ MF6); lia).
      assert (AN6 : d_alloc_n d6 = d_alloc_n d).
      { destruct (PA_model.vnote_d_same true l1 d3) as (_ & _ & _ & _ & _ & _ & _ & N6 & _).
        unfold d6. rewrite N6. exact D3N. }
      assert (TK6 : d_alloc_n d6 + GzCloseM.GZCLOSE_TICKS_S < 2^31)
        by (rewrite AN6; unfold GzCloseM.GZCLOSE_TICKS_S; clear - RM2; lia).
      assert (PRV6 : presS F (winVS F) m mN) by (eapply PA_fr_lib.presS_trans; [exact PRV4| exact PR6]).
      rewrite (ret_pc_even S_O_RET_NOTE) by (unfold S_O_RET_NOTE; cbn; lia).
      apply PA_fr_lib.implM_prefix'.
      eapply (s33_hput _ r mN FR6 fc6); [exact RFD'|].
      apply evt_done.
       
      destruct (proj1 (MemInvSc_NL librep hp F d6 st6 mN cN) MC6) as (LA6 & LBL6 & NL6 & LR6).
      pose proof NL6 as (_ & _ & _ & _ & _ & HP6 & _).
      assert (MCP : MemInvSc (fun m d ps LA LBL => librep m d ps LA LBL
                       /\ (forall j, (j < 16)%N -> h_p (nthN j (d_h d) h_empty) <> None ->
                             ~ (exists fd', h_p (nthN j (d_h d) h_empty) = Some (ZO_fd fd')) -> nthN j ps 0 <> r + 1))
                       hp F d6 st6 mN cN).
      { apply (proj2 (MemInvSc_NL _ hp F d6 st6 mN cN)). exists LA6, LBL6. split; [exact NL6|]. cbv beta.
        split; [exact LR6|].
        eapply (fd_word_apart33 _ _ mN d6 _ LA6 LBL6 r LR6 HP6). unfold SysState.FD_BASE, SysState.NFD in RFD; lia. }
       
      assert (LOCL6 : GzLocaleP.LOCALE_OK psegsS mN (Z_to_bv 64 RATP)).
      { apply (ExitKitP.LOCALE_OK_magreeP (pclientS F (winVS F)) m mN).
        - exact PRV6.
        - intros a Ha. right; right.
          pose proof (ExitKitP.exit_kit_cells_imgP a (or_intror (or_intror Ha))) as (I1 & I2 & I3 & I4 & I5).
          split; [clear - Ha I1; unfold ExitKitP.locale_tlsP, RATP, PRELRO_LO, GLOBALS_TOP in *; lia|].
          unfold plib_wS. intros [X|[X|[X|X]]]; [exact (I2 X)| exact (I3 X)| exact (I4 X)| exact (I5 X)].
        - exact (proj2 (proj2 XK)). }
      assert (HDP : hput_siteS.HPUT_DEPTH_S <= 65536) by (apply Z.leb_le; vm_compute; reflexivity).
      eapply implMD_bind.
      { eapply (HPUT _ F d6 st6 mN cN K_FD (ZO_fd r) (r + 1) r (ac_sp F - 336) []).
        1: exact (KFILE_FD r RFD ltac:(unfold SysState.FD_BASE, SysState.NFD in RFD; lia)).
        all: first [ exact AOK | exact MCP | exact DI6 | exact SPD16 | exact LOCL6 | exact TK6
                   | exact FC6 | exact FRM6
                   | (apply rw_cells_nilG; lia)
                   | (unfold S_DS_FRAME; cbn [cells_size Z.of_nat]; lia) | (unfold S_DS_FRAME; lia)
                   | (clear - HDP ARS; unfold S_DS_FRAME in *; lia)
                   | reflexivity
                   | (intros g Eg; discriminate Eg)
                   | (unfold S_O_RET_HPUT; rewrite unsigned_lit by (cbn; lia); cbn; reflexivity)
                   | ((unfold hbytes_ok, hput_eS; cbn; intros bs1 [Hb|Hb]; discriminate Hb))
                   | lia
                   | (match goal with |- ?G => idtac "S33_HPUT_LEFT" G end; fail 1) ]. }
      cbv beta. intros slot d7 st7 ms7 PO7. unfold hput_siteS.hput_postS in PO7. cbv beta iota in PO7.
      destruct PO7 as (ra7 & v0 & v1 & v2 & b0' & b1' & b2' & b3' & b4' & b5' & b6' & b7' & v3 & v4 & v5 & v6 & FR7 & fc7 & m7 & dk & c7
                       & -> & FC7 & MC7 & FRM7 & PR67 & Eslot & KFG & DIK & Ed7 & DI7 & SLT & PWv).
      apply implMD_ret.
      rewrite (ret_pc_even S_O_RET_HPUT) by (unfold S_O_RET_HPUT; cbn; lia).
      eapply s33_done.
      apply evt_done.
      assert (PRV7 : presS F (winVS F) m m7) by (eapply PA_fr_lib.presS_trans; [exact PRV6| exact PR67]).
      assert (SV7 : rw_cells psegsS m7 (ac_sp F - 336 + S_DS_SAVES_OFF) (map C8 sv)).
      { eapply (rw_cells_presSG F (winVS F)); [exact SV| exact PRV7| unfold S_DS_SAVES_OFF, S_DS_FRAME; lia|].
        intros q Hq X. rewrite cells_size_map_C8G, LSV in Hq. unfold winVS, S_V_OFF, S_DS_SAVES_OFF in *. lia. }
      assert (LOC7 : rw_cells psegsS m7 (ac_sp F - 336) [Cells.CB 232 loc]).
      { eapply (rw_cells_presSG F (winVS F)); [exact LOC| exact PRV7| unfold S_DS_FRAME; lia|].
        intros q Hq X. cbn [cells_size csize Nat.add] in Hq. unfold winVS, S_V_OFF in *. lia. }
      assert (PRA7 : presS F (winArmS F) m m7) by (eapply presS_monoG; [exact PRV7| intros q X; left; exact X]).
      pose proof (u8DS_mf33 d6 PC6) as M2.
      set (d1u := snd (u8DS d6)) in *.
      assert (PC1u : d_pc d1u <= d_fe d1u) by (rewrite (mf_fe _ _ _ M2); exact (proj2 (mf_pc _ _ _ M2))).
      assert (M3' : mf 0 d1u (hclr slot d1u)) by (unfold hclr; apply sd_h_mf33; apply mf_refl; [lia| exact PC1u]).
      pose proof (kill_gz_mf33 (hclr slot d1u) dk KFG PC1u) as M3.
      assert (MF7 : mf (0 + 0 + 0 + 1 + (0 + (0 + GZCLOSE_TICKS_S))) d d7).
      { rewrite Ed7. apply sd_h_mf33. eapply mf_trans; [exact MF6| | lia| unfold GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M2| | lia| unfold GZCLOSE_TICKS_S; lia].
        eapply mf_trans; [exact M3'| exact M3| lia| unfold GZCLOSE_TICKS_S; lia]. }
      unfold arm_postS.
      do 31 eexists. split; [reflexivity|].
      split; [exact FC7|]. split; [unfold DSL_OK; lia|].
      split; [eexists; exact MC7|].
      split; [exact SV7|]. split; [exact LOC7|]. split; [exact PRA7|].
      eapply mf_arm_frame; [exact MF7| unfold ARM_OUT_MAX, ARM_NOTES_MAX, GZCLOSE_TICKS_S; lia].
  Qed.

   
  Theorem S_A33_proof : S_A33.S_A33_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof.
    unfold S_A33.S_A33_stmt.
    eapply ArmBudS.arm_stmtSxB_of0; [exact fd_open_S_core | exact BK33S | exact BKK33S].
  Qed.
End Arm33S.
