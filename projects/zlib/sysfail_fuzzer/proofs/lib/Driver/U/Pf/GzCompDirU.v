(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep Mem RunConst FP Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzStateS GzWrite_m GzErrorS GzRunFacts
  GzWriteRun StrError.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzWriteS GzOpenS TrampSysStmt TrampSysStmtS
  StrErrorStmt GzCallP GzStateP GzDpostSeqP ZliftSKitP GzDeflCallS GzBmapLawsP GzStrKeptRoP GzRheapGapP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzWalkKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS StrErrorStmtSU GzOpenSU GzRheapGapU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Gz_compWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require GZ_ERRNO_NONNULL_lawSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import GzCompModelU.
Import ListNotations.
Open Scope Z_scope.

Module GW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzWriteS.
Module GO := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzOpenS.
Module GOU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzOpenSU.
Module TS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.TrampSysStmt.
Module SEU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.StrErrorStmtSU.
Module GC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzCallP.
Module GSP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzStateP.
Module GS := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.
Module WM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWrite_m.
Module ZH := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.ZHooksS.
Module ZK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.ZliftSKitP.
Module WR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzWriteRun.
Module KIT := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf.GzWalkKitP.
Module CU := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf.Gz_compWalkSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module LM := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Module DRA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.DrvAgree.
Module SCP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.SysCellsP.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
Local Notation wz z := (Z_to_bv 64 z).

 
 
Definition errtab_bytes : list byte :=
  map (fun i => match seg_rom psegsUS (LM.wa (AddrUS.d_errmsgstr + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
      (seq 0 (Z.to_nat (AddrUS.dz_errmsgstr + 8))).
Lemma errtab_ro_b : ro_bytes_b psegsUS AddrUS.d_errmsgstr errtab_bytes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma errtab_len : length errtab_bytes = Z.to_nat (AddrUS.dz_errmsgstr + 8).
Proof. unfold errtab_bytes. rewrite length_map, length_seq. reflexivity. Qed.
Lemma errtab_ro : LM.ro_bytes psegsUS AddrUS.d_errmsgstr errtab_bytes.
Proof. exact (ro_bytes_b_sound psegsUS _ _ errtab_ro_b). Qed.
Lemma errtab_addr : forall x, AddrUS.d_errmsgstr <= x < AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr + 8 ->
  LM.ro_addr psegsUS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx.
  assert (Hi : (Z.to_nat (x - AddrUS.d_errmsgstr) < length errtab_bytes)%nat) by (rewrite errtab_len; lia).
  destruct (nth_error errtab_bytes (Z.to_nat (x - AddrUS.d_errmsgstr))) as [b|] eqn:E.
  - pose proof (LM.ro_bytes_nth psegsUS _ _ _ _ errtab_ro E) as (_ & R).
    rewrite Z2Nat.id in R by lia. replace (AddrUS.d_errmsgstr + (x - AddrUS.d_errmsgstr)) with x in R by ring.
    exact R.
  - apply nth_error_None in E. lia.
Qed.
Definition errtab_slack (a : Z) : list byte := firstn 8 (skipn (Z.to_nat (a - AddrUS.d_errmsgstr)) errtab_bytes).
Lemma errtab_slack_len : forall a, AddrUS.d_errmsgstr <= a <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
  length (errtab_slack a) = 8%nat.
Proof.
  intros a Ha. unfold errtab_slack. rewrite length_firstn, length_skipn, errtab_len. lia.
Qed.
Lemma errtab_slack_ro : forall a, AddrUS.d_errmsgstr <= a -> LM.ro_bytes psegsUS a (errtab_slack a).
Proof.
  intros a Ha. unfold errtab_slack. apply ro_bytes_firstn.
  pose proof (ro_bytes_skipn psegsUS (Z.to_nat (a - AddrUS.d_errmsgstr)) _ _ errtab_ro) as H.
  rewrite Z2Nat.id in H by lia. replace (AddrUS.d_errmsgstr + (a - AddrUS.d_errmsgstr)) with a in H by ring. exact H.
Qed.
 
Definition cormsg_bytes : list byte :=
  map (fun i => match seg_rom psegsUS (LM.wa (AddrUS.a_gz_comp_1 + Z.of_nat i)) with Some b => b | None => Z_to_bv 8 0 end)
      (seq 0 47).
Lemma cormsg_ro_b : ro_bytes_b psegsUS AddrUS.a_gz_comp_1 cormsg_bytes = true.
Proof. vm_compute. reflexivity. Qed.
Lemma cormsg_ro : LM.ro_bytes psegsUS AddrUS.a_gz_comp_1 cormsg_bytes.
Proof. exact (ro_bytes_b_sound psegsUS _ _ cormsg_ro_b). Qed.
Lemma cormsg_len : length cormsg_bytes = 47%nat.
Proof. unfold cormsg_bytes. rewrite length_map, length_seq. reflexivity. Qed.
Lemma cormsg_len38 : length WM.MSG_CORRUPT = 38%nat.
Proof. reflexivity. Qed.
Lemma cormsg_text_b : map bv_unsigned (firstn 39 cormsg_bytes) = WM.MSG_CORRUPT ++ [0].
Proof. vm_compute. reflexivity. Qed.
Lemma cormsg_text : firstn 39 cormsg_bytes = map (Z_to_bv 8) (WM.MSG_CORRUPT ++ [0]).
Proof.
  rewrite <- cormsg_text_b, map_map.
  rewrite (map_ext (fun b => Z_to_bv 8 (bv_unsigned b)) (fun b => b))
    by (intros b; apply bv_eq; rewrite Z_to_bv_unsigned; apply bv_wrap_small; apply bv_unsigned_in_range).
  symmetry. apply map_id.
Qed.
Lemma cormsg_chars : Forall (fun c => 0 < c < 256) WM.MSG_CORRUPT.
Proof.
  assert (H : forallb (fun c => (0 <? c) && (c <? 256)) WM.MSG_CORRUPT = true) by (vm_compute; reflexivity).
  apply Forall_forall. intros c Hc. pose proof (proj1 (forallb_forall _ _) H c Hc) as Hc'.
  apply andb_prop in Hc' as [H1 H2]. apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia.
Qed.
Lemma cormsg_bounds : 0 < AddrUS.a_gz_comp_1 /\ AddrUS.a_gz_comp_1 + 47 <= 2^47.
Proof. split; [vm_compute; reflexivity| vm_compute; discriminate]. Qed.
Lemma cormsg_addr : forall x, AddrUS.a_gz_comp_1 <= x < AddrUS.a_gz_comp_1 + 47 ->
  LM.ro_addr psegsUS (Z_to_bv 64 x) = true.
Proof.
  intros x Hx.
  assert (Hi : (Z.to_nat (x - AddrUS.a_gz_comp_1) < length cormsg_bytes)%nat) by (rewrite cormsg_len; lia).
  destruct (nth_error cormsg_bytes (Z.to_nat (x - AddrUS.a_gz_comp_1))) as [b|] eqn:E.
  - pose proof (LM.ro_bytes_nth psegsUS _ _ _ _ cormsg_ro E) as (_ & R).
    rewrite Z2Nat.id in R by lia. replace (AddrUS.a_gz_comp_1 + (x - AddrUS.a_gz_comp_1)) with x in R by ring.
    exact R.
  - apply nth_error_None in E. lia.
Qed.
 
Lemma rw_cells_not_ro : forall (m : mem) (A : Z) (cs : list cell) (x : Z),
  rw_cells psegsUS m A cs -> LM.mem_inv psegsUS m -> A <= x < A + Z.of_nat (cells_size cs) ->
  LM.ro_addr psegsUS (Z_to_bv 64 x) = false.
Proof.
  intros m A cs x (_ & (_ & _ & W)) MI Hx.
  pose proof (W (x - A) ltac:(lia)) as V. replace (A + (x - A)) with x in V by ring. unfold LM.wa in V.
  destruct (m (Z_to_bv 64 x)) eqn:E; [exact (MI _ _ E)| exact (LM.wview_not_ro psegsUS m _ V E)].
Qed.

 
Lemma comp_eloc_leaf : forall (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
     : word),
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (wz (bv_unsigned x4 + -164)) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20
                        x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         F (ret_pc x1) fc None m (seg_rom psegsUS)) ->
  evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26
                        x27 x28 x29 x30 x31)
         F (wz AddrUS.f___errno_location) fc None m (seg_rom psegsUS)).
Proof.
  intros until x31. intros K.
  do 3 zstep.
  exact K.
Qed.

 
Section CompWriteCallU.
  Variable SYS_B : Z.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt psegsUS SYS_B AddrUS.f_tramp_sys_write.

  Lemma comp_wcall_at : forall (R : Z) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (s : SysState.sysS) (errv : word) (fd n : Z) (src : list byte) (lo : Z)
      (sp gp tp x5 x6 x7 x8 x9 a1 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= R < 2^64 -> R mod 2 = 0 ->
    TS.sys_cells psegsUS SYS_B m s ->
    rw_cells psegsUS m (errno_addr tp) [C4 errv] ->
    stk psegsUS m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - TS.WRITE_DEPTH ->
    -2^31 <= fd < 2^31 -> 0 <= n < 2^64 ->
    (bv_unsigned a1 <> 0 -> bytes_at psegsUS m (bv_unsigned a1) src /\ length src = Z.to_nat (TS.write_src_len n)) ->
    mem_inv psegsUS m ->
    (errno_addr tp + 4 <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= errno_addr tp) ->
    (TS.SYS_END SYS_B <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= TS.PLAN_TAB SYS_B) ->
    (TS.SYS_END SYS_B <= errno_addr tp \/ errno_addr tp + 4 <= TS.PLAN_TAB SYS_B) ->
    (bv_unsigned a1 <> 0 ->
       (bv_unsigned a1 + TS.write_src_len n <= TS.PLAN_TAB SYS_B \/ TS.SYS_END SYS_B <= bv_unsigned a1) /\
       (bv_unsigned a1 + TS.write_src_len n <= bv_unsigned sp - TS.WRITE_DEPTH \/ bv_unsigned sp <= bv_unsigned a1) /\
       (bv_unsigned a1 + TS.write_src_len n <= errno_addr tp \/ errno_addr tp + 4 <= bv_unsigned a1)) ->
    164 <= bv_unsigned tp ->
    (let '(r, e', s') := SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0) in
     forall (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word) (m' : mem),
       FR.munch [(bv_unsigned sp - TS.WRITE_DEPTH, bv_unsigned sp); (TS.PLAN_TAB SYS_B, TS.SYS_END SYS_B);
                 (errno_addr tp, errno_addr tp + 4)] m m' ->
       FR.wmono psegsUS m m' -> mem_inv psegsUS m' -> stk psegsUS m' lo (bv_unsigned sp) ->
       TS.sys_cells psegsUS SYS_B m' s' -> rw_cells psegsUS m' (errno_addr tp) [C4 (wz e')] ->
       evt psegsUS Q (MS (mkR (wz R) sp gp tp t0 t1 t2 x8 x9 (wz r) b1 b2 b3 b4 b5 b6 b7 x18 x19 x20 x21 x22
                              x23 x24 x25 x26 x27 t3 t4 t5 t6)
                       F (wz R) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR (wz R) sp gp tp x5 x6 x7 x8 x9 (wz fd) a1 (wz n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23
                           x24 x25 x26 x27 x28 x29 x30 x31)
                   F (wz AddrUS.f_tramp_sys_write) fc None m (seg_rom psegsUS)).
  Proof.
    intros R Q m F fc s errv fd n src lo sp gp tp x5 x6 x7 x8 x9 a1 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25
           x26 x27 x28 x29 x30 x31 RR R2 SC EC ST LO FR NR SRC MI S1 S2 S3 S4 TPR K.
    pose proof (H_WRITE (wz R) sp gp tp x5 x6 x7 x8 x9 (wz fd) a1 (wz n) x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                  x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m s errv fd n src lo SC EC ST LO eq_refl FR eq_refl NR SRC MI
                  S1 S2 S3 S4 TPR) as HW.
    destruct (SysState.sys_write s (bv_unsigned errv) fd (map bv_unsigned src) n (bv_unsigned a1 =? 0)) as [[r e'] s'].
    eapply evt_cut; [exact HW|].
    intros ms' (t0 & t1 & t2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3 & t4 & t5 & t6 & m' & E & MU & WM & MI' & ST' & SC' & EC').
    subst ms'.
    replace (ret_pc (Z_to_bv 64 R)) with (Z_to_bv 64 R) by (symmetry; apply ret_pc_even; [lia| exact R2]).
    exact (K t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 m' MU WM MI' ST' SC' EC').
  Qed.
End CompWriteCallU.

 
Section CompStrCallU.
  Hypothesis H_STRERR : SEU.strerrorSU_stmt.

  Lemma comp_scall_at : forall (R : Z) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32) (e : Z)
      (L c : word)
      (sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 <= R < 2^64 -> R mod 2 = 0 ->
    a0 = wz e -> -2^31 <= e < 2^31 -> 48 <= bv_unsigned tp ->
    ro_cells psegsUS m (bv_unsigned tp - 48) [C8 L] -> ro_cells psegsUS m (bv_unsigned L + 40) [C8 c] ->
    mem_inv psegsUS m ->
    (forall b0 b1 b2 : word,
       AddrUS.d_errmsgstr <= bv_unsigned b0 ->
       bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
       bytes_at psegsUS m (bv_unsigned b0) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
       evt psegsUS Q (MS (mkR (wz R) sp gp tp x5 x6 x7 x8 x9 b0 b1 b2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                              x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (wz R) fc None m (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR (wz R) sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
                   F (wz AddrUS.f_strerror) fc None m (seg_rom psegsUS)).
  Proof.
    intros R Q m F fc e L c sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 RR R2 HA HE HT RL RC MI K.
    pose proof (H_STRERR (wz R) sp gp tp x5 x6 x7 x8 x9 a0 a1 a2 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22
                  x23 x24 x25 x26 x27 x28 x29 x30 x31 F fc m e L c HA HE HT RL RC MI) as HS.
    eapply evt_cut; [exact HS|].
    intros ms' (b0 & b1 & b2 & E & B1 & B2 & BA). subst ms'.
    replace (ret_pc (Z_to_bv 64 R)) with (Z_to_bv 64 R) by (symmetry; apply ret_pc_even; [lia| exact R2]).
    exact (K b0 b1 b2 B1 B2 BA).
  Qed.
End CompStrCallU.

Section GzCompPathsU.
  Context {rc : runConstT}.
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
   
  Variable D T : Z.
  Hypothesis HD_WRITE : 176 <= D.    
  Hypothesis HT_ERR : GO.GZERROR_TICKS <= T.

  #[local] Notation Lof d LBL := (bmapS (DState.d_blocks d) LBL).

  Hypothesis GZ_RHEAP_BELOW : @GC.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis FDH : GSP.GZ_DEFREP_HEAP_FRAME psegsUS gz_defrep.
  Hypothesis FIH : GSP.GZ_INFREP_HEAP_FRAME psegsUS gz_infrep.
  Hypothesis GZ_RHEAP_FRAME : @GC.GZ_RHEAP_FRAME rc psegsUS RHEAP.
  Hypothesis GZ_RAUXV_FRAME : @GC.GZ_RAUXV_FRAME rc psegsUS rauxv_okS.
  Hypothesis GZ_SCHED_FRAME : GC.GZ_SCHED_FRAME psegsUS sched_rep sched_fp.
  Hypothesis GZ_SCHED_BELOW : @GC.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis GZ_RPRES_STK : @GC.GZ_RPRES_STK rc psegsUS rpresS.
  Hypothesis GZ_RPRES_WEAKEN : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis BMAP_IN : GC.BMAP_IN bmapS.
  Hypothesis GZ_PRELRO_FRAME : @GC.GZ_PRELRO_FRAME rc psegsUS prelro0S.
  Hypothesis TLSB0 : @GC.GZ_TLS_BELOW rc RATPS.
  Hypothesis GZ_RPRES_TRANS : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis GZ_RPRES_LIST : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis GZ_RPRES_CLIENT : GC.GZ_RPRES_CLIENT psegsUS rpresS rclientS.
  Hypothesis GZ_RCLIENT_ABOVE : GC.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis GZ_PRELRO_RPRES : GC.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis GZ_TLS_CLIENT : GC.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis GZ_RPRES_BLK : GC.GZ_RPRES_BLK psegsUS rpresS.
  Hypothesis GZ_HEAP_APART_XSYS : GC.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis GZ_RHEAP_DISJ : @GC.GZ_RHEAP_DISJ RHEAP.
  Hypothesis GZ_RHEAP_TLS0 : GC.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis GZ_RHEAP_TSYS : GC.GZ_RHEAP_TSYS psegsUS SYS_B RHEAP RATPS.
  Hypothesis GZ_RAUXV_TSYS : GC.GZ_RAUXV_TSYS psegsUS SYS_B RHEAP rauxv_okS RATPS.
  Hypothesis GZ_RPRES_X : @GC.GZ_RPRES_X rc psegsUS rpresS.
  Hypothesis GZ_SCHED_APART_TSYS : GC.GZ_SCHED_APART_TSYS SYS_B sched_fp RATPS.
  Hypothesis GZ_SCHED_DSTATE : GC.GZ_SCHED_DSTATE sched_rep.
  Hypothesis GZ_TSYS_BELOW : @GC.GZ_TSYS_BELOW rc SYS_B RATPS.
  Hypothesis GZ_RHEAP_POS : GC.GZ_RHEAP_POS RHEAP.
  Hypothesis H_WRITE : TS.tramp_sys_write_stmt psegsUS SYS_B AddrUS.f_tramp_sys_write.
  Hypothesis H_STRERR : SEU.strerrorSU_stmt.

  #[local] Abbreviation cpre := (@GC.gz_call_pre rc psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GC.gz_call_post psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).

   
  Variable str_out : Z -> Z -> Prop.
  Variable GZERROR_STACK_S : Z.
  Hypothesis GZERR_DEPTH : 0 <= GZERROR_STACK_S /\ GZERROR_STACK_S + 96 <= D.
  Hypothesis GZ_STR_OUT_RO : forall a n, 0 <= n ->
    (forall x, a <= x < a + n -> LM.ro_addr psegsUS (Z_to_bv 64 x) = true) -> str_out a n.
  Hypothesis GZ_RHEAP_NOT_RO : forall (st : PState) (LB : list block) (m : mem) (a : Z),
    RHEAP st LB m -> GC.gz_in_blks LB a -> LM.ro_addr psegsUS (Z_to_bv 64 a) = false.
  Hypothesis GZ_BMAP_KEEP : GC.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis GZ_BMAP_LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
  Hypothesis GZ_RHEAP_NODUP : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.
   
  Hypothesis H_ERR : @GOU.gz_error_spec_sU_stmtD rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrUS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
   
  Hypothesis GZ_RHEAP_GAP : GzRheapGapU.GZ_RHEAP_GAP RHEAP.

   
  Lemma comp_fields : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    rw_cells psegsUS m (p + 40) [C4 (wz (GS.gz_size g))]
    /\ rw_cells psegsUS m (p + 64) [C4 (wz (GS.gz_direct g))]
    /\ rw_cells psegsUS m (p + 144) [C4 (wz (GS.gz_avail_in g))]
    /\ GS.gz_ranges g.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 7 CL ltac:(cbn; lia)) as C40.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 11 CL ltac:(cbn; lia)) as C64.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 27 CL ltac:(cbn; lia)) as C144.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C40, C64, C144.
    cbn [Nat.add] in C40, C64, C144.
    split; [exact C40|]. split; [exact C64|]. split; [exact C144| exact RG].
  Qed.
   
  Lemma comp_gzfp_below : forall (st : PState) (m : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst) (a : Z),
    RHEAP st (LB ++ LBL) m -> GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    GSP.gzfp (Lof d LBL) p g a -> 0 <= a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st m d LB LBL p g a HR (MD & REP & HV & WI & (NDB & HINB & HINJ)) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _ & _ & _ & _ & RG & RS & BF & MDx & APT).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
  Qed.
   
  Lemma comp_gzfp_listed : forall (m : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst) (a : Z),
    GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    GSP.gzfp (Lof d LBL) p g a -> GC.gz_in_blks (LB ++ LBL) a.
  Proof.
    intros m d LB LBL p g a (MD & REP & HV & WI & (NDB & HINB & HINJ)) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _ & _ & _ & _ & RG & RS & BF & MDx & APT).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
  Qed.
   
  Lemma comp_whandle_keep : forall (st : PState) (m m' : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst),
    RHEAP st (LB ++ LBL) m -> GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    FR.wmono psegsUS m m' -> (forall a, 0 <= a < ATOP -> m' (wa a) = m (wa a)) ->
    GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof using FDH FIH GZ_RHEAP_BELOW.
    intros st m m' d LB LBL p g HR WH WMo AG.
    assert (AGF : forall a, GSP.gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; exact (comp_gzfp_below st m d LB LBL p g a HR WH Ha)).
    pose proof WH as (MD & REP & HV & WI & HIN).
    split; [exact MD|]. split; [exact (GSP.gzrep_agree _ _ _ m m' _ _ p g FDH FIH REP WMo (fun b _ => eq_refl) AGF)|].
    split; [exact HV|]. split; [| exact HIN].
    destruct WI as (WK & NI). split; [exact WK|].
    intros SZ. destruct (NI SZ) as (b & s & k & Ein & Lk & C).
    exists b, s, k. split; [exact Ein|]. split; [exact Lk|].
    apply (GSP.rw_cells_agree psegsUS m m' (p + 136) _ C WMo). intros a Ha. apply AGF. left.
    cbn [cells_size csize GSP.c8] in Ha. lia.
  Qed.
  

  Lemma comp_gzrep_dirdone : forall (m m' : mem) (L : N -> option block) (p X136 : Z) (n : GS.gzptr) (g : GS.gzst),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_strm g = GS.GzNoStrm -> GS.gz_out g = None ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 76) [C4 (wz 0)] -> rw_cells psegsUS m' (p + 136) [C8 (wz X136)] ->
    rw_cells psegsUS m' (p + 144) [C4 (wz 0)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p
      (GS.gz_set_avail_in 0 (GS.gz_set_next_in n (GS.gz_set_again 0 g))).
  Proof.
    intros m m' L p X136 n g REP WM SN ON AG C76 C136 C144.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    assert (AGO : forall b k a, In b (GSP.gz_owned g) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
                    m' (wa a) = m (wa a)).
    { intros b k a Hb Hk Ha. pose proof (APT b k Hb Hk) as Hap.
      apply AG; [| clear - Ha Hap; lia| clear - Ha Hap; lia].
      right. exists b, k. split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Ha]]].
      unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [contradiction| right; exact Hb]. }
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, X136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: firstn 11 (skipn 15 cs0) ++ nth 26 cs0 (CB 0 [])
                         :: nth 27 cs0 (CB 0 []) :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ C4 (wz 0) :: firstn 11 (skipn 15 cs0) ++ C8 (wz X136) :: C4 (wz 0)
                         :: skipn 28 cs0) by reflexivity end.
      apply (cells_upd3 psegsUS m m' p 76 136 148 _ _ _ _ _ _ (C4 (wz 0)) (C8 (wz X136)) (C4 (wz 0)) CL WM
               eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C76.
      - exact C136.
      - change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8. replace (p + 136 + 8) with (p + 144) by lia. exact C144. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_dirdone g n RG)|].
    split.
    { destruct RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
      split; [exact Hpb|]. split.
      { destruct Hpb as (k & Hk & HA & Hn). apply (GSP.rw_cells_agree psegsUS m m' pa _ Hpc WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO _ k a (GSP.in_owned_path g) Hk). lia. }
      split.
      { unfold GSP.msg_ok in *. cbn [GS.gz_msg GS.gz_err GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        destruct (GS.gz_msg g) as [|mb ms] eqn:EM; [exact Hmsg|].
        destruct Hmsg as (HE & HB & HC). split; [exact HE|]. split; [exact HB|].
        destruct HB as (k & Hk & HA & Hn). apply (GSP.rw_cells_agree psegsUS m m' ma _ HC WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO mb k a (GSP.in_owned_msg g mb ms EM) Hk). lia. }
      split.
      { intros HB. destruct (Hbuf HB) as (BI & BO).
        assert (IL : GS.gz_in_live (GS.gz_set_avail_in 0 (GS.gz_set_next_in n (GS.gz_set_again 0 g))) = (0, 0))
          by (destruct n; reflexivity).
        rewrite IL. cbn [fst snd]. split.
        - apply (GSP.buf_ok_agree psegsUS m m' L _ ia 0 0 (GSP.buf_ok_empty psegsUS m L _ ia _ _ BI) WM).
          intros b s k a Eo Hk Ha. exact (AGO b k a (GSP.in_owned_in g b s Eo) Hk Ha).
        - cbn [GS.gz_out GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite ON. exact I. }
      unfold GSP.gz_strm_ok. cbn [GS.gz_strm GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite SN.
      exact I. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
  

  Lemma comp_gzrep_dir : forall (m m' : mem) (L : N -> option block) (p q k v X136 : Z) (n : GS.gzptr) (g : GS.gzst)
      (bi : N) (bsi : list Z) (kb : block),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_strm g = GS.GzNoStrm -> GS.gz_out g = None ->
    GS.gz_next_in g = GS.GpBuf q -> GS.gz_in g = Some (bi, bsi) -> L bi = Some kb ->
    n = GS.GpBuf (q + k) -> 0 <= k <= GS.gz_avail_in g -> GS.gz_s32 v ->
    (GS.gz_avail_in g - k <> 0 -> X136 = blk_addr kb + (q + k)) ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 76) [C4 (wz v)] -> rw_cells psegsUS m' (p + 136) [C8 (wz X136)] ->
    rw_cells psegsUS m' (p + 144) [C4 (wz (GS.gz_avail_in g - k))] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p
      (GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in n (GS.gz_set_again v g))).
  Proof.
    intros m m' L p q k v X136 n g bi bsi kb REP WM SN ON NIQ GIN LB NE KR HV HX AG C76 C136 C144. subst n.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    assert (AGO : forall b k0 a, In b (GSP.gz_owned g) -> L b = Some k0 -> blk_addr k0 <= a < blk_addr k0 + blk_size k0 ->
                    m' (wa a) = m (wa a)).
    { intros b k0 a Hb Hk Ha. pose proof (APT b k0 Hb Hk) as Hap.
      apply AG; [| clear - Ha Hap; lia| clear - Ha Hap; lia].
      right. exists b, k0. split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Ha]]].
      unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb]. }
    destruct RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
     
    assert (BU : GSP.gz_bufs g = true).
    { destruct (GSP.gz_bufs g) eqn:EB; [reflexivity|].
      destruct (BF eq_refl) as (I0 & _). rewrite GIN in I0. discriminate I0. }
    destruct (Hbuf BU) as (BI & _). rewrite GIN in BI.
    pose proof BI as ((k' & Lk' & HA' & Hn') & _). rewrite LB in Lk'. injection Lk' as <-.
    set (g' := GS.gz_set_avail_in (GS.gz_avail_in g - k) (GS.gz_set_next_in (GS.GpBuf (q + k)) (GS.gz_set_again v g))).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, X136, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: firstn 11 (skipn 15 cs0) ++ nth 26 cs0 (CB 0 [])
                         :: nth 27 cs0 (CB 0 []) :: skipn 28 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if GS.gz_avail_in g' =? 0 then X136 else GSP.gz_ptr_val ia (GS.gz_next_in g')) = C8 (wz X136)).
      { unfold g'. cbn [GS.gz_avail_in GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GSP.c8].
        destruct (Z.eqb_spec (GS.gz_avail_in g - k) 0) as [Z0|Z0]; [reflexivity|].
        cbn [GSP.gz_ptr_val]. rewrite (HX Z0), HA'. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ C4 (wz v) :: firstn 11 (skipn 15 cs0)
                         ++ GSP.c8 (if GS.gz_avail_in g' =? 0 then X136 else GSP.gz_ptr_val ia (GS.gz_next_in g'))
                         :: C4 (wz (GS.gz_avail_in g - k)) :: skipn 28 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd3 psegsUS m m' p 76 136 148 _ _ _ _ _ _ (C4 (wz v)) (C8 (wz X136)) (C4 (wz (GS.gz_avail_in g - k)))
               CL WM eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (cells_size (skipn 28 cs0))) with 100 in Ha. apply AGS; clear - Ha; lia.
      - exact C76.
      - exact C136.
      - change (Z.of_nat (csize (nth 26 cs0 (CB 0 [])))) with 8. replace (p + 136 + 8) with (p + 144) by lia. exact C144. }
    subst g'.
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_dir g (GS.GpBuf (q + k)) v (GS.gz_avail_in g - k) HV ltac:(clear - KR; lia) RG)|].
    split.
    { split; [exact Hpb|]. split.
      { destruct Hpb as (k0 & Hk & HA & Hn). apply (GSP.rw_cells_agree psegsUS m m' pa _ Hpc WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO _ k0 a (GSP.in_owned_path g) Hk). lia. }
      split.
      { unfold GSP.msg_ok in *. cbn [GS.gz_msg GS.gz_err GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        destruct (GS.gz_msg g) as [|mb ms] eqn:EM; [exact Hmsg|].
        destruct Hmsg as (HE & HB & HC). split; [exact HE|]. split; [exact HB|].
        destruct HB as (k0 & Hk & HA & Hn). apply (GSP.rw_cells_agree psegsUS m m' ma _ HC WM).
        intros a Ha. cbn [cells_size csize] in Ha. apply (AGO mb k0 a (GSP.in_owned_msg g mb ms EM) Hk). lia. }
      split.
      { intros HB. split.
        - assert (ILV : GS.gz_in_live g = (q, q + GS.gz_avail_in g)
                        \/ (GS.gz_avail_in g = 0 /\ GS.gz_in_live g = (0, 0))).
          { unfold GS.gz_in_live. rewrite NIQ. destruct (Z.eqb_spec (GS.gz_avail_in g) 0) as [A0|A0];
              [right; split; [exact A0| reflexivity]| left; reflexivity]. }
          cbn [GS.gz_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite GIN.
          unfold GS.gz_in_live. cbn [GS.gz_next_in GS.gz_avail_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
          refine (GSP.buf_ok_agree psegsUS m m' L _ ia _ _ _ WM _).
          + destruct (Z.eqb_spec (GS.gz_avail_in g - k) 0) as [Z0|Z0]; cbn [fst snd].
            * exact (GSP.buf_ok_empty psegsUS m L _ ia _ _ BI).
            * destruct ILV as [IL|(A0 & _)]; [| exfalso; clear - A0 KR Z0; lia].
              rewrite IL in BI. cbn [fst snd] in BI.
              apply (GSP.buf_ok_sub psegsUS m L _ ia _ _ _ _ BI); clear - KR; lia.
          + intros b s k0 a Eo Hk Ha. injection Eo as <- <-.
            exact (AGO bi k0 a (GSP.in_owned_in g bi bsi GIN) Hk Ha).
        - cbn [GS.gz_out GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite ON. exact I. }
      unfold GSP.gz_strm_ok. cbn [GS.gz_strm GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again]. rewrite SN.
      exact I. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
  

  Lemma comp_gzrep_wout : forall (m m' : mem) (L : N -> option block) (p v : Z) (g : GS.gzst) (b : N) (os : list Z)
      (q : Z) (kout : block) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_out g = Some (b, os) -> L b = Some kout -> GS.gz_next_out g = GS.GpBuf q -> GS.gz_next g <= v <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 8 <= a < p + 16) -> ~ (p + 76 <= a < p + 80) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 8) [C8 (wz (blk_addr kout + v))] -> rw_cells psegsUS m' (p + 76) [C4 (wz 0)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_next v (GS.gz_set_again 0 g)).
  Proof.
    intros m m' L p v g b os q kout z ds REP WM GW SZ ES EO LK EQ VR AG HX8 HX76.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 8 <= a < p + 16) -> ~ (p + 76 <= a < p + 80) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
     
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    pose proof RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
    destruct (Hbuf BU) as [BIN BOUT]. rewrite EO in BOUT.
    pose proof BOUT as ((ko & Lko & Ako & Nko) & _).
    rewrite LK in Lko. injection Lko as <-. subst oa.
    set (g' := GS.gz_set_next v (GS.gz_set_again 0 g)).
    exists pa, ma, ia, (blk_addr kout), (blk_addr kout + v), st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 2 cs0 ++ nth 2 cs0 (CB 0 []) :: firstn 11 (skipn 3 cs0) ++ nth 14 cs0 (CB 0 [])
                         :: skipn 15 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g' else blk_addr kout + v)
                   = C8 (wz (blk_addr kout + v)))
        by (destruct (GSP.gz_next_live g'); reflexivity).
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 2 cs0 ++ GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g'
                                                 else blk_addr kout + v)
                         :: firstn 11 (skipn 3 cs0) ++ C4 (wz 0) :: skipn 15 cs0) by reflexivity end.
      rewrite CX.
      apply (cells_upd2 psegsUS m m' p 8 76 _ _ _ _ _ (C8 (wz (blk_addr kout + v))) (C4 (wz 0)) CL WM
               eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 2 cs0 (CB 0 [])))) with 8 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 15 cs0))) with 168 in Ha. apply AGS; clear - Ha; lia.
      - exact HX8.
      - exact HX76. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_wout g v RG)|].
    split.
    { apply (GSP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m' L p g g' pa ma ia (blk_addr kout));
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia (blk_addr kout) FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H8. apply Hw. unfold GSP.gz_state_w. lia.
        + intros H76. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_next GS.gz_set_again GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
  

  Lemma comp_gzrep_bufr : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (b : N) (os : list Z)
      (q : Z) (kout : block) (z : ZIface.zstrm) (ds : DeflateState.deflate_state),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_out g = Some (b, os) -> L b = Some kout -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_ranges (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))) ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 8 <= a < p + 16) -> ~ (p + 160 <= a < p + 172) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 8) [C8 (wz (blk_addr kout))] ->
    rw_cells psegsUS m' (p + 160) [C8 (wz (blk_addr kout))] ->
    rw_cells psegsUS m' (p + 168) [C4 (wz (GS.gz_size g))] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p
      (GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))).
  Proof.
    intros m m' L p g b os q kout z ds REP WM GW SZ ES EO LK EQ RG' AG HX8 HX160 HX168.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 8 <= a < p + 16) -> ~ (p + 160 <= a < p + 172) ->
                    m' (wa a) = m (wa a)) by (intros a Ha; apply AG; left; exact Ha).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    pose proof RS as (Hpb & Hpc & Hmsg & Hbuf & Hs).
    destruct (Hbuf BU) as [BIN BOUT]. rewrite EO in BOUT.
    pose proof BOUT as ((ko & Lko & Ako & Nko) & _).
    rewrite LK in Lko. injection Lko as <-. subst oa.
    set (g' := GS.gz_set_next 0 (GS.gz_set_next_out (GS.GpBuf 0) (GS.gz_set_avail_out (GS.gz_size g) g))).
    assert (HD : GSP.gz_has_def g' = true).
    { change (GSP.gz_has_def g') with (GSP.gz_has_def g). unfold GSP.gz_has_def. rewrite ES. reflexivity. }
    exists pa, ma, ia, (blk_addr kout), (blk_addr kout), st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 2 cs0 ++ nth 2 cs0 (CB 0 []) :: firstn 26 (skipn 3 cs0) ++ nth 29 cs0 (CB 0 [])
                         :: nth 30 cs0 (CB 0 []) :: skipn 31 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g' else blk_addr kout)
                   = C8 (wz (blk_addr kout))).
      { destruct (GSP.gz_next_live g'); [| reflexivity].
        change (GS.gz_next g') with 0. rewrite Z.add_0_r. reflexivity. }
      assert (CN : GSP.c8 (if GSP.gz_has_def g' then GSP.gz_ptr_val (blk_addr kout) (GS.gz_next_out g') else no)
                   = C8 (wz (blk_addr kout))).
      { rewrite HD. change (GS.gz_next_out g') with (GS.GpBuf 0). cbn [GSP.gz_ptr_val]. rewrite Z.add_0_r.
        reflexivity. }
      assert (CA : GSP.c4 (GSP.pick (GSP.gz_has_def g') (GS.gz_avail_out g') ao) = C4 (wz (GS.gz_size g))).
      { rewrite HD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 2 cs0 ++ GSP.c8 (if GSP.gz_next_live g' then blk_addr kout + GS.gz_next g'
                                                 else blk_addr kout)
                         :: firstn 26 (skipn 3 cs0)
                         ++ GSP.c8 (if GSP.gz_has_def g' then GSP.gz_ptr_val (blk_addr kout) (GS.gz_next_out g') else no)
                         :: GSP.c4 (GSP.pick (GSP.gz_has_def g') (GS.gz_avail_out g') ao) :: skipn 31 cs0)
          by reflexivity end.
      rewrite CX, CN, CA.
      apply (cells_upd3 psegsUS m m' p 8 160 172 _ _ _ _ _ _ (C8 (wz (blk_addr kout))) (C8 (wz (blk_addr kout)))
               (C4 (wz (GS.gz_size g))) CL WM eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 2 cs0 (CB 0 [])))) with 8 in Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (cells_size (skipn 31 cs0))) with 76 in Ha. apply AGS; clear - Ha; lia.
      - exact HX8.
      - exact HX160.
      - change (Z.of_nat (csize (nth 29 cs0 (CB 0 [])))) with 8. replace (p + 160 + 8) with (p + 168) by lia.
        exact HX168. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact RG'|].
    split.
    { apply (GSP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m' L p g g' pa ma ia (blk_addr kout));
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia (blk_addr kout) FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H8. apply Hw. unfold GSP.gz_state_w. lia.
        + intros H160. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_next GS.gz_set_next_out GS.gz_set_avail_out GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES. simpl. left. reflexivity. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
  

  Lemma comp_gzrep_reset1 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 104) [C4 (wz 1)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_reset 1 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 104 <= a < p + 108) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite GW; reflexivity).
    set (g' := GS.gz_set_reset 1 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 20 cs0 ++ nth 20 cs0 (CB 0 []) :: skipn 21 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) = C4 (wz 1)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 20 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_reset g') rs) :: skipn 21 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 psegsUS m m' p 104 _ _ _ (C4 (wz 1)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 20 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 21 cs0))) with 140 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_reset g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H104. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_reset GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
   
  Lemma comp_gzrep_again1 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 76) [C4 (wz 1)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_again 1 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 76 <= a < p + 80) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    set (g' := GS.gz_set_again 1 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 14 cs0 ++ nth 14 cs0 (CB 0 []) :: skipn 15 cs0) by reflexivity.
      rewrite E1 in CL.
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 14 cs0 ++ GSP.c4 (GS.gz_again g') :: skipn 15 cs0) by reflexivity end.
      change (GSP.c4 (GS.gz_again g')) with (C4 (wz 1)).
      apply (cells_upd1 psegsUS m m' p 76 _ _ _ (C4 (wz 1)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 14 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 15 cs0))) with 168 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_again1 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H76. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_again GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
   
  Lemma comp_gzrep_finish1 : forall (m m' : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (q : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> FR.wmono psegsUS m m' ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_strm g = GS.GzDef z ds -> GS.gz_next_out g = GS.GpBuf q ->
    GS.gz_next g <= q ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a)) ->
    rw_cells psegsUS m' (p + 108) [C4 (wz 1)] ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m' L p (GS.gz_set_finish 1 g).
  Proof.
    intros m m' L p g z ds q REP WM GW ES EQ NQ AG HX.
    destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & LP1 & LP2 & LZ1 & LZ2 & RG & RS & BF & MD & APT).
    assert (AGS : forall a, p <= a < p + 248 -> ~ (p + 108 <= a < p + 112) -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; left; exact Ha).
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite GW; reflexivity).
    set (g' := GS.gz_set_finish 1 g).
    exists pa, ma, ia, oa, nx, st, jk, hw, ef, rs, fn, ni, no, ao, pad1, pad2, zr1, zr2.
    split; [exact BS|]. split.
    { match type of CL with rw_cells _ _ _ ?cs => set (cs0 := cs) in CL end.
      assert (E1 : cs0 = firstn 21 cs0 ++ nth 21 cs0 (CB 0 []) :: skipn 22 cs0) by reflexivity.
      rewrite E1 in CL.
      assert (CX : GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) = C4 (wz 1)).
      { change (GSP.gz_rd g') with (GSP.gz_rd g). rewrite RD. reflexivity. }
      match goal with |- rw_cells _ _ _ ?cs =>
        replace cs with (firstn 21 cs0 ++ GSP.c4 (GSP.pick (negb (GSP.gz_rd g')) (GS.gz_finish g') fn) :: skipn 22 cs0)
          by reflexivity end.
      rewrite CX.
      apply (cells_upd1 psegsUS m m' p 108 _ _ _ (C4 (wz 1)) CL WM eq_refl eq_refl).
      - intros a Ha. apply AGS; clear - Ha; lia.
      - intros a Ha. change (Z.of_nat (csize (nth 21 cs0 (CB 0 [])))) with 4 in Ha.
        change (Z.of_nat (cells_size (skipn 22 cs0))) with 136 in Ha. apply AGS; clear - Ha; lia.
      - exact HX. }
    split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|]. split; [exact LZ2|].
    split; [exact (ranges_finish1 g RG)|].
    split.
    { apply (GSP.gzrest_rewin_out psegsUS gz_defrep gz_infrep m' L p g g' pa ma ia oa);
        [| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity|
           reflexivity| ].
      - apply (GSP.gzrest_munch psegsUS gz_defrep gz_infrep m m' L p g pa ma ia oa FDH FIH RS APT WM).
        intros a Ha Hw. apply AG.
        + destruct Ha as [Ha|(b0 & k0 & Hb & Hk & Hr)]; [left; exact Ha|].
          right. exists b0, k0.
          split; [| split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Hk| exact Hr]]].
          unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
        + intros H108. apply Hw. unfold GSP.gz_state_w. lia.
      - unfold GSP.gz_win_in, GS.gz_out_live, g'.
        cbn [GS.gz_mode GS.gz_set_finish GS.gz_strm GS.gz_next_out GS.gz_next].
        rewrite GW, ES, EQ. simpl. right. lia. }
    split; [exact BF|]. split; [exact MD| exact APT].
  Qed.
  

  Lemma comp_listed_apart : forall (st : PState) (L : list block) (m : mem) (a n : Z),
    RHEAP st L m -> (forall x, a <= x < a + n -> GC.gz_in_blks L x) -> 0 < n ->
    forall c l, (c = errno_addr (Z_to_bv 64 RATPS) /\ l = 4) \/ (c = TS.PLAN_TAB SYS_B /\ l = TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) ->
    a + n <= c \/ c + l <= a.
  Proof using GZ_HEAP_APART_XSYS.
    intros st L m a n HR HB Hn c l Hc.
    destruct (Z_le_gt_dec (a + n) c) as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec (c + l) a) as [H'|H']; [right; exact H'|]. exfalso.
    assert (Hl : 0 < l) by (destruct Hc as [(_ & ->)|(_ & ->)]; [lia| unfold TS.SYS_END, TS.PLAN_TAB; lia]).
    set (x := Z.max a c).
    apply (GZ_HEAP_APART_XSYS st L m x HR (HB x ltac:(unfold x; lia))).
    unfold GC.gz_xsys. destruct Hc as [(-> & ->)|(-> & ->)]; [right; left| left]; unfold x; lia.
  Qed.
   
  Lemma comp_notx_apart : forall (tp : word) (a n : Z),
    (forall x, a <= x < a + n -> ~ GC.gz_xsys SYS_B sched_fp tp x) -> 0 < n ->
    forall c l, (c = errno_addr tp /\ l = 4) \/ (c = TS.PLAN_TAB SYS_B /\ l = TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) ->
    a + n <= c \/ c + l <= a.
  Proof.
    intros tp a n HX Hn c l Hc.
    destruct (Z_le_gt_dec (a + n) c) as [H|H]; [left; exact H|].
    destruct (Z_le_gt_dec (c + l) a) as [H'|H']; [right; exact H'|]. exfalso.
    assert (Hl : 0 < l) by (destruct Hc as [(_ & ->)|(_ & ->)]; [lia| unfold TS.SYS_END, TS.PLAN_TAB; lia]).
    set (x := Z.max a c).
    apply (HX x ltac:(unfold x; lia)).
    unfold GC.gz_xsys. destruct Hc as [(-> & ->)|(-> & ->)]; [right; left| left]; unfold x; lia.
  Qed.
  

  Lemma comp_frame_keep : forall (m m1 : mem) (SP lo : Z), ATOP <= lo -> lo <= SP - 96 ->
    FR.munch [(SP + -96, SP)] m m1 -> forall a, 0 <= a < ATOP -> m1 (wa a) = m (wa a).
  Proof.
    intros m m1 SP lo HA HL MU a Ha.
    apply (GzDpostSeqP.munch1_word (SP + -96) SP m m1 MU). rewrite LM.wa_unsigned by (pose proof (@ATOP_hi rc); lia). lia.
  Qed.
   
  Lemma comp_wnext_store :
    forall (ra sp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell) (m2 m3 : mem) (d2 : DS),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) ->
      FR.munch [(p + 8, p + 16)] m2 m3 -> FR.wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
      cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B /\
      rw_cells psegsUS m3 (bv_unsigned sp + -96) frame /\ stk psegsUS m3 lo (bv_unsigned sp + -96).
  Proof.
    intros ra sp tp fc0 m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RP XIN XSB P0 PB FR FRS STk MU3 WM3 MI3.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 16) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells psegsUS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0 HD_WRITE GZERR_DEPTH; lia. }
    assert (ST3 : stk psegsUS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn. clear - PB HATOP LOD HD_WRITE GZERR_DEPTH; lia. }
    assert (RPw : cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP). intros a [H|[]]. exact H. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk psegsUS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge psegsUS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    split; [| split; [exact FR3| exact ST3]].
    apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
      [| | | reflexivity| reflexivity| reflexivity| reflexivity].
    - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
      split; [| exact I]. intros Hp. apply Hx2.
      split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
    - apply (SCP.sys_cells_magree psegsUS SYS_B _ m2 m3 _ (munch1_magree psegsUS _ _ m2 m3 MU3 WM3)); [| exact SC2].
      intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
    - apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
      apply AG3; clear - Ha APE TPR TPRg; lia.
  Qed.
   
  Lemma comp_hstore :
    forall (ra sp tp : word) (fc0 fc : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p : Z) (frame : list cell) (m2 m3 : mem) (d2 : DS),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 <= p -> p + 248 <= ATOP ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) ->
      FR.munch [(p + 8, p + 172)] m2 m3 -> FR.wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
      cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc B /\
      rw_cells psegsUS m3 (bv_unsigned sp + -96) frame /\ stk psegsUS m3 lo (bv_unsigned sp + -96).
  Proof.
    intros ra sp tp fc0 fc m0 st0 d0 LB LBL lo B X p frame m2 m3 d2 PRE0 RPw XIN XSB P0 PB FR FRS STk MU3 WM3 MI3.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 8 <= a < p + 172) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells psegsUS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0 HD_WRITE GZERR_DEPTH; lia. }
    assert (ST3 : stk psegsUS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn. clear - PB HATOP LOD HD_WRITE GZERR_DEPTH; lia. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk psegsUS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge psegsUS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    split; [| split; [exact FR3| exact ST3]].
    apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
      [| | | reflexivity| reflexivity| reflexivity| reflexivity].
    - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
      split; [| exact I]. intros Hp. apply Hx2.
      split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
    - apply (SCP.sys_cells_magree psegsUS SYS_B _ m2 m3 _ (munch1_magree psegsUS _ _ m2 m3 MU3 WM3)); [| exact SC2].
      intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
    - apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
      pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
      apply AG3; clear - Ha APE TPR TPRg; lia.
  Qed.
   
  Lemma comp_err_msg : forall (st0 : PState) (m0 m3 : mem) (LB LBL : list block) (sp tp : word)
      (L : N -> option block) (p : Z) (g1 : GS.gzst) (b0 : word) (e : Z),
    RHEAP st0 (LB ++ LBL) m0 -> LM.mem_inv psegsUS m3 ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m3 L p g1 ->
    (forall b k, GS.gz_msg_freed g1 = Some b -> L b = Some k -> In k (LB ++ LBL)) ->
    AddrUS.d_errmsgstr <= bv_unsigned b0 ->
    bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m e)) + 1 <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
    bytes_at psegsUS m3 (bv_unsigned b0) (map (Z_to_bv 8) (StrError.strerror_m e ++ [0])) ->
    GO.cstr psegsUS str_out m3 (bv_unsigned b0) (StrError.strerror_m e) /\ 0 < bv_unsigned b0
    /\ Z.of_nat (length (StrError.strerror_m e)) <= 40
    /\ exists slack : list byte, GO.msg_slack psegsUS m3 (bv_unsigned b0) (StrError.strerror_m e) slack
         /\ GO.kept_ro psegsUS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned b0)
              (Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack))
         /\ GO.msg_avoids_x L p g1 (bv_unsigned b0)
              (Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack))
         /\ bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m e)) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using GZ_RHEAP_NOT_RO GZ_STR_OUT_RO.
    intros st0 m0 m3 LB LBL sp tp L p g1 b0 e HR MI REP FB B1 B2 BA.
    pose proof (strerror_len40 e) as S40.
    assert (A0 : 0 < AddrUS.d_errmsgstr) by (vm_compute; reflexivity).
    assert (AE : AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr + 8 <= 2^47) by (vm_compute; discriminate).
    set (s := StrError.strerror_m e) in *. set (a := bv_unsigned b0) in *.
    assert (SLL : length (errtab_slack (a + Z.of_nat (length s) + 1)) = 8%nat) by (apply errtab_slack_len; lia).
    split; [| split; [lia| split; [lia|]]].
    - unfold GO.cstr, GC.cstr_at. split; [exact BA| split; [apply strerror_chars|]].
      apply GZ_STR_OUT_RO; [lia|]. intros x Hx. apply errtab_addr. lia.
    - exists (errtab_slack (a + Z.of_nat (length s) + 1)).
      split; [| split; [| split]].
      + unfold GO.msg_slack. split.
        * apply (LM.ro_bytes_at psegsUS m3 _ _ MI); [lia| rewrite SLL; lia|].
          apply errtab_slack_ro. lia.
        * rewrite SLL. pose proof (Z.mod_pos_bound (- (a + Z.of_nat (length s) + 1)) 8 ltac:(lia)). lia.
      + unfold GO.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply errtab_addr.
        rewrite SLL in Hx. lia.
      + unfold GO.msg_avoids_x. intros x Hx HX. rewrite SLL in Hx.
        assert (RO : LM.ro_addr psegsUS (Z_to_bv 64 x) = true) by (apply errtab_addr; lia).
        pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & BS & CL & _).
        destruct HX as [HX|[HX|(b & HF & (b' & k & Hb' & Hk & Hr))]].
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * destruct Hb' as [<-|[]].
          rewrite (GZ_RHEAP_NOT_RO st0 (LB ++ LBL) m0 x HR (ex_intro _ k (conj (FB b k HF Hk) Hr))) in RO.
          discriminate RO.
      + rewrite SLL. lia.
  Qed.
   
  Lemma comp_cor_msg : forall (st0 : PState) (m0 m3 : mem) (LB LBL : list block) (sp tp : word)
      (L : N -> option block) (p : Z) (g1 : GS.gzst),
    RHEAP st0 (LB ++ LBL) m0 -> LM.mem_inv psegsUS m3 ->
    GSP.gzrep psegsUS gz_defrep gz_infrep m3 L p g1 ->
    (forall b k, GS.gz_msg_freed g1 = Some b -> L b = Some k -> In k (LB ++ LBL)) ->
    GO.cstr psegsUS str_out m3 (bv_unsigned (wz AddrUS.a_gz_comp_1)) WM.MSG_CORRUPT /\ 0 < bv_unsigned (wz AddrUS.a_gz_comp_1)
    /\ Z.of_nat (length WM.MSG_CORRUPT) <= 40
    /\ exists slack : list byte, GO.msg_slack psegsUS m3 (bv_unsigned (wz AddrUS.a_gz_comp_1)) WM.MSG_CORRUPT slack
         /\ GO.kept_ro psegsUS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned (wz AddrUS.a_gz_comp_1))
              (Z.of_nat (length WM.MSG_CORRUPT) + 1 + Z.of_nat (length slack))
         /\ GO.msg_avoids_x L p g1 (bv_unsigned (wz AddrUS.a_gz_comp_1))
              (Z.of_nat (length WM.MSG_CORRUPT) + 1 + Z.of_nat (length slack))
         /\ bv_unsigned (wz AddrUS.a_gz_comp_1) + Z.of_nat (length WM.MSG_CORRUPT) + 1 + Z.of_nat (length slack) <= 2^47.
  Proof using GZ_RHEAP_NOT_RO GZ_STR_OUT_RO.
    intros st0 m0 m3 LB LBL sp tp L p g1 HR MI REP FB.
    pose proof cormsg_bounds as AB.
    rewrite unsigned_lit by (clear - AB; lia).
    rewrite cormsg_len38.
    assert (SLL : length (skipn 39 cormsg_bytes) = 8%nat) by (rewrite length_skipn, cormsg_len; reflexivity).
    split; [| split; [clear - AB; lia| split; [clear; lia|]]].
    - unfold GO.cstr, GC.cstr_at. split; [| split; [exact cormsg_chars|]].
      + assert (BA : bytes_at psegsUS m3 AddrUS.a_gz_comp_1 (map (Z_to_bv 8) (WM.MSG_CORRUPT ++ [0]))).
        { rewrite <- cormsg_text. apply (LM.ro_bytes_at psegsUS m3 _ _ MI);
            [clear - AB; lia| rewrite length_firstn, cormsg_len; clear - AB; lia|].
          apply ro_bytes_firstn. exact cormsg_ro. }
        exact BA.
      + apply GZ_STR_OUT_RO; [clear; lia|]. intros x Hx. apply cormsg_addr. rewrite ?cormsg_len38 in Hx. clear - Hx. lia.
    - exists (skipn 39 cormsg_bytes). rewrite ?cormsg_len38. split; [| split; [| split]].
      + unfold GO.msg_slack. rewrite ?cormsg_len38. split.
        * apply (LM.ro_bytes_at psegsUS m3 _ _ MI);
            [clear - AB; lia| rewrite SLL, ?cormsg_len38; clear - AB; lia|].
          match goal with |- LM.ro_bytes _ ?A _ => replace A with (AddrUS.a_gz_comp_1 + Z.of_nat 39) by (clear; lia) end.
          exact (ro_bytes_skipn psegsUS 39 _ _ cormsg_ro).
        * rewrite SLL. pose proof (Z.mod_pos_bound (- (AddrUS.a_gz_comp_1 + Z.of_nat 38 + 1)) 8 ltac:(clear; lia)). lia.
      + unfold GO.kept_ro, GzStrKeptRoP.gz_str_kept_ro. intros x Hx. right. apply cormsg_addr.
        rewrite SLL in Hx. clear - Hx. lia.
      + unfold GO.msg_avoids_x. intros x Hx HX. rewrite SLL in Hx.
        assert (RO : LM.ro_addr psegsUS (Z_to_bv 64 x) = true) by (apply cormsg_addr; clear - Hx; lia).
        pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & BS & CL & _).
        destruct HX as [HX|[HX|(b & HF & (b' & k & Hb' & Hk & Hr))]].
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * rewrite (rw_cells_not_ro m3 p _ x CL MI ltac:(cbn [GSP.gz_cells cells_size csize GSP.c4 GSP.c8 Nat.add]; lia))
            in RO. discriminate RO.
        * destruct Hb' as [<-|[]].
          rewrite (GZ_RHEAP_NOT_RO st0 (LB ++ LBL) m0 x HR (ex_intro _ k (conj (FB b k HF Hk) Hr))) in RO.
          discriminate RO.
      + rewrite SLL. clear - AB. lia.
  Qed.
   
  Lemma comp_errx_fp : forall (L : N -> option block) (m : mem) (p : Z) (g g1 : GS.gzst) (a : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_msg g1 = GS.gz_msg g -> GS.gz_err g1 = GS.gz_err g ->
    GO.gz_error_x L p g1 a -> GSP.gzfp L p g a.
  Proof.
    intros L m p g g1 a REP EM EE [Ha|[Ha|(b & HF & (b' & k & Hb' & Hk & Hr))]]; [left; lia| left; lia|].
    destruct Hb' as [<-|[]].
    assert (HF0 : GS.gz_msg_freed g = Some b) by (unfold GS.gz_msg_freed in *; rewrite EM, EE in HF; exact HF).
    unfold GS.gz_msg_freed in HF0. destruct (GS.gz_msg g) as [|b0 s0] eqn:Em; [discriminate HF0|].
    destruct (GS.gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF0|]. injection HF0 as HE. subst b0.
    pose proof (GSP.in_owned_msg g b s0 Em) as IO.
    pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & _ & _ & _ & APT).
    right. exists b, k. split.
    - pose proof IO as IO'. unfold GSP.gz_owned in IO'. destruct (GS.gz_blks g); [destruct IO'| right; exact IO'].
    - split; [exact (GSP.owned_not_self L g p b APT BS IO)| split; [exact Hk| exact Hr]].
  Qed.
   
  Lemma comp_err_res : forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g g1 : GS.gzst) (err : Z) (s : list Z)
      (gh0 : ZH.zgS),
    err <> ZIface.Z_MEM_ERROR -> WR.gz_wokwc g1 ->
    (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g1) ->
    GS.gz_avail_in g1 <= GS.gz_avail_in g ->
    forall (g2 : GS.gzst) (gh : ZH.zgS),
      GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err (Some s) gh0 = Prog.MRet (g2, gh) ->
      WR.gz_wokwc g2 /\ (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
      /\ GS.gz_avail_in g2 <= GS.gz_avail_in g.
  Proof.
    intros m d LBL p g g1 err s gh0 NEM W1c W1s A1 g2 gh E.
    destruct (gz_error_h_result g1 err (Some s) _ _ _ E) as (alloc & EG2).
    destruct (gz_error_m_errmsg g1 err s alloc NEM) as (e' & mm & EQ2 & EMM).
    rewrite EQ2 in EG2. subst g2.
    split; [| split].
    - destruct W1c as (WC & XM & XS & XP). exact (conj WC (conj EMM (conj XS XP))).
    - intros WHS. destruct (W1s WHS) as (WK1 & XM & XS & XP). exact (conj WK1 (conj EMM (conj XS XP))).
    - exact A1.
  Qed.
   
  Lemma comp_gzfp_below_r : forall (st : PState) (m : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g : GS.gzst) (a : Z),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    GSP.gzfp L p g a -> 0 <= a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st m L LB LBL p g a HR REP (NDB & HINB & HINJ) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
  Qed.
   
  Lemma comp_gzfp_below_r2 : forall (st : PState) (m mr : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g : GS.gzst) (a : Z),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep psegsUS gz_defrep gz_infrep mr L p g -> GSP.gz_in_heap L g LBL ->
    GSP.gzfp L p g a -> 0 <= a < ATOP.
  Proof using GZ_RHEAP_BELOW.
    intros st m mr L LB LBL p g a HR REP (NDB & HINB & HINJ) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR (in_or_app _ _ _ (or_intror Ik'))) as (A0 & S0 & AB). lia.
  Qed.
  Lemma comp_gzfp_listed_r : forall (m : mem) (L : N -> option block) (LB LBL : list block) (p : Z) (g : GS.gzst) (a : Z),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    GSP.gzfp L p g a -> GC.gz_in_blks (LB ++ LBL) a.
  Proof.
    intros m L LB LBL p g a REP (NDB & HINB & HINJ) FP.
    destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                     & BS & CL & _).
    destruct FP as [Hs | (b & k & Hb & Hne & Lk & Hr)].
    - destruct BS as (k & Lk & Ak & Sk).
      destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
    - destruct (HINB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      exists k. split; [apply in_or_app; right; exact Ik'| lia].
  Qed.
   
  Lemma comp_in_notin_strm : forall g bi si, List.NoDup (GS.gz_blks g) -> GS.gz_in g = Some (bi, si) ->
    ~ In bi (GS.gz_strm_blks (GS.gz_strm g)).
  Proof.
    intros g bi si ND EI H. unfold GS.gz_blks in ND. rewrite EI in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
    apply NoDup_cons_iff in ND. destruct ND as [N _].
    apply N. apply in_or_app. right. apply in_or_app. right. exact H.
  Qed.
  Lemma comp_strm_in_blks : forall g x, In x (GS.gz_strm_blks (GS.gz_strm g)) -> In x (GS.gz_blks g).
  Proof. intros g x H. unfold GS.gz_blks. apply in_or_app. right. apply in_or_app. right. apply in_or_app. right.
    apply in_or_app. right. exact H. Qed.
  

  Lemma comp_inp_below : forall (st : PState) (LB : list block) (m : mem) (L : N -> option block) (p : Z)
      (g : GS.gzst) (z : ZIface.zstrm) (ds : DeflateState.deflate_state) (bi : N) (si : list Z) (ki : block) (q av : Z),
    GSP.gz_in_heap L g LB -> RHEAP st LB m -> GSP.blk_is L (GS.gz_self g) p 248 ->
    GS.gz_strm g = GS.GzDef z ds -> GS.gz_in g = Some (bi, si) -> L bi = Some ki ->
    0 <= q -> 0 <= av -> q + av <= blk_size ki ->
    forall a, blk_addr ki + q - 1 <= a < blk_addr ki + q + av ->
      ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm (p + 136) a
      /\ ~ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_blks L
             (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.LibInvD.def_blks ds) a.
  Proof.
    intros st LB m L p g z ds bi si ki q av GIH RH BIS ES EI LK Q0 A0 QA a Ha.
    pose proof GIH as (ND0 & HIN & INJ).
    assert (ND : List.NoDup (GS.gz_blks g)) by (apply NoDup_ListNoDup; exact ND0).
    pose proof BIS as (ks & Lks & Aks & Nks).
    assert (GAP2 : forall b1 b2 k1 k2, In b1 (GS.gz_blks g) -> In b2 (GS.gz_blks g) -> b1 <> b2 ->
                     L b1 = Some k1 -> L b2 = Some k2 ->
                     blk_addr k1 + blk_size k1 < blk_addr k2 \/ blk_addr k2 + blk_size k2 < blk_addr k1).
    { intros b1 b2 k1 k2 I1 I2 NE L1 L2.
      destruct (HIN b1 I1) as (k1' & L1' & In1). rewrite L1 in L1'. injection L1' as <-.
      destruct (HIN b2 I2) as (k2' & L2' & In2). rewrite L2 in L2'. injection L2' as <-.
      apply (GZ_RHEAP_GAP st LB m k1 k2 RH In1 In2). intros E. exact (NE (INJ b1 b2 k1 k2 I1 I2 L1 L2 E)). }
    assert (IIN : In bi (GS.gz_blks g)) by (unfold GS.gz_blks; rewrite EI; cbn [app]; right; right; left; reflexivity).
    assert (NS : bi <> GS.gz_self g).
    { intros E. unfold GS.gz_blks in ND. rewrite EI in ND. cbn [app] in ND. apply NoDup_cons_iff in ND.
      destruct ND as [N _]. apply N. rewrite <- E. right. left. reflexivity. }
    split.
    - intros FS. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.LibRepP.fp_strm in FS.
      match type of FS with context [Z.of_N ?s] => assert (E112 : Z.of_N s = 112) by reflexivity end.
      rewrite E112 in FS.
      destruct (GAP2 bi (GS.gz_self g) ki ks IIN ltac:(left; reflexivity) NS LK Lks); lia.
    - intros (d & kd & Hd & Ld & Hr).
      assert (DS : In d (GS.gz_strm_blks (GS.gz_strm g))) by (rewrite ES; exact Hd).
      assert (NE : bi <> d) by (intros E; subst d; exact (comp_in_notin_strm g bi si ND EI DS)).
      destruct (GAP2 bi d ki kd IIN (comp_strm_in_blks g d DS) NE LK Ld); lia.
  Qed.
   
  Lemma comp_in_ne_out : forall g bi si b os, List.NoDup (GS.gz_blks g) -> GS.gz_in g = Some (bi, si) ->
    GS.gz_out g = Some (b, os) -> bi <> b.
  Proof.
    intros g bi si b os ND EI EO E. subst b. unfold GS.gz_blks in ND. rewrite EI, EO in ND. cbn [app] in ND.
    apply NoDup_cons_iff in ND. destruct ND as [_ ND]. apply NoDup_cons_iff in ND. destruct ND as [_ ND].
    apply NoDup_cons_iff in ND. destruct ND as [N _]. apply N. left. reflexivity.
  Qed.
   
  Lemma comp_cell104 : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> exists c, rw_cells psegsUS m (p + 104) [C4 c].
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & _ & CL & _).
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 20 CL ltac:(cbn; zlia)) as C.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C.
    eexists. exact C.
  Qed.
   
  Lemma comp_rfcells : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GS.gz_mode g = GS.GZ_WRITE ->
    rw_cells psegsUS m (p + 104) [C4 (wz (GS.gz_reset g))] /\ rw_cells psegsUS m (p + 108) [C4 (wz (GS.gz_finish g))].
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 & _ & CL & _)
      MD.
    assert (RD : GSP.gz_rd g = false) by (unfold GSP.gz_rd; rewrite MD; reflexivity).
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 20 CL ltac:(cbn; zlia)) as C1.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 21 CL ltac:(cbn; zlia)) as C2.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C1, C2.
    rewrite RD in C1, C2. cbn [negb GSP.pick] in C1, C2.
    split; [exact C1| exact C2].
  Qed.
   
  Lemma comp_xown_fp : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    forall b0 k a, In b0 (GSP.gz_owned g) -> L b0 = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
    GSP.gzfp L p g a.
  Proof.
    intros m L p g (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                    & BS & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT) b0 k a Hb Lk Hr.
    right. exists b0, k. split.
    - unfold GSP.gz_owned in Hb. destruct (GS.gz_blks g); [destruct Hb| right; exact Hb].
    - split; [exact (GSP.owned_not_self _ _ _ _ APT BS Hb)| split; [exact Lk| exact Hr]].
  Qed.
   
  Lemma comp_wcells : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (z : ZIface.zstrm)
      (ds : DeflateState.deflate_state) (b : N) (os : list Z) (q : Z) (kout : block),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g ->
    GS.gz_mode g = GS.GZ_WRITE -> GS.gz_size g <> 0 -> GS.gz_direct g = 0 -> GS.gz_strm g = GS.GzDef z ds ->
    GS.gz_out g = Some (b, os) -> L b = Some kout -> GS.gz_next_out g = GS.GpBuf q ->
    rw_cells psegsUS m (p + 8) [C8 (wz (blk_addr kout + GS.gz_next g))]
    /\ rw_cells psegsUS m (p + 28) [C4 (wz (GS.gz_fd g))]
    /\ rw_cells psegsUS m (p + 56) [C8 (wz (blk_addr kout))]
    /\ rw_cells psegsUS m (p + 76) [C4 (wz (GS.gz_again g))]
    /\ rw_cells psegsUS m (p + 160) [C8 (wz (blk_addr kout + q))]
    /\ rw_cells psegsUS m (p + 168) [C4 (wz (GS.gz_avail_out g))]
    /\ 0 <= GS.gz_next g <= q /\ q <= WM.zlen os /\ WM.zlen os <= blk_size kout
    /\ length (wsrc g) = Z.to_nat (wno g - wnx g)
    /\ bytes_at psegsUS m (blk_addr kout + GS.gz_next g) (map (Z_to_bv 8) (wsrc g)).
  Proof.
    intros m L p g z ds b os q kout REP MD SZ DR ES EO LK EQ.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (_ & BOUT).
    assert (OLV : GS.gz_out_live g = (GS.gz_next g, q)).
    { unfold GS.gz_out_live. rewrite MD, ES, EQ. reflexivity. }
    rewrite OLV, EO in BOUT. cbn [fst snd] in BOUT.
    destruct BOUT as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & COUT).
    rewrite LK in Lk'. injection Lk' as <-. subst oa.
    assert (NL : GSP.gz_next_live g = true).
    { unfold GSP.gz_next_live, GSP.gz_rd, GSP.gz_bufs. rewrite MD, DR, (proj2 (Z.eqb_neq _ _) SZ). reflexivity. }
    assert (HD : GSP.gz_has_def g = true) by (unfold GSP.gz_has_def; rewrite ES; reflexivity).
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 2 CL ltac:(cbn; zlia)) as C8.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 5 CL ltac:(cbn; zlia)) as C28.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 10 CL ltac:(cbn; zlia)) as C56.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 14 CL ltac:(cbn; zlia)) as C76.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 29 CL ltac:(cbn; zlia)) as C160.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 30 CL ltac:(cbn; zlia)) as C168.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C8, C28, C56, C76, C160, C168.
    cbn [Nat.add] in C8, C28, C56, C76, C160, C168.
    rewrite NL in C8. rewrite HD, EQ in C160. cbn [GSP.gz_ptr_val] in C160. rewrite HD in C168.
    cbn [GSP.pick] in C168.
    assert (WSE : wsrc g = GS.gz_slice os (GS.gz_next g) q).
    { unfold wsrc, wnx, wno, WM.zfirst, WM.zskip, GS.gz_slice. rewrite EQ, EO. cbn [WM.buf_bytes WM.ptr_off].
      reflexivity. }
    destruct (KIT.gzk_cells_split psegsUS m (blk_addr kout) [CB (Z.to_nat (GS.gz_next g)) j1] _ _ COUT)
      as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by zlia.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    split; [exact C8|]. split; [exact C28|]. split; [exact C56|]. split; [exact C76|]. split; [exact C160|].
    split; [exact C168|]. split; [zlia|]. split; [unfold WM.zlen; zlia|]. split; [unfold WM.zlen; zlia|].
    split.
    { rewrite WSE. unfold GS.gz_slice, wno, wnx. rewrite EQ. cbn [WM.ptr_off].
      rewrite length_firstn, length_skipn. zlia. }
    rewrite WSE. exact BAm.
  Qed.
   
  Lemma comp_inb : forall (m : mem) (L : N -> option block) (p : Z) (g : GS.gzst) (ext : list Z) (bi : N)
      (bsi : list Z) (qi : Z) (ki : block),
    GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GS.gz_size g <> 0 ->
    GS.gz_next_in g = GS.GpBuf qi -> GS.gz_in g = Some (bi, bsi) -> L bi = Some ki -> GS.gz_avail_in g <> 0 ->
    bytes_at psegsUS m (blk_addr ki + qi) (map (Z_to_bv 8) (WM.in_src g ext)).
  Proof.
    intros m L p g ext bi bsi qi ki REP SZ NIQ GIN LK AVN.
    pose proof REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _).
    assert (ILV : GS.gz_in_live g = (qi, qi + GS.gz_avail_in g)).
    { unfold GS.gz_in_live. rewrite NIQ.
      replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact AVN). reflexivity. }
    rewrite ILV, GIN in BI. cbn [fst snd] in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & CINa).
    rewrite LK in Lk'. injection Lk' as <-. subst ia.
    destruct (KIT.gzk_cells_split psegsUS m (blk_addr ki) [CB (Z.to_nat qi) j1] _ _ CINa) as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by zlia.
    replace (qi + GS.gz_avail_in g - qi) with (GS.gz_avail_in g) in CMID by ring.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    assert (SRCE : WM.in_src g ext = GS.gz_slice bsi qi (qi + GS.gz_avail_in g)).
    { unfold WM.in_src, WM.zfirst, WM.zskip, GS.gz_slice. rewrite NIQ, GIN. cbn [WM.buf_bytes].
      replace (qi + GS.gz_avail_in g - qi) with (GS.gz_avail_in g) by ring. reflexivity. }
    rewrite SRCE. exact BAm.
  Qed.
   
  Lemma cpre_fc : forall (D T : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc0 fc : bv 32) (lo B : Z) (sp' tp' : word) (LB' LBL' : list block) (X : Z -> Prop) (lo' : Z) (m' : mem)
      (st' : PState) (d' : DS) (m'' : mem) (LBL'' : list block) (B' : Z),
    cpre D T m st d LB LBL ra sp tp fc0 lo B -> cpost sp' tp' LB' LBL' X lo' m' st' d' m'' LBL'' fc B' ->
    cpre D T m st d LB LBL ra sp tp fc lo B.
  Proof.
    intros until B'. intros (DP & (A1 & A2 & A3 & _ & A5)) (_ & (FRM & _) & _).
    exact (conj DP (conj A1 (conj A2 (conj A3 (conj FRM A5))))).
  Qed.
  

  Definition comp_xfacts (m : mem) (p : Z) (g0 g' : GS.gzst) (ext' : list Z) (bi : N) (bsi : list Z) (ki : block)
    (b : N) : Prop :=
    comp_winv g' ext' /\ GS.gz_blks g' = GS.gz_blks g0 /\ GS.gz_in g' = Some (bi, bsi)
    /\ (exists os', GS.gz_out g' = Some (b, os'))
    /\ exists qi', GS.gz_next_in g' = GS.GpBuf qi' /\ rw_cells psegsUS m (p + 136) [C8 (wz (blk_addr ki + qi'))]
                   /\ qi' + GS.gz_avail_in g' <= blk_size ki.
  Lemma comp_xfacts_trans : forall m p g0 g3 g' ext' bi bsi ki b,
    comp_xfacts m p g3 g' ext' bi bsi ki b -> GS.gz_blks g3 = GS.gz_blks g0 -> comp_xfacts m p g0 g' ext' bi bsi ki b.
  Proof.
    intros m p g0 g3 g' ext' bi bsi ki b (W & BL & EI & QX) E. exact (conj W (conj (eq_trans BL E) (conj EI QX))).
  Qed.

   
   
   
   
  Hypothesis GZ_RHEAP_ALIGN : forall (st : PState) (LB : list block) (m : mem) (k : block),
    RHEAP st LB m -> In k LB -> blk_addr k mod 16 = 0.

   
  Lemma comp_state_align : forall (st : PState) (m : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep psegsUS gz_defrep gz_infrep m (Lof d LBL) p g ->
    GSP.gz_in_heap (Lof d LBL) g LBL -> 0 < p /\ p mod 8 = 0.
  Proof using GZ_RHEAP_ALIGN GZ_RHEAP_POS.
    intros st m d LB LBL p g HR REP HIN.
    pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k & Lk & Ak & Sk) & _).
    pose proof HIN as (NDB & HINB & HINJ).
    destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik').
    rewrite Lk in Lk'. injection Lk' as <-.
    assert (IKL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik').
    pose proof (GZ_RHEAP_ALIGN st _ m k HR IKL) as AL.
    pose proof (GZ_RHEAP_POS st _ m k HR IKL) as PO.
    clear - AL PO Ak. split; lia.
  Qed.

   
  Lemma comp_whandle_c_keep : forall (st : PState) (m m' : mem) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst),
    RHEAP st (LB ++ LBL) m -> GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    FR.wmono psegsUS m m' -> (forall a, 0 <= a < ATOP -> m' (wa a) = m (wa a)) ->
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof using FDH FIH GZ_RHEAP_BELOW.
    intros st m m' d LB LBL p g HR WH WMo AG.
    pose proof WH as (MD & REP & HV & WI & HIN).
    assert (AGF : forall a, GSP.gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a))
      by (intros a Ha; apply AG; exact (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha)).
    split; [exact MD|]. split; [exact (GSP.gzrep_agree _ _ _ m m' _ _ p g FDH FIH REP WMo (fun b _ => eq_refl) AGF)|].
    split; [exact HV|]. split; [| exact HIN].
    destruct WI as (WK & NI). split; [exact WK|].
    intros SZ. destruct (NI SZ) as (b & s & k & Ein & Lk & C).
    exists b, s, k. split; [exact Ein|]. split; [exact Lk|].
    apply (GSP.rw_cells_agree psegsUS m m' (p + 136) _ C WMo). intros a Ha. apply AGF. left.
    cbn [cells_size csize GSP.c8] in Ha. lia.
  Qed.

  

  Definition comp_ibk (L : N -> option block) (g : GS.gzst) (m m' : mem) : Prop :=
    forall b s k a, GS.gz_in g = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k ->
      m' (wa a) = m (wa a).
  Definition comp_c_post5 (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (LB LBL : list block) (lo B p : Z)
      (m : mem) (g : GS.gzst) (d : DS) : (Z * GS.gzst * list Z) * DS -> PState -> machine_state -> Prop :=
    fun res st' ms' => let '((r, g', _), d') := res in
      GW.gz_w_post psegsUS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
        (fun m1 d1 LBL1 p1 g1 => GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m1 d1 LBL1 p1 g1
                                 /\ GW.gz_bufkeep (Lof d LBL) (Lof d1 LBL1) g g1
                                 /\ (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
                                     GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m1 d1 LBL1 p1 g1)
                                 /\ GS.gz_avail_in g1 <= GS.gz_avail_in g
                                 /\ (forall q, GS.gz_next_in g = GS.GpBuf q -> GS.gz_size g <> 0 ->
                                       exists q1, GS.gz_next_in g1 = GS.GpBuf q1)
                                 /\ comp_ibk (Lof d LBL) g m m1)
        ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((r, g'), d') st' ms'.

  

  Definition comp_handoff (ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 : word) (lo : Z) (m m1 : mem) (j : list byte) : Prop :=
    FR.munch [(bv_unsigned sp + -96, bv_unsigned sp)] m m1 /\ FR.wmono psegsUS m m1 /\ mem_inv psegsUS m1
    /\ stk psegsUS m1 lo (bv_unsigned sp + -96)
    /\ rw_cells psegsUS m1 (bv_unsigned sp + -96)
         [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

   
  Lemma comp_inblk : forall (st : PState) (m : mem) (L : N -> option block) (LB LBL : list block) (p : Z) (g : GS.gzst)
      (b : N) (s : list Z) (k : block),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    GS.gz_in g = Some (b, s) -> L b = Some k ->
    In b (GS.gz_blks g) /\ In k LBL /\ 0 <= blk_addr k /\ blk_addr k + blk_size k <= ATOP
    /\ (blk_addr k + blk_size k <= p \/ p + 248 <= blk_addr k) /\ b <> GS.gz_self g.
  Proof using GZ_RHEAP_BELOW.
    intros st m L LB LBL p g b s k HR REP HIN Ein Lk.
    pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & _ & _ & _ & APT).
    pose proof (GSP.in_owned_in g b s Ein) as IO.
    assert (IB : In b (GS.gz_blks g)) by (unfold GSP.gz_owned in IO; destruct (GS.gz_blks g); [destruct IO| right; exact IO]).
    destruct (proj1 (proj2 HIN) b IB) as (k' & Lk' & Ik').
    rewrite Lk in Lk'. injection Lk' as <-.
    assert (IKL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ik').
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR IKL) as (KA0 & KS0 & KAB).
    pose proof (APT b k IO Lk) as KAP.
    refine (conj IB (conj Ik' (conj KA0 (conj KAB (conj KAP _))))).
    exact (GSP.owned_not_self L g p b APT BS IO).
  Qed.

   
  Lemma comp_ibk_below : forall (st : PState) (m m' : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g : GS.gzst),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    (forall a, 0 <= a < ATOP -> m' (wa a) = m (wa a)) -> comp_ibk L g m m'.
  Proof using GZ_RHEAP_BELOW.
    intros st m m' L LB LBL p g HR REP HIN AG b s k a Ein Lk Ha.
    destruct (comp_inblk st m L LB LBL p g b s k HR REP HIN Ein Lk) as (_ & _ & KA0 & KAB & _ & _).
    apply AG. clear - Ha KA0 KAB. lia.
  Qed.

   
  Lemma comp_ibk_fp : forall (st : PState) (m m' : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g : GS.gzst),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    (forall a, GSP.gzfp L p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) -> m' (wa a) = m (wa a)) ->
    comp_ibk L g m m'.
  Proof using GZ_RHEAP_BELOW.
    intros st m m' L LB LBL p g HR REP HIN AG b s k a Ein Lk Ha.
    destruct (comp_inblk st m L LB LBL p g b s k HR REP HIN Ein Lk) as (IB & _ & KA0 & KAB & KAP & NS).
    apply AG; [| clear - Ha KAP; lia| clear - Ha KAP; lia].
    right. exists b, k. split; [exact IB|]. split; [exact NS|]. split; [exact Lk| exact Ha].
  Qed.

   
  Lemma comp_keep_byte : forall (st : PState) (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B a : Z),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL) m1 -> tp = Z_to_bv 64 RATPS ->
    0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ X a -> m2 (wa a) = m1 (wa a).
  Proof using GZ_HEAP_APART_XSYS GZ_RPRES_BLK.
    intros st LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B a ((_ & _ & _ & _ & _ & RP & _) & _) RH HTP Ha Hb Hx.
    apply (GZ_RPRES_BLK _ _ _ m1 m2 a RP Ha Hb).
    intros [H|H]; [exact (Hx H)|]. subst tp. exact (GZ_HEAP_APART_XSYS st _ m1 a RH Hb H).
  Qed.

   
  Lemma comp_inblk_not_errx : forall (st : PState) (m : mem) (L : N -> option block) (LB LBL : list block) (p : Z)
      (g g1 : GS.gzst) (b : N) (s : list Z) (k : block) (a : Z),
    RHEAP st (LB ++ LBL) m -> GSP.gzrep psegsUS gz_defrep gz_infrep m L p g -> GSP.gz_in_heap L g LBL ->
    GS.gz_msg g1 = GS.gz_msg g -> GS.gz_err g1 = GS.gz_err g ->
    GS.gz_in g = Some (b, s) -> L b = Some k -> blk_addr k <= a < blk_addr k + blk_size k -> ~ GO.gz_error_x L p g1 a.
  Proof using GZ_RHEAP_BELOW GZ_RHEAP_DISJ.
    intros st m L LB LBL p g g1 b s k a HR REP HIN EM EE Ein Lk Ha.
    destruct (comp_inblk st m L LB LBL p g b s k HR REP HIN Ein Lk) as (IB & IK & KA0 & KAB & KAP & NS).
    pose proof HIN as (NDB & HINB & HINJ).
    intros [HX|[HX|(b0 & HF & (b' & k' & Hb' & Hk' & Hr))]]; [clear - HX Ha KAP; lia| clear - HX Ha KAP; lia|].
    destruct Hb' as [->|[]].
    unfold GS.gz_msg_freed in HF. rewrite EM, EE in HF.
    destruct (GS.gz_msg g) as [|b1 s1] eqn:Em; [discriminate HF|].
    destruct (GS.gz_err g =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HFb. subst b1.
    pose proof (in_ne_msg g b s b' s1 (proj1 (NoDup_ListNoDup _) NDB) Ein Em) as NE.
    pose proof (GSP.in_owned_msg g b' s1 Em) as IOm.
    assert (IBm : In b' (GS.gz_blks g))
      by (unfold GSP.gz_owned in IOm; destruct (GS.gz_blks g); [destruct IOm| right; exact IOm]).
    destruct (HINB b' IBm) as (k2 & Lk2 & Ik2). rewrite Hk' in Lk2. injection Lk2 as <-.
    assert (ID : blk_id k <> blk_id k') by (intros E; exact (NE (HINJ b b' k k' IB IBm Lk Hk' E))).
    destruct (GZ_RHEAP_DISJ st (LB ++ LBL) m k k' HR ltac:(apply in_or_app; right; exact IK)
                ltac:(apply in_or_app; right; exact Ik2) ID) as [H|H]; clear - H Ha Hr; lia.
  Qed.

  

  Lemma comp_entry_prologue : forall (Pm : machine_state -> Prop)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst)
      (lo B : Z),
    bv_unsigned a0 = p ->
    GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
    cpre D T m st d LB LBL ra sp tp fc lo B ->
    GS.gz_size g <> 0 ->
    (forall (m1 : mem) (j : list byte), comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
       Pm (MS (mkR ra (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) s1 (wz (GS.gz_size g)) a1 a2 a3 a4 a5 a6 a7 a1
                   s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz CU.CP_58) fc None m1 (seg_rom psegsUS))) ->
    evt psegsUS Pm (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                    F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)).
  Proof.
    intros Pm ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g lo B HA0 WH PRE SZ K.
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & _ & _ & _).
    pose proof WK as ((MDW & W2 & W8 & _ & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & _).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof (comp_state_align st m d LB LBL p g HR REP HIN) as PA.
    pose proof (@ATOP_hi rc) as HAH.
    assert (A0 : a0 = wz p) by (rewrite <- HA0; symmetry; apply wz_unsigned). subst a0.
    apply evt_wz_sp.
    apply (CU.cp_pro _ (bv_unsigned sp) lo p (GS.gz_size g));
      [exact MI| exact ST| clear - LOD HD_WRITE; lia| clear - PA; lia| clear - PB HAH; lia| clear - PA; lia|
       clear - SZW W2 W8; lia| clear - PB HATOP; lia| exact C40|].
    intros m1 j MU1 WM1 MI1 ST1 FR1.
    apply (CU.cp_sznz _ (GS.gz_size g)); [clear - SZW W2 W8; lia| exact SZ|].
    apply evt_done. exact (K m1 j (conj MU1 (conj WM1 (conj MI1 (conj ST1 FR1))))).
  Qed.

   
  Lemma comp_body_dirA0 :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
           (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z) (j : list byte),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g = 0 ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20
                 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_58) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush ext lo B j WH PRE (MU1 & WM1 & MI1 & ST1 & FR1) SZ DR AV.
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d (0, g, ext) (ZH.gs0 d)).
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail].
      destruct (Z.eqb_spec (GS.gz_direct g) 0) as [E|_]; [contradiction|].
      cbn -[WM.gz_comp_tail]. rewrite AV. reflexivity. }
    { reflexivity. }
    rewrite (ZK.zexit_gs0 d).
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & DIR & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & _).
    assert (DR1 : GS.gz_direct g = 1) by (destruct DIR as [H|H]; [contradiction| exact H]).
    rewrite AV in C144. rewrite DR1 in C64.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & _).
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    pose proof (comp_state_align st m d LB LBL p g HR REP HIN) as PA.
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP
                    ltac:(clear - LOD HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) MU1).
    assert (C64' : rw_cells psegsUS m1 (p + 64) [C4 (wz 1)]).
    { apply (GSP.rw_cells_agree psegsUS m m1 _ _ C64 WM1). intros a Ha. apply KP. cbn [cells_size csize] in Ha. lia. }
    assert (C144' : rw_cells psegsUS m1 (p + 144) [C4 (wz 0)]).
    { apply (GSP.rw_cells_agree psegsUS m m1 _ _ C144 WM1). intros a Ha. apply KP. cbn [cells_size csize] in Ha. lia. }
    apply (CU.cp_dav0 _ p 1); [clear - PA; lia| clear - PB HAH; lia| clear; lia| clear; lia| exact C64'| exact C144'|].
    apply CU.cp_s0.
    eapply (CU.cp_epi _ (bv_unsigned sp) lo j);
      [exact MI1| exact ST1| clear - LOD HD_WRITE; unfold TS.WRITE_DEPTH in *; lia| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
     
    unfold comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F, fc, m1, LBL.
    split; [reflexivity|].
    split.
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False)); [| intros x []].
      replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
      exact (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
               D T 96 m st d LB LBL ra sp tp fc lo B m1
               ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) PRE MU1 WM1 MI1 STF). }
    split; [intros x e H; left; exact H|].
    split; [intros x e k H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
    split; [exact (comp_whandle_c_keep st m m1 d LB LBL p g HR WH WM1 KP)|].
    split; [split; intros b s E; exists s; split; [exact E| reflexivity| exact E| reflexivity]|].
    split; [intros WHS; exact (comp_whandle_keep st m m1 d LB LBL p g HR WHS WM1 KP)|].
    split; [clear; lia|].
    split; [intros q Eq _; exists q; exact Eq|].
    exact (comp_ibk_below st m m1 _ LB LBL p g HR REP HIN KP).
  Qed.

   
  Lemma comp_path_dirA0_c :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g = 0 ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g flush ext lo B HA0 WH PRE SZ DR AV.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    apply (comp_entry_prologue _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
             t4 t5 t6 F fc m st d LB LBL p g lo B HA0 WH PRE SZ).
    intros m1 j HO.
    exact (comp_body_dirA0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             _ _ _ _ F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DR AV).
  Qed.

  

  Hypothesis GZ_ERRNO_NONNULL : GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL RATPS.
  Hypothesis GZ_ERRNO_ALIGN : (bv_unsigned (Z_to_bv 64 RATPS) + -164) mod 4 = 0.

  

  Lemma comp_dstep_call :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p NI av fd : Z) (ag : word) (bs : list Z)
           (frame : list cell) (mk : mem) (dk : DS) (F : bvmap 5 word)
           (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP -> 0 < av < 2^31 -> -2^31 <= fd < 2^31 -> 0 < NI ->
      (forall a, NI <= a < NI + av -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (NI + av <= lo \/ bv_unsigned sp <= NI) -> (NI + av <= p \/ p + 248 <= NI) ->
      length bs = Z.to_nat av -> Forall (fun b => 0 <= b < 256) bs ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS mk lo (bv_unsigned sp + -96) ->
      rw_cells psegsUS mk (p + 136) [C8 (wz NI)] -> rw_cells psegsUS mk (p + 144) [C4 (wz av)] ->
      rw_cells psegsUS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsUS mk (p + 76) [C4 ag] ->
      bytes_at psegsUS mk NI (map (Z_to_bv 8) bs) ->
      (forall (r e' : Z) (s' : SysState.sysS) (m2 : mem) (t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 : word),
         SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) bs)
           (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs)) false = (r, e', s') ->
         cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0
           (ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) m2 LBL fc0 B ->
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m2 -> FR.wmono psegsUS mk m2 ->
         rw_cells psegsUS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsUS m2 (p + 144) [C4 (wz av)] ->
         rw_cells psegsUS m2 (p + 28) [C4 (wz fd)] -> rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         bytes_at psegsUS m2 NI (map (Z_to_bv 8) bs) ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) -> m2 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR (wz CU.CP_ac) (wz (bv_unsigned sp + -96)) gp tp t0 t1 t2 (wz p) (wz (p + 136)) (wz r)
                                b1 b2 b3 b4 b5 b6 b7 (wz (bv_unsigned tp + -164)) (wz (2^31 - 1)) x20 x21 x22
                                x23 x24 x25 x26 x27 t3 t4 t5 t6)
                         F (wz CU.CP_ac) fc0 None m2 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10
                             (wz NI) x12 x13 x14 x15 x16 x17 (wz (bv_unsigned tp + -164)) (wz (2^31 - 1)) x20 x21 x22 x23
                             x24 x25 x26 x27 x28 x29 x30 x31)
                     F (wz CU.CP_8c) fc0 None mk (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p NI av fd ag bs frame mk dk F
           x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB DS DC DA P0 PB AV FD NI0 SRCX POS NIAP LBS BYT FR FRS STk C136 C144 C28 C76 CIN K.
    destruct (LM.bytes_at_bound psegsUS _ _ _ CIN) as (_ & NIR).
    rewrite length_map, LBS, Z2Nat.id in NIR by (clear - AV; lia).
    change (keep (NI + av <= lo \/ bv_unsigned sp <= NI)) in POS.
    change (keep (NI + av <= p \/ p + 248 <= NI)) in NIAP.
    pose proof PRE0 as ((HR0 & HL0 & HND0 & HAUX0 & HSPB & (SC0 & ST0 & LOD & MI0 & SAP & TPR) & (EC0 & EAP1 & EAP2) &
                         HSCH & HATOP & HBRK) &
                        (HTP & HSP16 & HRA & HFRM & HB47 & HPRL & HLOC & HS32 & HAN & HAT & HCFG & HIDS)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    assert (ENN : 0 < bv_unsigned tp + -164).
    { pose proof GZ_ERRNO_NONNULL as H. unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in H. rewrite <- HTP in H.
      clear - H. lia. }
    set (SP := bv_unsigned sp) in *. set (E := bv_unsigned tp + -164) in *.
     
    assert (EBL : E + 4 <= ATOP).
    { assert (Ht : GC.gz_tsys SYS_B tp (E + 3)) by (unfold GC.gz_tsys; right; unfold E; lia).
      rewrite HTP in Ht. pose proof (GZ_TSYS_BELOW _ Ht). lia. }
    assert (EQE : E = errno_addr (Z_to_bv 64 RATPS)) by (subst E; subst tp; reflexivity).
    assert (SEPH : E + 4 <= p \/ p + 248 <= E).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(lia) E 4
                  (or_introl (conj EQE eq_refl))); lia. }
     
    set (put := Z.min av 1073741824).
    assert (PUT : 0 < put <= av /\ put <= 1073741824) by (unfold put; lia).
    apply (CU.cp_wl _ p E av fd NI (wz (DslZlibS.zt_errno (DState.d_t dk))) ag mk F fc0);
      [clear - P0; lia| clear - PB HA1; lia| clear - ENN; unfold E; lia| clear - EBL HA1; lia| exact SEPH|
       clear - AV; lia| exact FD| exact MIk| exact ECk| exact C76| exact C144| exact C28|].
    intros m1 MU1 WM1 MI1 CE1 C76' C144'.
    replace (Z.min av (2^30)) with put by (unfold put; reflexivity).
    assert (AG1 : forall a, 0 <= a < 2^64 -> ~ (E <= a < E + 4) -> ~ (p + 76 <= a < p + 80) -> m1 (wa a) = mk (wa a))
      by exact (munch2_agree E (E + 4) (p + 76) (p + 80) mk m1 MU1).
    assert (C28' : rw_cells psegsUS m1 (p + 28) [C4 (wz fd)]).
    { apply (GSP.rw_cells_agree psegsUS mk m1 _ _ C28 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG1; clear - Ha SEPH P0 PB HA1; lia. }
    assert (FR1 : rw_cells psegsUS m1 (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS mk m1 _ _ FR WM1). intros a Ha. rewrite FRS in Ha.
      apply AG1; clear - Ha SPR LOD HATOP HD_WRITE EBL PB P0; unfold TS.WRITE_DEPTH in *; lia. }
    assert (ST1 : stk psegsUS m1 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ mk m1 lo (SP + -96) STk MU1 WM1). cbn. lia. }
    assert (C136' : rw_cells psegsUS m1 (p + 136) [C8 (wz NI)]).
    { apply (GSP.rw_cells_agree psegsUS mk m1 _ _ C136 WM1). intros a Ha. cbn [cells_size csize] in Ha.
      apply AG1; clear - Ha SEPH P0 PB HA1; lia. }
    assert (CIN1 : bytes_at psegsUS m1 NI (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree psegsUS mk m1 NI _ CIN). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply AG1; [clear - Ha NI0 NIR; lia| |].
      - intros Hx. apply (SRCX a ltac:(clear - Ha; lia)). unfold GC.gz_xsys. right. left. clear - Hx. unfold E in Hx. lia.
      - intros Hx. clear - Hx Ha NIAP. unfold keep in NIAP. lia. }
     
    assert (APT : keep (NI + av <= TS.PLAN_TAB SYS_B \/ TS.SYS_END SYS_B <= NI)).
    { unfold keep. destruct (comp_notx_apart tp NI av SRCX ltac:(clear - AV; lia) (TS.PLAN_TAB SYS_B)
                  (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl))) as [H|H];
        [left| right]; clear - H; lia. }
    assert (APS : keep (NI + av <= SP + -96 - TS.WRITE_DEPTH \/ SP + -96 <= NI)).
    { unfold keep in POS |- *. unfold TS.WRITE_DEPTH in *. destruct POS as [H|H]; [left| right];
        clear - H HATOP LOD HD_WRITE; lia. }
    assert (APE : keep (NI + av <= E \/ E + 4 <= NI)).
    { unfold keep. destruct (comp_notx_apart tp NI av SRCX ltac:(clear - AV; lia) E 4 (or_introl (conj eq_refl eq_refl)))
        as [H|H]; [left| right]; exact H. }
     
    set (d1 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk)
                                 (DslZlibS.zt_sys (DState.d_t dk)) 0 []) dk).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (STF1 : stk psegsUS m1 lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge psegsUS m1 lo (SP + -96) SP ST1 SK ltac:(lia)). }
    assert (SC1 : TS.sys_cells psegsUS SYS_B m1 (DslZlibS.zt_sys (DState.d_t d1))).
    { apply (SCP.sys_cells_magree psegsUS SYS_B _ mk m1 _ (munch2_magree psegsUS _ _ _ _ mk m1 MU1 WM1)); [| exact SCk].
      intros a Ha. split.
      - intros He. unfold TS.PLAN_TAB, TS.SYS_END in *. lia.
      - intros Hp. destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(lia)
                               (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)));
          unfold TS.PLAN_TAB, TS.SYS_END in *; lia. }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP1 : cpost sp tp LB LBL X lo m0 st0 d1 m1 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B d1 m1 RP HTP HATOP ltac:(lia) HSPB BLW WM1 MI1 STF1);
        [| exact SC1| exact CE1| reflexivity| reflexivity| reflexivity| reflexivity].
      intros x Hx1 Hx2 Hx3. apply MU1. cbn [FR.outside]. split; [| split; [| exact I]].
      - intros He. apply Hx3. unfold GC.gz_tsys. right. exact He.
      - intros Hp. apply Hx2. split; [apply XSB; lia| apply XIN, XSB; lia]. }
     
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T TS.WRITE_DEPTH 0 96
                  m0 st0 d0 LB LBL ra (wz CU.CP_ac) sp tp fc0 lo B X st0 d1 m1 LBL fc0) as CP1.
    specialize (CP1 ltac:(lia) eq_refl ltac:(unfold TS.WRITE_DEPTH; lia)
                  ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) ltac:(clear - HT_ERR; unfold GO.GZERROR_TICKS in *; lia)
                  PRE0 RP1 XIN DS DC DA ltac:(replace (SP - 96) with (SP + -96) by lia; exact ST1)
                  ltac:(unfold CU.CP_ac; rewrite unsigned_lit by lia; reflexivity)).
    replace (SP - 96) with (SP + -96) in CP1 by lia.
    assert (USP : bv_unsigned (wz (SP + -96)) = SP + -96) by (rewrite unsigned_lit by lia; reflexivity).
    pose proof (KIT.gzk_write_pre psegsUS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S TS.WRITE_DEPTH 0
                  m1 st0 d1 LB LBL (wz CU.CP_ac) (wz (SP + -96)) tp fc0 lo B CP1 (Z.le_refl _))
      as (WSC & WEC & WST & WLO & WMI & WS1 & WS2 & WS3 & WTP).
     
    assert (Hw : TS.write_src_len put = put).
    { unfold TS.write_src_len, SysState.zmin, SysState.SSIZE_MAX, SysState.MAX_RW_COUNT.
      replace (put >? 2 ^ 63 - 1) with false by (symmetry; rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
      replace (put <? 2147479552) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
    assert (LBP : length (firstn (Z.to_nat put) bs) = Z.to_nat put) by (rewrite length_firstn, LBS; clear - PUT; lia).
    assert (CINP : bytes_at psegsUS m1 NI (map (Z_to_bv 8) (firstn (Z.to_nat put) bs))).
    { pose proof CIN1 as CINc. rewrite <- (firstn_skipn (Z.to_nat put) bs), map_app in CINc.
      exact (proj1 (proj1 (LM.bytes_at_app psegsUS m1 NI _ _) CINc)). }
    apply (comp_wcall_at SYS_B H_WRITE CU.CP_ac _ m1 F fc0 (DslZlibS.zt_sys (DState.d_t d1))
             (wz (DslZlibS.zt_errno (DState.d_t d1))) fd put (map (Z_to_bv 8) (firstn (Z.to_nat put) bs)) lo);
      [unfold CU.CP_ac; lia| unfold CU.CP_ac; reflexivity|
       exact WSC| exact WEC| exact WST| exact WLO| exact FD| lia| | exact WMI| exact WS1| exact WS2| exact WS3| | exact WTP|].
    { intros _. rewrite unsigned_lit by (clear - NI0 NIR AV; lia). split.
      - exact CINP.
      - rewrite length_map, LBP, Hw. reflexivity. }
    { intros _. rewrite unsigned_lit by (clear - NI0 NIR AV; lia). rewrite USP, Hw.
      unfold keep in APT, APS, APE.
      split; [destruct APT as [H|H]; [left| right]; clear - H PUT; lia|].
      split; [destruct APS as [H|H]; [left| right]; clear - H PUT; lia| destruct APE as [H|H]; [left| right];
        clear - H PUT; lia]. }
    rewrite (bytes_unsigned (firstn (Z.to_nat put) bs) (forall_firstn_keep _ _ _ BYT)).
    replace (bv_unsigned (wz (DslZlibS.zt_errno (DState.d_t d1)))) with 0 by (cbn; rewrite unsigned_lit by lia; reflexivity).
    replace (bv_unsigned (wz NI) =? 0) with false
      by (symmetry; apply Z.eqb_neq; rewrite unsigned_lit by (clear - NI0 NIR AV; lia); clear - NI0; lia).
    change (DslZlibS.zt_sys (DState.d_t d1)) with (DslZlibS.zt_sys (DState.d_t dk)).
    assert (ZL : Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs) = put).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. fold put. rewrite LBP. clear - PUT. lia. }
    assert (ZF : firstn (Z.to_nat put) bs = WM.zfirst (Z.min av WM.WMAX) bs)
      by (unfold WM.zfirst; f_equal; f_equal; unfold put, WM.WMAX; reflexivity).
    rewrite ZF.
    rewrite <- ZL.
    destruct (SysState.sys_write (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) bs)
                (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) bs)) false) as [[r e'] s'] eqn:SW.
    intros t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 m2 MU2 WM2 MI2 ST2 SC2 EC2.
     
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk).
    pose proof (@KIT.gzk_tsys_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RHEAP_TSYS GZ_RAUXV_TSYS GZ_RPRES_X GZ_SCHED_APART_TSYS
                  GZ_SCHED_DSTATE GZ_TSYS_BELOW TS.WRITE_DEPTH 0 m1 m2 st0 d1 d2 LB LBL (wz CU.CP_ac) (wz (SP + -96)) tp
                  fc0 lo B ltac:(unfold TS.WRITE_DEPTH; lia) CP1 MU2 WM2 MI2 ST2 SC2 EC2 eq_refl eq_refl eq_refl eq_refl)
      as CPC.
    pose proof RP1 as ((_ & _ & _ & RH1 & _) & _).
    assert (HXF : forall a, SP + -96 <= a < SP + -96 + Z.of_nat (cells_size frame) ->
                    ~ False /\ ~ GC.gz_xsys SYS_B sched_fp tp a).
    { intros a Ha. rewrite FRS in Ha. split; [exact (fun f => f)|].
      exact (KIT.gzk_frame_not_xsys psegsUS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
               GZ_SCHED_BELOW D T 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B
               ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) PRE0 a ltac:(clear - Ha; lia)). }
    assert (FR2 : rw_cells psegsUS m2 (SP + -96) frame)
      by exact (KIT.gzk_keep_frame psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
                  GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0 d2 m2 LBL fc0 B
                  (SP + -96) frame CPC USP HXF FR1).
    assert (KB : forall A cs, (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GC.gz_in_blks (LB ++ LBL) a) ->
                   rw_cells psegsUS m1 A cs -> rw_cells psegsUS m2 A cs).
    { intros A cs HA C. apply (KIT.gzk_keep_blk psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                                GZ_RPRES_BLK GZ_HEAP_APART_XSYS st0 LB LBL (wz (SP + -96)) tp (fun _ => False) lo m1 st0
                                d2 m2 LBL fc0 B A cs CPC RH1 HTP); [| exact C].
      intros a Ha. split; [exact (HA a Ha)| exact (fun f => f)]. }
    assert (HSB : forall o n, 0 <= o -> o + n <= 248 ->
                    forall a, p + o <= a < p + o + n -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros o n H0 H1 a Ha; apply XIN, XSB; clear - H0 H1 Ha; lia).
    pose proof (KB (p + 136) [C8 (wz NI)]
                  (fun a Ha => HSB 136 8 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C136') as C136''.
    pose proof (KB (p + 144) [C4 (wz av)]
                  (fun a Ha => HSB 144 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C144') as C144''.
    pose proof (KB (p + 28) [C4 (wz fd)]
                  (fun a Ha => HSB 28 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C28') as C28''.
    pose proof (KB (p + 76) [C4 (wz 0)]
                  (fun a Ha => HSB 76 4 ltac:(lia) ltac:(lia) a ltac:(cbn [cells_size csize] in Ha; lia)) C76') as C76''.
    assert (CIN2 : bytes_at psegsUS m2 NI (map (Z_to_bv 8) bs)).
    { apply (bytes_at_agree psegsUS m1 m2 NI _ CIN1). intros a Ha.
      rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
      apply MU2. rewrite (LM.wa_unsigned a) by (clear - Ha NI0 NIR; lia). cbn [FR.outside]. rewrite USP.
      split; [clear - Ha APS; unfold keep in APS; lia| split; [clear - Ha APT; unfold keep in APT; lia|
        split; [clear - Ha APE; unfold keep, E in APE; lia| exact I]]]. }
    rewrite USP in ST2.
    assert (STK2 : stk psegsUS m2 (SP - 96) SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m2 _ _ FR2) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. replace (SP - 96) with (SP + -96) by lia. exact SK. }
    replace (wz (SP + -96)) with (wz (SP - 96)) in CPC by (f_equal; lia).
    pose proof (@KIT.gzk_inv_extend rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                  D T 96 m0 st0 d0 LB LBL ra sp tp fc0 lo B X (fun _ => False)
                  st0 d1 m1 LBL fc0 st0 d2 m2 LBL fc0 ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia) PRE0 RP1 XIN
                  (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st0 (LB ++ LBL) m0 tp X HR0 HTP XIN) DS DC DA CPC STK2) as RP2.
    assert (LAG2 : forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
                     m2 (wa a) = mk (wa a)).
    { intros a Ha Hl Hn.
      assert (HlA : a < ATOP).
      { destruct Hl as (k & Ik & Rk). pose proof (GZ_RHEAP_BELOW st0 _ m0 k HR0 Ik). clear - Rk H; lia. }
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) E 4 (or_introl (conj EQE eq_refl))) as [HE|HE];
      destruct (comp_listed_apart st0 (LB ++ LBL) m0 a 1 HR0 ltac:(intros y Hy; replace y with a by lia; exact Hl)
                  ltac:(clear; lia) (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B)
                  (or_intror (conj eq_refl eq_refl))) as [HP|HP];
      (transitivity (m1 (wa a));
       [ apply MU2; rewrite (LM.wa_unsigned a) by (clear - Ha; lia); cbn [FR.outside]; rewrite USP;
         unfold TS.WRITE_DEPTH, TS.PLAN_TAB, TS.SYS_END in *;
         split; [clear - HlA HATOP LOD HD_WRITE; lia| split; [clear - HP; lia| split; [clear - HE; unfold E in HE; lia| exact I]]]
       | apply AG1; [exact Ha| clear - HE; lia| exact Hn] ]). }
    exact (K r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 eq_refl RP2 FR2 ST2 MI2
             (FR.wmono_trans psegsUS _ _ _ WM1 WM2) C136'' C144'' C28'' C76'' CIN2 LAG2).
  Qed.

  

  Lemma comp_dafter_more :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p NI av r : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> 1 <= r < av -> av < 2^31 -> 0 < NI -> NI + av < 2^64 ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) -> mem_inv psegsUS m2 ->
      rw_cells psegsUS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsUS m2 (p + 144) [C4 (wz av)] ->
      (forall (m3 : mem) (a0 a4 : word),
         FR.munch [(p + 144, p + 148); (p + 136, p + 144)] m2 m3 -> FR.wmono psegsUS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m3 ->
         rw_cells psegsUS m3 (p + 136) [C8 (wz (NI + r))] -> rw_cells psegsUS m3 (p + 144) [C4 (wz (av - r))] ->
         evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) (wz (p + 136)) a0 (wz (NI + r))
                                (wz r) (wz av) a4 x15 x16 x17 x18 (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28
                                x29 x30 x31)
                         F (wz CU.CP_8c) fc0 None m3 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) (wz (p + 136)) (wz r) x11 x12 x13 x14
                             x15 x16 x17 x18 (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_ac) fc0 None m2 (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p NI av r frame m2 d2 F
           x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB RR AV NI0 NIBA FR FRS STk MI C136 C144 K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    apply (CU.cp_wupd _ p r av NI m2 F fc0);
      [clear - P0; lia| clear - PB HA1; lia| clear - RR; lia| clear - AV; lia| clear - NI0; lia| clear - RR NIBA; lia|
       exact MI| exact C144| exact C136|].
    intros m3 y10 y14 MU3 WM3 MI3 C144' C136'.
    apply (CU.cp_wmore _ r av m3 F fc0); [clear - RR AV; lia| clear - RR AV; lia| clear - RR; lia|].
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 144 <= a < p + 148) -> ~ (p + 136 <= a < p + 144) ->
                    m3 (wa a) = m2 (wa a))
      by exact (munch2_agree _ _ _ _ m2 m3 MU3).
    assert (FR3 : rw_cells psegsUS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD HD_WRITE SPR HA0; unfold TS.WRITE_DEPTH in *; lia. }
    assert (ST3 : stk psegsUS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn.
      clear - PB HATOP LOD HD_WRITE; unfold TS.WRITE_DEPTH in *; lia. }
    assert (RPw : cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP). intros a [H|[]]. exact H. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk psegsUS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge psegsUS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP3 : cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
        [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
        split; [| split; [| exact I]]; intros Hp; apply Hx2;
          (split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia]).
      - apply (SCP.sys_cells_magree psegsUS SYS_B _ m2 m3 _ (munch2_magree psegsUS _ _ _ _ m2 m3 MU3 WM3)); [| exact SC2].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. split; clear - Ha APT; lia.
      - apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
        pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
        apply AG3; clear - Ha APE TPR TPRg; lia. }
    exact (K m3 y10 y14 MU3 WM3 RP3 FR3 ST3 MI3 C136' C144').
  Qed.

  

  Lemma comp_dafter_done :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p NI av : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word) (x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29
                               x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL (fun a => X a \/ False) lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> 0 < av < 2^31 -> 0 < NI -> NI + av < 2^64 ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) -> mem_inv psegsUS m2 ->
      rw_cells psegsUS m2 (p + 136) [C8 (wz NI)] -> rw_cells psegsUS m2 (p + 144) [C4 (wz av)] ->
      (forall (m3 : mem) (a0 a4 : word),
         FR.munch [(p + 144, p + 148); (p + 136, p + 144)] m2 m3 -> FR.wmono psegsUS m2 m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m3 ->
         rw_cells psegsUS m3 (p + 136) [C8 (wz (NI + av))] -> rw_cells psegsUS m3 (p + 144) [C4 (wz 0)] ->
         evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) (wz (p + 136)) a0 (wz (NI + av))
                                (wz av) (wz av) a4 x15 x16 x17 x18 (wz 0) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                         F (wz CU.CP_2d4) fc0 None m3 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) x3 tp x5 x6 x7 (wz p) (wz (p + 136)) (wz av) x11 x12 x13 x14
                             x15 x16 x17 x18 (wz (2^31 - 1)) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_ac) fc0 None m2 (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p NI av frame m2 d2 F
           x1 x3 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
           PRE0 RP XIN XSB P0 PB AV NI0 NIBA FR FRS STk MI C136 C144 K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & SAP & TPR) & (_ & EAP1 & EAP2) & _ & HATOP & _) &
                        (HTP & _)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    set (SP := bv_unsigned sp) in *.
    apply (CU.cp_wupd _ p av av NI m2 F fc0);
      [clear - P0; lia| clear - PB HA1; lia| clear - AV; lia| clear - AV; lia| clear - NI0; lia| clear - NIBA; lia|
       exact MI| exact C144| exact C136|].
    intros m3 y10 y14 MU3 WM3 MI3 C144' C136'.
    replace (av - av) with 0 in C144' by ring.
    apply (CU.cp_wdone _ av m3 F fc0); [clear - AV; lia|].
    apply CU.cp_s0.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 144 <= a < p + 148) -> ~ (p + 136 <= a < p + 144) ->
                    m3 (wa a) = m2 (wa a))
      by exact (munch2_agree _ _ _ _ m2 m3 MU3).
    assert (FR3 : rw_cells psegsUS m3 (SP + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD HD_WRITE SPR HA0; unfold TS.WRITE_DEPTH in *; lia. }
    assert (ST3 : stk psegsUS m3 lo (SP + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ m2 m3 lo (SP + -96) STk MU3 WM3). cbn.
      clear - PB HATOP LOD HD_WRITE; unfold TS.WRITE_DEPTH in *; lia. }
    assert (RPw : cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP). intros a [H|[]]. exact H. }
    pose proof RPw as ((_ & _ & _ & RH2 & _ & _ & SC2 & EC2 & _) & _).
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    assert (APE : errno_addr tp + 4 <= p \/ p + 248 <= errno_addr tp).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H]; rewrite <- HTP in H;
        [right| left]; clear - H; lia. }
    assert (STF3 : stk psegsUS m3 lo SP).
    { pose proof (FR.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (SP + -96 + Z.of_nat 96) with SP in SK by lia. exact (FR.stk_merge psegsUS m3 lo (SP + -96) SP ST3 SK ltac:(lia)). }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP3 : cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RPw HTP HATOP ltac:(lia) HSPB BLW WM3 MI3 STF3);
        [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside].
        split; [| split; [| exact I]]; intros Hp; apply Hx2;
          (split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia]).
      - apply (SCP.sys_cells_magree psegsUS SYS_B _ m2 m3 _ (munch2_magree psegsUS _ _ _ _ m2 m3 MU3 WM3)); [| exact SC2].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. split; clear - Ha APT; lia.
      - apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ EC2 WM3). intros a Ha. cbn [cells_size csize] in Ha.
        pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
        apply AG3; clear - Ha APE TPR TPRg; lia. }
    exact (K m3 y10 y14 MU3 WM3 RP3 FR3 ST3 MI3 C136' C144').
  Qed.

  

  Lemma comp_dloop :
    forall (f : nat) (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p ia fd : Z) (frame : list cell) (F : bvmap 5 word)
           (ext : list Z) (g : GS.gzst) (mk : mem) (dk : DS) (ag : word)
           (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      0 < p -> p + 248 <= ATOP -> -2^31 <= fd < 2^31 -> GS.gz_fd g = fd -> cells_size frame = 96%nat ->
      0 <= WM.ptr_off (GS.gz_next_in g) -> 0 < in_addr ia g ->
      (forall a, in_addr ia g <= a < in_addr ia g + GS.gz_avail_in g -> ~ GC.gz_xsys SYS_B sched_fp tp a) ->
      (in_addr ia g + GS.gz_avail_in g <= lo \/ bv_unsigned sp <= in_addr ia g) ->
      (in_addr ia g + GS.gz_avail_in g <= p \/ p + 248 <= in_addr ia g) ->
      in_addr ia g + GS.gz_avail_in g < 2^64 ->
      0 < GS.gz_avail_in g < 2^31 -> (Z.to_nat (GS.gz_avail_in g) < f)%nat ->
      length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g) -> Forall (fun b => 0 <= b < 256) (WM.in_src g ext) ->
      cpost sp tp LB LBL X lo m0 st0 dk mk LBL fc0 B ->
      DState.d_sched32 dk = DState.d_sched32 d0 -> DState.d_cfg dk = DState.d_cfg d0 ->
      DState.d_alloc_n dk = DState.d_alloc_n d0 -> dk = ZK.zexit (ghost_of dk) d0 ->
      rw_cells psegsUS mk (bv_unsigned sp + -96) frame -> stk psegsUS mk lo (bv_unsigned sp + -96) ->
      rw_cells psegsUS mk (p + 136) [C8 (wz (in_addr ia g))] ->
      rw_cells psegsUS mk (p + 144) [C4 (wz (GS.gz_avail_in g))] ->
      rw_cells psegsUS mk (p + 28) [C4 (wz fd)] -> rw_cells psegsUS mk (p + 76) [C4 ag] ->
      bytes_at psegsUS mk (in_addr ia g) (map (Z_to_bv 8) (WM.in_src g ext)) ->
      (forall (gh' : ZH.zgS) (m3 : mem) (d3 : DS)
              (y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext (ghost_of dk) =
           Prog.MRet ((true, fst (WM.in_adv (GS.gz_set_again 0 g) ext (GS.gz_avail_in g)),
                       snd (WM.in_adv (GS.gz_set_again 0 g) ext (GS.gz_avail_in g))), gh') ->
         gh' = ghost_of d3 -> d3 = ZK.zexit (ghost_of d3) d0 -> cpost sp tp LB LBL X lo m0 st0 d3 m3 LBL fc0 B ->
         DState.d_sched32 d3 = DState.d_sched32 d0 -> DState.d_cfg d3 = DState.d_cfg d0 ->
         DState.d_alloc_n d3 = DState.d_alloc_n d0 ->
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m3 -> FR.wmono psegsUS mk m3 ->
         rw_cells psegsUS m3 (p + 136) [C8 (wz (in_addr ia g + GS.gz_avail_in g))] ->
         rw_cells psegsUS m3 (p + 144) [C4 (wz 0)] -> rw_cells psegsUS m3 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 136 <= a < p + 148) -> m3 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) y10
                                y11 y12 y13 y14 y15 y16 y17 (wz (bv_unsigned tp + -164)) (wz 0) x20 x21 x22 x23 x24 x25 x26
                                x27 y28 y29 y30 y31)
                         F (wz CU.CP_2d4) fc0 None m3 (seg_rom psegsUS))) ->
      (forall (k r : Z) (gh' : ZH.zgS) (m2 : mem) (d2 : DS)
              (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word),
         0 <= k < GS.gz_avail_in g ->
         WM.wr_direct (ZH.hooksS ZHooksD.G0) f g ext (ghost_of dk) =
           Prog.MRet ((false, fst (WM.in_adv (GS.gz_set_again 0 g) ext k), snd (WM.in_adv (GS.gz_set_again 0 g) ext k)),
                      gh') ->
         gh' = ghost_of d2 -> d2 = ZK.zexit (ghost_of d2) d0 -> -2^31 <= r < 0 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B ->
         DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
         DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
         rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> stk psegsUS m2 lo (bv_unsigned sp + -96) ->
         mem_inv psegsUS m2 -> FR.wmono psegsUS mk m2 ->
         rw_cells psegsUS m2 (p + 136) [C8 (wz (in_addr ia g + k))] ->
         rw_cells psegsUS m2 (p + 144) [C4 (wz (GS.gz_avail_in g - k))] ->
         rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
         (forall a, 0 <= a < 2^64 -> GC.gz_in_blks (LB ++ LBL) a -> ~ (p + 76 <= a < p + 80) ->
            ~ (p + 136 <= a < p + 148) -> m2 (wa a) = mk (wa a)) ->
         evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz r)
                                y11 (wz r) y13 y14 y15 y16 y17 (wz (bv_unsigned tp + -164)) (wz (2^31 - 1)) x20 x21 x22 x23
                                x24 x25 x26 x27 y28 y29 y30 y31)
                         F (wz CU.CP_264) fc0 None m2 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR x1 (wz (bv_unsigned sp + -96)) gp tp x5 x6 x7 (wz p) (wz (p + 136)) x10
                             (wz (in_addr ia g)) x12 x13 x14 x15 x16 x17 (wz (bv_unsigned tp + -164)) (wz (2^31 - 1)) x20
                             x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                      F (wz CU.CP_8c) fc0 None mk (seg_rom psegsUS)).
  Proof.
    induction f as [|f IH];
      intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p ia fd frame F ext g mk dk ag
             x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
             PRE0 XIN XSB P0 PB FD GFD FRS PO NI0 SRCX POS NIAP NIW AV FUEL LBS BYT RP DS DC DA DKE FR STk C136 C144 C28
             C76 CIN KOK KERR;
      [exfalso; lia|].
    set (av := GS.gz_avail_in g) in *.
    eapply (comp_dstep_call Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (in_addr ia g) av fd ag (WM.in_src g ext) frame
              mk dk F x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31
              PRE0 RP XIN XSB DS DC DA P0 PB AV FD NI0 SRCX POS NIAP LBS BYT FR FRS STk C136 C144 C28 C76 CIN).
    intros r e' s' m2 t0 t1 t2 b1 b2 b3 b4 b5 b6 b7 t3 t4 t5 t6 SW RP2 FR2 ST2 MI2 WMK2 C136' C144' C28' C76' CIN2 LAG2.
    set (d2 := ZK.zexit (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []) dk) in *.
    assert (GH2 : ZH.gs_with (ghost_of dk) (ZH.gs_tick (ghost_of dk)) s' e' (ZH.gs_log (ghost_of dk)) = ghost_of d2)
      by reflexivity.
    assert (DKE2 : d2 = ZK.zexit (ghost_of d2) d0).
    { change (ghost_of d2) with (ZH.mkGS (DState.d_alloc_n dk) (DState.d_sched32 dk) (DState.d_cfg dk) s' e' []).
      unfold d2. rewrite <- (zexit_zexit (ghost_of dk) _ d0). f_equal. exact DKE. }
     
    assert (MSTEP : WM.wr_direct (ZH.hooksS ZHooksD.G0) (S f) g ext (ghost_of dk) =
                    if r <? 0 then Prog.MRet ((false, GS.gz_set_again 0 g, ext), ghost_of d2)
                    else let '(g2, ext2) := WM.in_adv (GS.gz_set_again 0 g) ext r in
                         WM.wr_direct (ZH.hooksS ZHooksD.G0) f g2 ext2 (ghost_of d2)).
    { rewrite (wr_direct_step f g ext (ghost_of dk)) by lia. cbv zeta. fold av.
      change (ZH.gs_sys (ghost_of dk)) with (DslZlibS.zt_sys (DState.d_t dk)). rewrite GFD, SW.
      first [rewrite GH2; reflexivity| reflexivity]. }
     
    assert (ZLW : Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext)) = Z.min av 1073741824).
    { unfold Prelim.zlength, WM.zfirst, WM.WMAX. rewrite length_firstn, LBS. lia. }
    pose proof (GzRunFacts.sys_write_res (DslZlibS.zt_sys (DState.d_t dk)) 0 fd
                  (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext)) (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext)))
                  false ltac:(rewrite ZLW; clear - AV; lia)) as RES.
    rewrite SW in RES. cbn [fst] in RES. rewrite ZLW in RES.
    pose proof (sys_write_pos (DslZlibS.zt_sys (DState.d_t dk)) 0 fd (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext))
                  (Prelim.zlength (WM.zfirst (Z.min av WM.WMAX) (WM.in_src g ext))) ltac:(rewrite ZLW; clear - AV; lia))
      as WPOS.
    rewrite SW in WPOS. cbn [fst] in WPOS.
    destruct (Z_lt_dec r 0) as [RN|RNN].
    -  
      apply (CU.cp_wneg _ r m2 F fc0); [clear - RES RN; lia|].
      rewrite <- (Z.add_0_r (in_addr ia g)) in C136'. rewrite <- (Z.sub_0_r av) in C144'.
      apply (KERR 0 r (ghost_of d2) m2 d2);
        [clear - AV; lia| | reflexivity| exact DKE2| clear - RES RN; lia| | exact DS| exact DC| exact DA| exact FR2|
         exact ST2| exact MI2| exact WMK2| exact C136'| exact C144'| exact C76'| ].
      + rewrite MSTEP. replace (r <? 0) with true by (symmetry; apply Z.ltb_lt; exact RN).
        rewrite in_adv_zero. reflexivity.
      + apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
                 sp tp LB LBL (fun a => X a \/ False) X lo m0 st0 d2 m2 LBL fc0 B RP2). intros a [H|[]]. exact H.
      + intros a Ha Hl H76 H136. exact (LAG2 a Ha Hl H76).
    - assert (R1 : 1 <= r <= av) by (clear - RES RNN WPOS AV; lia).
      assert (R30 : r <= 2^30) by (clear - RES RNN; lia).
      destruct (in_adv_facts ia g ext r PO ltac:(clear - R1; lia) LBS) as (SRC2 & NI2 & AV2 & PO2 & FD2).
      destruct (WM.in_adv (GS.gz_set_again 0 g) ext r) as [ga eb] eqn:EA. cbn [fst snd] in SRC2, NI2, AV2, PO2, FD2.
      assert (MSTEP2 : WM.wr_direct (ZH.hooksS ZHooksD.G0) (S f) g ext (ghost_of dk)
                       = WM.wr_direct (ZH.hooksS ZHooksD.G0) f ga eb (ghost_of d2)).
      { rewrite MSTEP. replace (r <? 0) with false by (symmetry; apply Z.ltb_ge; clear - R1; lia). reflexivity. }
      assert (AG3 : forall (m3 : mem), FR.munch [(p + 144, p + 148); (p + 136, p + 144)] m2 m3 ->
                      forall a, 0 <= a < 2^64 -> ~ (p + 144 <= a < p + 148) -> ~ (p + 136 <= a < p + 144) ->
                      m3 (wa a) = m2 (wa a))
        by (intros m3 MU3; exact (munch2_agree _ _ _ _ m2 m3 MU3)).
      pose proof (@ATOP_hi rc) as HAH.
      destruct (LM.bytes_at_bound psegsUS _ _ _ CIN) as (_ & NIR).
      rewrite length_map, LBS, Z2Nat.id in NIR by (clear - AV; lia).
      destruct (Z.eq_dec r av) as [RA|RA].
      +  
        subst r.
        eapply (comp_dafter_done Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (in_addr ia g) av frame m2 d2 F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| clear - R1 AV; lia| exact NI0| exact NIW|
           exact FR2| exact FRS| exact ST2| exact MI2| exact C136'| exact C144'|].
        intros m3 a0 a4 MU3 WM3 RP3 FR3 ST3 MI3 C136'' C144''.
        apply (KOK (ghost_of d2) m3 d2);
          [ | reflexivity| exact DKE2| exact RP3| exact DS| exact DC| exact DA| exact FR3| exact ST3| exact MI3|
            exact (FR.wmono_trans psegsUS _ _ _ WMK2 WM3)| exact C136''| exact C144''| | ].
        * rewrite MSTEP2, EA. cbn [fst snd].
          destruct f as [|f']; cbn [WM.wr_direct]; [reflexivity|].
          rewrite AV2. replace (av - av) with 0 by lia. reflexivity.
        * apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (AG3 m3 MU3); clear - Ha P0 PB HAH; lia.
        * intros a Ha Hl H76 H136. rewrite (AG3 m3 MU3 a Ha ltac:(clear - H136; lia) ltac:(clear - H136; lia)).
          exact (LAG2 a Ha Hl H76).
      +  
        assert (R2 : 1 <= r < av) by (clear - R1 RA; lia).
        eapply (comp_dafter_more Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p (in_addr ia g) av r frame m2 d2 F);
          [exact PRE0| exact RP2| exact XIN| exact XSB| exact P0| exact PB| exact R2| clear - AV; lia| exact NI0| exact NIW|
           exact FR2| exact FRS| exact ST2| exact MI2| exact C136'| exact C144'|].
        intros m3 a0 a4 MU3 WM3 RP3 FR3 ST3 MI3 C136'' C144''.
        rewrite <- NI2 in C136'' |- *.
        rewrite <- AV2 in C144''.
        assert (C28m : rw_cells psegsUS m3 (p + 28) [C4 (wz fd)]).
        { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C28' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (AG3 m3 MU3); clear - Ha P0 PB HAH; lia. }
        assert (C76m : rw_cells psegsUS m3 (p + 76) [C4 (wz 0)]).
        { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C76' WM3). intros a Ha. cbn [cells_size csize] in Ha.
          apply (AG3 m3 MU3); clear - Ha P0 PB HAH; lia. }
        assert (CINm : bytes_at psegsUS m3 (in_addr ia g) (map (Z_to_bv 8) (WM.in_src g ext))).
        { apply (bytes_at_agree psegsUS m2 m3 _ _ CIN2). intros a Ha.
          rewrite length_map, LBS, Z2Nat.id in Ha by (clear - AV; lia).
          apply (AG3 m3 MU3); clear - Ha NIAP AV P0 PB NIR NI0 HAH; lia. }
        pose proof (bytes_at_skip psegsUS m3 _ _ (Z.to_nat r) ltac:(rewrite length_map, LBS; clear - R2; lia) CINm)
          as CIN3.
        rewrite skipn_map, <- SRC2, Z2Nat.id, <- NI2 in CIN3 by (clear - R2; lia).
        assert (LEN2 : length (WM.in_src ga eb) = Z.to_nat (GS.gz_avail_in ga)).
        { rewrite SRC2, length_skipn, LBS, AV2. clear - R2 AV; lia. }
        apply (IH Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p ia fd frame F eb ga m3 d2 (wz 0));
          [exact PRE0| exact XIN| exact XSB| exact P0| exact PB| exact FD| rewrite FD2; exact GFD| exact FRS| exact PO2|
           rewrite NI2; clear - NI0 R2; lia| | rewrite NI2, AV2; clear - POS R2 AV; lia|
           rewrite NI2, AV2; clear - NIAP R2 AV; lia| rewrite NI2, AV2; clear - NIW R2 AV; lia|
           rewrite AV2; clear - R2 AV; lia| rewrite AV2; clear - R2 FUEL; lia|
           exact LEN2| rewrite SRC2; apply forall_skipn_keep; exact BYT| exact RP3| exact DS| exact DC| exact DA|
           exact DKE2| exact FR3|
           exact ST3| exact C136''| exact C144''| exact C28m| exact C76m| exact CIN3| | ].
        * intros a Ha. rewrite NI2, AV2 in Ha. apply SRCX. clear - Ha R2 AV; lia.
        * intros gh' m4 d3 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 EQ GH DKE3 RP4 DS3 DC3 DA3 FR4 ST4
                 MI4 WMK4 C136f C144f C76f AG4.
          rewrite NI2, AV2 in C136f.
          replace (in_addr ia g + r + (GS.gz_avail_in g - r)) with (in_addr ia g + GS.gz_avail_in g) in C136f by lia.
          apply (KOK gh' m4 d3 y1 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31);
            [ | exact GH| exact DKE3| exact RP4| exact DS3| exact DC3| exact DA3| exact FR4| exact ST4| exact MI4|
              exact (FR.wmono_trans psegsUS _ _ _ (FR.wmono_trans psegsUS _ _ _ WMK2 WM3) WMK4)|
              exact C136f| exact C144f| exact C76f| ].
          -- rewrite MSTEP2, EQ.
             rewrite (in_adv_compose g ext r (GS.gz_avail_in ga) ga eb ltac:(clear - R2; lia)
                        ltac:(rewrite AV2; clear - R2 AV; lia) EA).
             rewrite AV2. replace (r + (GS.gz_avail_in g - r)) with (GS.gz_avail_in g) by lia. reflexivity.
          -- intros a Ha Hl H76 H136. rewrite (AG4 a Ha Hl H76 H136).
             rewrite (AG3 m3 MU3 a Ha ltac:(clear - H136; lia) ltac:(clear - H136; lia)). exact (LAG2 a Ha Hl H76).
        * intros k' r' gh' m4 d4 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31 K' EQ GH DKE4 RR RP4 DS4 DC4 DA4 FR4
                 ST4 MI4 WMK4 C136f C144f C76f AG4.
          rewrite AV2 in K', C144f. rewrite NI2 in C136f.
          replace (in_addr ia g + r + k') with (in_addr ia g + (r + k')) in C136f by lia.
          replace (GS.gz_avail_in g - r - k') with (GS.gz_avail_in g - (r + k')) in C144f by lia.
          apply (KERR (r + k') r' gh' m4 d4 y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 y28 y29 y30 y31);
            [clear - K' R2 AV; lia| | exact GH| exact DKE4| exact RR| exact RP4| exact DS4| exact DC4| exact DA4| exact FR4|
             exact ST4| exact MI4| exact (FR.wmono_trans psegsUS _ _ _ (FR.wmono_trans psegsUS _ _ _ WMK2 WM3) WMK4)|
             exact C136f| exact C144f| exact C76f| ].
          -- rewrite MSTEP2, EQ, (in_adv_compose g ext r k' ga eb ltac:(clear - R2; lia) ltac:(clear - K'; lia) EA).
             reflexivity.
          -- intros a Ha Hl H76 H136. rewrite (AG4 a Ha Hl H76 H136).
             rewrite (AG3 m3 MU3 a Ha ltac:(clear - H136; lia) ltac:(clear - H136; lia)). exact (LAG2 a Ha Hl H76).
  Qed.

  

  Lemma comp_weD : forall (Q : machine_state -> Prop) (p E e : Z) (c76 : word) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    0 < p -> p + 248 <= 2^64 -> 0 < E -> E + 4 <= 2^64 -> (E + 4 <= p \/ p + 248 <= E) -> -2^31 <= e < 2^31 ->
    rw_cells psegsUS m E [C4 (wz e)] -> rw_cells psegsUS m (p + 76) [C4 c76] -> mem_inv psegsUS m ->
    (forall m' : mem,
       FR.munch [(p + 76, p + 80)] m m' -> FR.wmono psegsUS m m' -> mem_inv psegsUS m' ->
       rw_cells psegsUS m' E [C4 (wz e)] -> rw_cells psegsUS m' (p + 76) [C4 (if e =? 11 then wz 1 else c76)] ->
       evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 (wz e) (wz 11) x12 x13 x14 x15 x16 x17 (wz E) x19 x20 x21
                              x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                       F (wz CU.CP_2bc) fc None m' (seg_rom psegsUS))) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 (wz p) x9 x10 x11 x12 x13 x14 x15 x16 x17 (wz E) x19 x20 x21 x22 x23 x24
                           x25 x26 x27 x28 x29 x30 x31)
                   F (wz CU.CP_264) fc None m (seg_rom psegsUS)).
  Proof.
    intros Q p E e c76 m F fc x1 x2 x3 x4 x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 P0 PB E0 EB SEP ER CE CG MI K.
    destruct (Z.eq_dec e 11) as [->|NE].
    - apply (CU.cp_we_a _ p E c76 m F fc); [exact P0| exact PB| exact E0| exact EB| exact SEP| exact MI| exact CE| exact CG|].
      intros m' MU WM MI' CG' CE'. exact (K m' MU WM MI' CE' CG').
    - apply (CU.cp_we_n _ E e m F fc); [exact E0| exact EB| exact ER| exact NE| exact CE|].
    replace (if e =? 11 then wz 1 else c76) with c76 in K by (destruct (Z.eqb_spec e 11); [contradiction| reflexivity]).
    exact (K m (FR.munch_refl _ m) (FR.wmono_refl psegsUS m) MI CE CG).
Qed.
  

  Lemma comp_werr_pre :
    forall (Q : machine_state -> Prop) (ra sp gp tp : word) (fc0 : bv 32) (m0 : mem) (st0 : PState) (d0 : DS)
           (LB LBL : list block) (lo B : Z) (X : Z -> Prop) (p r : Z) (frame : list cell) (m2 : mem) (d2 : DS)
           (F : bvmap 5 word)
           (y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31 : word),
      cpre D T m0 st0 d0 LB LBL ra sp tp fc0 lo B ->
      cpost sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B ->
      (forall a, X a -> GC.gz_in_blks (LB ++ LBL) a) -> (forall a, p <= a < p + 248 -> X a) ->
      DState.d_sched32 d2 = DState.d_sched32 d0 -> DState.d_cfg d2 = DState.d_cfg d0 ->
      DState.d_alloc_n d2 = DState.d_alloc_n d0 ->
      0 < p -> p + 248 <= ATOP ->
      rw_cells psegsUS m2 (bv_unsigned sp + -96) frame -> cells_size frame = 96%nat ->
      stk psegsUS m2 lo (bv_unsigned sp + -96) -> mem_inv psegsUS m2 ->
      rw_cells psegsUS m2 (p + 76) [C4 (wz 0)] ->
      -2^31 <= DslZlibS.zt_errno (DState.d_t d2) < 2^31 ->
      (forall (m3 : mem) (b0 : word),
         FR.munch [(p + 76, p + 80)] m2 m3 -> FR.wmono psegsUS m2 m3 -> mem_inv psegsUS m3 ->
         cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B ->
         rw_cells psegsUS m3 (bv_unsigned sp + -96) frame -> stk psegsUS m3 lo (bv_unsigned sp + -96) ->
         rw_cells psegsUS m3 (p + 76) [C4 (if DslZlibS.zt_errno (DState.d_t d2) =? 11 then wz 1 else wz 0)] ->
         AddrUS.d_errmsgstr <= bv_unsigned b0 ->
         bv_unsigned b0 + Z.of_nat (length (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)))) + 1
           <= AddrUS.d_errmsgstr + AddrUS.dz_errmsgstr ->
         bytes_at psegsUS m3 (bv_unsigned b0)
           (map (Z_to_bv 8) (StrError.strerror_m (DslZlibS.zt_errno (DState.d_t d2)) ++ [0])) ->
         evt psegsUS Q (MS (mkR (wz CU.CP_2d4) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p)
                                  (wz (p + 136)) (wz p) (wz (-1)) b0 y13 y14 y15 y16 y17 (wz (bv_unsigned tp + -164))
                                  (wz (-1)) x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31)
                           F (wz AddrUS.f_gz_error) fc0 None m3 (seg_rom psegsUS))) ->
      evt psegsUS Q (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) (wz (p + 136)) (wz r)
                               y11 (wz r) y13 y14 y15 y16 y17 (wz (bv_unsigned tp + -164)) (wz (2^31 - 1)) x20 x21 x22
                               x23 x24 x25 x26 x27 y28 y29 y30 y31)
                        F (wz CU.CP_264) fc0 None m2 (seg_rom psegsUS)).
  Proof.
    intros Q ra sp gp tp fc0 m0 st0 d0 LB LBL lo B X p r frame m2 d2 F
           y1 y5 y6 y7 y11 y13 y14 y15 y16 y17 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31
           PRE0 RP XIN XSB DS DC DA P0 PB FR FRS STk MI C76 ER K.
    pose proof PRE0 as ((HR0 & _ & _ & _ & HSPB & (_ & _ & LOD & _ & _ & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof RP as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    assert (SEPH : bv_unsigned tp + -164 + 4 <= p \/ p + 248 <= bv_unsigned tp + -164).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (errno_addr (Z_to_bv 64 RATPS)) 4 (or_introl (conj eq_refl eq_refl))) as [H|H];
        rewrite <- HTP in H; [right| left]; exact H. }
    assert (ENN : 0 < bv_unsigned tp + -164).
    { pose proof GZ_ERRNO_NONNULL as H. unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in H. rewrite <- HTP in H.
      clear - H. lia. }
     
    apply (comp_weD _ p (bv_unsigned tp + -164) (DslZlibS.zt_errno (DState.d_t d2)) (wz 0) m2 F fc0);
      [clear - P0; lia| clear - PB HA1; lia| clear - ENN; lia| clear - TPRg; lia| exact SEPH| exact ER| exact ECk|
       exact C76| exact MIk|].
    intros m3 MU3 WM3 MI3 CE3 C763.
    assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 80) -> m3 (wa a) = m2 (wa a))
      by exact (munch1_agree _ _ m2 m3 MU3).
    assert (FR3 : rw_cells psegsUS m3 (bv_unsigned sp + -96) frame).
    { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ FR WM3). intros a Ha. rewrite FRS in Ha.
      apply AG3; clear - Ha PB HATOP LOD SPR HA0 HD_WRITE GZERR_DEPTH; lia. }
    assert (ST3 : stk psegsUS m3 lo (bv_unsigned sp + -96)).
    { apply (FR.stk_transport_disjoint psegsUS _ m2 m3 lo (bv_unsigned sp + -96) STk MU3 WM3). cbn.
      clear - PB HATOP LOD HD_WRITE GZERR_DEPTH; lia. }
    assert (STF3 : stk psegsUS m3 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m3 _ _ FR3) as SK. rewrite FRS in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge psegsUS m3 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST3 SK ltac:(clear - LOD HD_WRITE GZERR_DEPTH; lia)). }
    assert (BLW : forall k, In k (LB ++ LBL) -> blk_addr k + blk_size k <= ATOP)
      by (intros k Hk; exact (proj2 (proj2 (GZ_RHEAP_BELOW st0 _ m0 k HR0 Hk)))).
    assert (APT : TS.SYS_END SYS_B <= p \/ p + 248 <= TS.PLAN_TAB SYS_B).
    { destruct (comp_listed_apart st0 (LB ++ LBL) m0 p 248 HR0 (fun x Hx => XIN x (XSB x Hx)) ltac:(clear; lia)
                  (TS.PLAN_TAB SYS_B) (TS.SYS_END SYS_B - TS.PLAN_TAB SYS_B) (or_intror (conj eq_refl eq_refl)))
        as [H|H]; [right| left]; clear - H; lia. }
    pose proof (@KIT.gzk_store_cpost rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                  GZ_RHEAP_BELOW GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_TRANS GZ_HEAP_APART_XSYS GZ_RHEAP_TSYS GZ_RAUXV_TSYS
                  GZ_RPRES_X GZ_SCHED_APART_TSYS GZ_SCHED_DSTATE GZ_TSYS_BELOW) as STORE.
    assert (RP3 : cpost sp tp LB LBL X lo m0 st0 d2 m3 LBL fc0 B).
    { apply (STORE sp tp LB LBL X lo m0 st0 d2 m2 LBL fc0 B d2 m3 RP HTP HATOP ltac:(clear - LOD HD_WRITE GZERR_DEPTH; lia) HSPB BLW WM3 MI3
               STF3); [| | | reflexivity| reflexivity| reflexivity| reflexivity].
      - intros x Hx1 Hx2 Hx3. apply MU3. cbn [FR.outside]. split; [| exact I].
        intros Hp; apply Hx2. split; [apply XSB; clear - Hp; lia| apply XIN, XSB; clear - Hp; lia].
      - apply (SCP.sys_cells_magree psegsUS SYS_B _ m2 m3 _ (munch1_magree psegsUS _ _ m2 m3 MU3 WM3)); [| exact SCk].
        intros a Ha. unfold TS.PLAN_TAB, TS.SYS_END in *. clear - Ha APT; lia.
      - exact CE3. }
     
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T 0 0 96
                  m0 st0 d0 LB LBL ra (wz CU.CP_2c0) sp tp fc0 lo B X st0 d2 m3 LBL fc0) as CP1.
    specialize (CP1 ltac:(clear; lia) eq_refl ltac:(clear; lia) ltac:(clear - HD_WRITE; unfold TS.WRITE_DEPTH in *; lia)
                  ltac:(clear - HT_ERR; unfold GO.GZERROR_TICKS in *; lia) PRE0 RP3 XIN DS DC DA
                  ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact ST3)
                  ltac:(unfold CU.CP_2c0; rewrite unsigned_lit by lia; reflexivity)).
    pose proof CP1 as (_ & (_ & _ & _ & _ & _ & _ & (LT & L & c & RL & RC & _) & _)).
    apply CU.cp_se.
    eapply (comp_scall_at H_STRERR CU.CP_2c0 _ m3 F fc0 (DslZlibS.zt_errno (DState.d_t d2)) L c);
      [unfold CU.CP_2c0; lia| unfold CU.CP_2c0; reflexivity|
       reflexivity| exact ER| exact LT| exact RL| exact RC| exact MI3|].
    intros b0 b1 b2 B1 B2 BA.
     
    apply (CU.cp_ge _ p m3 F fc0).
    exact (K m3 b0 MU3 WM3 MI3 RP3 FR3 ST3 C763 B1 B2 BA).
  Qed.
  

  Lemma comp_ret_glue : forall (cor : bool) (Q : machine_state -> Prop) (m : mem) (F : bvmap 5 word) (fc : bv 32)
      (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (wz (-1)) x20 x21 x22 x23 x24
                             x25 x26 x27 x28 x29 x30 x31) F (wz CU.CP_2d4) fc None m (seg_rom psegsUS)) ->
    evt psegsUS Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (if cor then x19 else wz (-1))
                             x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                        F (ret_pc (wz (if cor then CU.CP_320 else CU.CP_2d4))) fc None m (seg_rom psegsUS)).
  Proof.
    intros cor Q m F fc x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
           x28 x29 x30 x31 K.
    destruct cor; cbv iota beta.
    - rewrite (ret_pc_even CU.CP_320) by (unfold CU.CP_320; first [lia| reflexivity]).
      apply CU.cp_cor2. exact K.
    - rewrite (ret_pc_even CU.CP_2d4) by (unfold CU.CP_2d4; first [lia| reflexivity]). exact K.
  Qed.
  

  Lemma comp_err_tail :
    forall (cor : bool) (err : Z) (s : list Z)
           (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (fc0 fc : bv 32) (m : mem) (st : PState) (d : DS)
           (LB LBL : list block) (lo B p : Z) (g g1 : GS.gzst) (ef : list Z) (j : list byte)
           (m3 : mem) (d2 : DS) (F3 : bvmap 5 word)
           (b0 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word),
      cpre D T m st d LB LBL ra sp tp fc0 lo B ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      0 < p -> p mod 8 = 0 -> p + 248 <= ATOP ->
      err <> ZIface.Z_MEM_ERROR -> GS.gz_s32 err -> bv_signed (wz err) = err ->
      gz_samexo g g1 -> (forall b s', GS.gz_out g = Some (b, s') -> exists s1, GS.gz_out g1 = Some (b, s1)) ->
      (forall (g2 : GS.gzst) (gh : ZH.zgS),
         GzErrorS.gz_error_h (ZH.hooksS ZHooksD.G0) g1 err (Some s) (ZH.gs0 d2) = Prog.MRet (g2, gh) ->
         WR.gz_wokwc g2 /\ (GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g -> WR.gz_wokw g2)
         /\ GS.gz_avail_in g2 <= GS.gz_avail_in g) ->
      (forall q, GS.gz_next_in g = GS.GpBuf q -> GS.gz_size g <> 0 -> exists q1, GS.gz_next_in g1 = GS.GpBuf q1) ->
      (GS.gz_size g1 <> 0 -> exists b s k, GS.gz_in g1 = Some (b, s) /\ bmapS (DState.d_blocks d) LBL b = Some k
         /\ rw_cells psegsUS m3 (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in g1))]) ->
      cpost sp tp LB LBL (GSP.gzfp (bmapS (DState.d_blocks d) LBL) p g) lo m st d2 m3 LBL fc B ->
      DState.d_sched32 d2 = DState.d_sched32 d -> DState.d_cfg d2 = DState.d_cfg d ->
      DState.d_alloc_n d2 = DState.d_alloc_n d -> DState.d_blocks d2 = DState.d_blocks d ->
      rw_cells psegsUS m3 (bv_unsigned sp + -96)
        [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
      stk psegsUS m3 lo (bv_unsigned sp + -96) -> LM.mem_inv psegsUS m3 ->
      GSP.gzrep psegsUS gz_defrep gz_infrep m3 (bmapS (DState.d_blocks d) LBL) p g1 ->
      ((forall b k, GS.gz_msg_freed g1 = Some b -> bmapS (DState.d_blocks d) LBL b = Some k -> In k (LB ++ LBL)) ->
       GO.cstr psegsUS str_out m3 (bv_unsigned b0) s /\ 0 < bv_unsigned b0 /\ Z.of_nat (length s) <= 40
       /\ exists slack : list byte, GO.msg_slack psegsUS m3 (bv_unsigned b0) s slack
            /\ GO.kept_ro psegsUS SYS_B sched_fp rclientS (LB ++ LBL) (Z_to_bv 64 (bv_unsigned sp - 96)) tp (bv_unsigned b0)
                 (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ GO.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g1 (bv_unsigned b0)
                 (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
            /\ bv_unsigned b0 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47) ->
      comp_ibk (bmapS (DState.d_blocks d) LBL) g m m3 ->
      implM psegsUS
        (ZH.zliftS raw_malloc raw_free ZHooksD.G0
           (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g1 err (Some s))
                        (fun g2 => ZIface.sret (-1, g2, ef))) d2) st
        (comp_c_post5
           ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR (wz (if cor then CU.CP_320 else CU.CP_2d4)) (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 (wz p)
                 (wz err) b0 y13 y14 y15 y16 y17 y18 (if cor then y19 else wz (-1)) y20 y21 y22 y23 y24 y25 s10 s11
                 y28 y29 y30 y31)
            F3 (wz AddrUS.f_gz_error) fc None m3 (seg_rom psegsUS)).
  Proof.
    intros cor err s ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc0 fc m st d LB LBL lo B p g g1 ef j m3 d2 F3
           b0 y5 y6 y7 y9 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           PRE WH P0 P8 PB NEM ER32 ERS SX OUTK RES B1 C136 RP3 DS2 DC2 DA2 DB2 FR3 ST3 MI3 REP3 MSGP IBK3.
    set (L := bmapS (DState.d_blocks d) LBL) in *.
    assert (LD2 : bmapS (DState.d_blocks d2) LBL = L) by (unfold L; rewrite DB2; reflexivity).
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & STk & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA0. pose proof (@ATOP_hi rc) as HA1.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    
    pose proof WH as (MD & REP & HV & (WKc & NIc) & HIN).
    pose proof HIN as (NDB & HINB & HINJ).
    pose proof SX as (SXm & SXh & SXs & SXi & SXg & SXe & SXb & SXself).
    pose proof RP3 as ((MIk & STkk & RAk & RHk & LRk & RPk & SCk & ECk & SRk & LSk) & XPk & NDk & IDSk).
    set (X1 := GSP.gzfp L p g).
    assert (XIN : forall a, X1 a -> GC.gz_in_blks (LB ++ LBL) a).
    { intros a [Hs | (b & k & Hb & Hne & Lk & Hr)].
      - pose proof REP as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                           & (k & Lk & Ak & Sk) & _).
        destruct (HINB (GS.gz_self g) (or_introl eq_refl)) as (k' & Lk' & Ik').
        pose proof (eq_trans (eq_sym Lk') Lk) as Ek. injection Ek as <-.
        exists k'. split; [apply in_or_app; right; exact Ik'| lia].
      - destruct (HINB b Hb) as (k' & Lk' & Ik').
        pose proof (eq_trans (eq_sym Lk') Lk) as Ek. injection Ek as <-.
        exists k'. split; [apply in_or_app; right; exact Ik'| lia]. }
    assert (XBL : forall a, X1 a -> 0 <= a < ATOP).
    { intros a Ha. destruct (XIN a Ha) as (k & Ik & Hk).
      destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR Ik) as (KA0 & KS0 & KAB). lia. }
    assert (FBL : forall b k, GS.gz_msg_freed g1 = Some b -> L b = Some k -> In k (LB ++ LBL)).
    { intros b k HF Lk. unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b' s'] eqn:Em1; [discriminate HF|].
      destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as <-.
      assert (Em : GS.gz_msg g = GS.GzMsg b' s') by congruence. pose proof (GSP.in_owned_msg g b' s' Em) as IO.
      assert (IB : In b' (GS.gz_blks g)) by (unfold GSP.gz_owned in IO; destruct (GS.gz_blks g); [destruct IO| right; exact IO]).
      destruct (HINB b' IB) as (k' & Lk' & Ik').
      pose proof (eq_trans (eq_sym Lk') Lk) as Ek. injection Ek as <-.
      apply in_or_app; right; exact Ik'. }
    assert (EXF : forall a, GO.gz_error_x L p g1 a -> X1 a) by (intros a Ha; exact (comp_errx_fp L m p g g1 a REP SXg SXe Ha)).
     
    pose proof (@KIT.gzk_pre_k rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S rclientS
                  GZ_RHEAP_FRAME GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_PRELRO_FRAME TLSB0 GZ_RPRES_CLIENT
                  GZ_PRELRO_RPRES GZ_TLS_CLIENT GZ_RHEAP_TLS0 D T GZERROR_STACK_S
                  GO.GZERROR_TICKS 96 m st d LB LBL ra (wz (if cor then CU.CP_320 else CU.CP_2d4)) sp tp fc0 lo B X1 st
                  d2 m3 LBL fc) as CP.
    specialize (CP ltac:(clear; lia) eq_refl ltac:(clear - GZERR_DEPTH; lia)
                  ltac:(clear - GZERR_DEPTH; lia)
                  ltac:(clear - HT_ERR; lia) PRE RP3 XIN DS2 DC2 DA2
                  ltac:(replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia; exact ST3)
                  ltac:(destruct cor; cbv iota beta; unfold CU.CP_320, CU.CP_2d4; rewrite unsigned_lit by lia;
                        reflexivity)).
     
    destruct (gz_error_h_run g1 err (Some s) (ZH.gs0 d2)) as (g2 & gh1 & E1 & SC1 & CF1).
    destruct (gz_error_h_result g1 err (Some s) _ _ _ E1) as (alloc & EG2).
    destruct (RES g2 gh1 E1) as (WC2 & WS2 & A2).
    destruct (gz_error_m_errmsg g1 err s alloc NEM) as (e' & mm & EQ2 & EMM).
    destruct gh1 as [t1 sc1 cf1 sy1 er1 lg1]. cbn [ZH.gs_sched32 ZH.gs_cfg ZH.gs0] in SC1, CF1. subst sc1 cf1.
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) by lia.
    refine (ZK.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g1 err (Some s))
              (fun a hk => ZIface.sret (-1, a, ef)) d2 g2 t1 sy1 er1 lg1 (-1, g2, ef) t1 sy1 er1 [] st _ _ _ E1 _ _ _).
    { intros l. reflexivity. }
    {  
      eapply H_ERR.
      - apply unsigned_lit. lia.
      - exact (conj P0 P8).
      - exact ERS.
      - exact ER32.
      - cbv beta iota. rewrite LD2. exact (MSGP FBL).
      - rewrite EG2, EQ2 in WC2. exact (proj2 (proj2 (proj2 WC2))).
      - rewrite LD2. exact REP3.
      - rewrite LD2. unfold GSP.gz_in_heap. rewrite SXb. exact HIN.
      - exact CP. }
     
    intros d1 st1 ms1 (F' & fc' & FK & (POST1 & LKP)).
    destruct POST1 as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & LBL'
                       & -> & CP1 & BK1 & LK1 & REP1 & HIN1).
    rewrite LD2 in CP1, BK1. cbn [snd] in LKP.
    pose proof CP1 as ((MI1 & ST1 & RA1 & RH1 & LR1 & RP1 & SC1' & EC1 & SR1 & LS1) & XP1 & ND1 & IDS1).
    rewrite unsigned_lit in ST1 by lia.
    assert (FR1 : rw_cells psegsUS m' (bv_unsigned sp - 96)
                    [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
    { apply (KIT.gzk_keep_frame psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS rclientS
               GZ_RPRES_CLIENT GZ_RCLIENT_ABOVE LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp (GO.gz_error_x L p g1) lo m3 st1
               d1 m' LBL' fc' B (bv_unsigned sp - 96) _ CP1 ltac:(rewrite unsigned_lit by lia; reflexivity)).
      - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
        + intros HX. pose proof (XBL a (EXF a HX)). lia.
        + exact (KIT.gzk_frame_not_xsys psegsUS SYS_B RHEAP lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                   GZ_SCHED_BELOW D T 96 m st d LB LBL ra sp tp fc0 lo B
                   ltac:(clear - HD_WRITE; lia) PRE a ltac:(lia)).
      - replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact FR3. }
    apply (proj2 (ZK.zliftS_ret raw_malloc raw_free psegsUS _ ZHooksD.G0 (-1, g2, ef) d1 st1 _ _)).
    apply implMD_ret.
    apply comp_ret_glue.
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in * by lia.
    eapply (CU.cp_epi _ (bv_unsigned sp) lo j); [exact MI1| exact ST1| clear - LOD HD_WRITE GZERR_DEPTH; lia| exact FR1|].
    intros STF. rewrite wz_unsigned.
    apply evt_done.
     
    rewrite EQ2 in EG2. subst g2.
    assert (NODUP1 : List.NoDup (map blk_id LBL')).
    { pose proof (GZ_RHEAP_NODUP st1 (LB ++ LBL') m' RH1) as H. rewrite map_app in H.
      exact (NoDup_app_remove_l _ _ H). }
    assert (KEEPMAP : forall b5 s5', GS.gz_in g = Some (b5, s5') ->
              bmapS (DState.d_blocks d1) LBL' b5 = L b5).
    { intros b5 s5' Ein.
      assert (IB : In b5 (GS.gz_blks g)).
      { pose proof (GSP.in_owned_in g b5 s5' Ein) as IO. unfold GSP.gz_owned in IO.
        destruct (GS.gz_blks g); [destruct IO| right; exact IO]. }
      destruct (HINB b5 IB) as (k & Lk & Ik). fold L in Lk. rewrite Lk.
      assert (LU : ZHooksD.blk_lookup b5 (DState.d_blocks d2) = Some (blk_id k, blk_size k)).
      { rewrite <- LD2 in Lk. exact (GZ_BMAP_LOOKUP _ _ _ _ LRk Lk). }
      assert (NF : GS.gz_msg_freed g1 <> Some b5).
      { intros HF. unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b' s'] eqn:Em1; [discriminate HF|].
        destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HE. subst b'.
        assert (Em : GS.gz_msg g = GS.GzMsg b5 s') by congruence.
        exact (in_ne_msg g b5 s5' b5 s' (proj1 (NoDup_ListNoDup _) NDB) Ein Em eq_refl). }
      pose proof (LKP b5 _ LU NF) as LU1.
      assert (IK' : In k LBL') by (refine (LK1 b5 _ k LU LU1 _); rewrite LD2; exact Lk).
      apply (GZ_BMAP_KEEP (DState.d_blocks d2) LBL (DState.d_blocks d1) LBL' b5 k LRk LR1 NODUP1);
        [rewrite LD2; exact Lk| rewrite LU1, LU; reflexivity| exact IK']. }
    assert (KEEPMAPO : forall b5 s5', GS.gz_out g = Some (b5, s5') ->
              bmapS (DState.d_blocks d1) LBL' b5 = L b5).
    { intros b5 s5' Eout.
      assert (IB : In b5 (GS.gz_blks g)).
      { pose proof (GSP.in_owned_out g b5 s5' Eout) as IO. unfold GSP.gz_owned in IO.
        destruct (GS.gz_blks g); [destruct IO| right; exact IO]. }
      destruct (HINB b5 IB) as (k & Lk & Ik). fold L in Lk. rewrite Lk.
      assert (LU : ZHooksD.blk_lookup b5 (DState.d_blocks d2) = Some (blk_id k, blk_size k)).
      { rewrite <- LD2 in Lk. exact (GZ_BMAP_LOOKUP _ _ _ _ LRk Lk). }
      assert (NF : GS.gz_msg_freed g1 <> Some b5).
      { intros HF. unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b' s'] eqn:Em1; [discriminate HF|].
        destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HE. subst b'.
        assert (Em : GS.gz_msg g = GS.GzMsg b5 s') by congruence.
        exact (out_ne_msg g b5 s5' b5 s' (proj1 (NoDup_ListNoDup _) NDB) Eout Em eq_refl). }
      pose proof (LKP b5 _ LU NF) as LU1.
      assert (IK' : In k LBL') by (refine (LK1 b5 _ k LU LU1 _); rewrite LD2; exact Lk).
      apply (GZ_BMAP_KEEP (DState.d_blocks d2) LBL (DState.d_blocks d1) LBL' b5 k LRk LR1 NODUP1);
        [rewrite LD2; exact Lk| rewrite LU1, LU; reflexivity| exact IK']. }
    unfold comp_c_post5, GW.gz_w_post.
    do 14 eexists. exists F', fc', m', LBL'.
    split; [reflexivity|].
    split.
    {  
      assert (STK2 : stk psegsUS m' (bv_unsigned sp - 96) (bv_unsigned sp)).
      { pose proof (FR.stk_of_rw_cells psegsUS m' _ _ FR1) as SK. cbn [cells_size csize] in SK.
        replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
        replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) by lia. exact SK. }
      pose proof (KIT.gzk_tls_ok RHEAP RATPS GZ_RHEAP_TLS0 st (LB ++ LBL) m tp X1 HR HTP XIN) as XT.
      pose proof (@KIT.gzk_inv_extend rc psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                    rclientS GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                    GZ_RPRES_TRANS GZ_RPRES_WEAKEN GZ_RPRES_LIST GZ_RPRES_CLIENT GZ_PRELRO_RPRES GZ_TLS_CLIENT
                    D T 96 m st d LB LBL ra sp tp fc0 lo B X1 (GO.gz_error_x L p g1)
                    st d2 m3 LBL fc st1 d1 m' LBL' fc' ltac:(clear - HD_WRITE; lia) PRE RP3 XIN XT DS2 DC2 DA2
                    CP1 STK2) as EXT.
      apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL _ X1 lo m st1 d1 m' LBL' fc' B EXT).
      intros a [H|H]; [exact H| exact (EXF a H)]. }
    split.
    {  
      intros x ex Hx. rewrite <- DB2 in Hx. destruct (BK1 x ex Hx) as [H|H]; [left; exact H| right].
      intros k Ik Ek a Ha. exact (EXF a (H k Ik Ek a Ha)). }
    split.
    { intros x ex k Hx Hx1 Hk. rewrite <- DB2 in Hx, Hk. exact (LK1 x ex k Hx Hx1 Hk). }
     
    assert (CELL2 : GS.gz_size (GS.gz_set_errmsg e' mm g1) <> 0 ->
              exists b s k, GS.gz_in (GS.gz_set_errmsg e' mm g1) = Some (b, s)
                /\ bmapS (DState.d_blocks d1) LBL' b = Some k
                /\ rw_cells psegsUS m' (p + 136)
                     [GSP.c8 (GSP.gz_ptr_val (blk_addr k) (GS.gz_next_in (GS.gz_set_errmsg e' mm g1)))]).
    { intros SZ2. destruct (C136 SZ2) as (b5 & s5' & k & Ein & Lk & C5). exists b5, s5', k.
      split; [exact Ein| split].
      - rewrite (KEEPMAP b5 s5' ltac:(rewrite <- SXi; exact Ein)). exact Lk.
      - apply (KIT.gzk_keep_blk psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS
                 GZ_RPRES_BLK GZ_HEAP_APART_XSYS st LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp (GO.gz_error_x L p g1)
                 lo m3 st1 d1 m' LBL' fc' B (p + 136) _ CP1 RHk HTP); [| exact C5].
        intros a Ha. cbn [cells_size csize GSP.c8 Nat.add] in Ha. split.
        + apply XIN. left. lia.
        + intros [HX|[HX|(b & HF & (b' & k' & Hb' & Hk' & Hr))]]; [lia| lia|].
          destruct Hb' as [<-|[]].
          pose proof REP3 as (pa & ma & ia & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1
                              & zr2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & APT1).
          unfold GS.gz_msg_freed in HF. destruct (GS.gz_msg g1) as [|b'' s''] eqn:Em1; [discriminate HF|].
          destruct (GS.gz_err g1 =? ZIface.Z_MEM_ERROR); [discriminate HF|]. injection HF as HE. subst b''.
          pose proof (APT1 b k' (GSP.in_owned_msg g1 b s'' Em1) Hk') as AP1. lia. }
    split.
    {  
      split; [destruct WC2 as ((MDW & _) & _); exact MDW|].
      split; [exact REP1|].
      split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_have]; rewrite SXh; exact HV|].
      split; [exact (conj WC2 CELL2)| exact HIN1]. }
    split.
    {  
      split.
      - intros b5 s5' Ein. exists s5'. split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_in]; rewrite SXi;
          exact Ein|]. exact (KEEPMAP b5 s5' Ein).
      - intros b5 s5' Eout. destruct (OUTK b5 s5' Eout) as (s1' & Eo1). exists s1'.
        split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_out]; exact Eo1|].
        exact (KEEPMAPO b5 s5' Eout). }
    split.
    {  
      intros WHS. pose proof (WS2 WHS) as WKW2.
      split; [destruct WC2 as ((MDW & _) & _); exact MDW|].
      split; [exact REP1|].
      split; [cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_have]; rewrite SXh; exact HV|].
      split; [| exact HIN1].
      split; [exact WKW2| exact CELL2]. }
    split.
    { exact A2. }
    split.
    { intros q Eq SZ. destruct (B1 q Eq SZ) as (q1 & Eq1). exists q1.
      cbn [GS.gz_set_errmsg GS.gz_set_msg GS.gz_set_err GS.gz_next_in]. exact Eq1. }
     
    intros b5 s5' k5 a Ein Lk Ha.
    destruct (comp_inblk st m L LB LBL p g b5 s5' k5 HR REP HIN Ein Lk) as (_ & IK5 & KA5 & KB5 & _ & _).
    rewrite (comp_keep_byte st LB LBL _ tp _ lo m3 st1 d1 m' LBL' fc' B a CP1 RHk HTP
               ltac:(clear - Ha KA5 KB5 HA1; lia)
               (ex_intro _ k5 (conj (in_or_app _ _ _ (or_intror IK5)) Ha))
               (comp_inblk_not_errx st m L LB LBL p g g1 b5 s5' k5 a HR REP HIN SXg SXe Ein Lk Ha)).
    exact (IBK3 b5 s5' k5 a Ein Lk Ha).
  Qed.

  

  Lemma comp_body_dirErr :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
           (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z) (j : list byte) (q : Z) (gf : GS.gzst) (ef : list Z)
           (gh' : ZH.zgS),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g <> 0 -> GS.gz_next_in g = GS.GpBuf q ->
      WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)
        = Prog.MRet ((false, gf, ef), gh') ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20
                 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_58) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush ext lo B j q gf ef gh' WH PRE (MU1 & WM1 & MI1 & ST1 & FR1) SZ DR AVN NIQ WD.
    destruct (wr_direct_ghost _ _ _ _ _ _ _ _ WD) as (LG1 & SG1 & CG1 & ER1).
    specialize (ER1 eq_refl).
    destruct gh' as [tk1 sc1 cf1 sy1 er1 lg1]. cbn [ZH.gs_log ZH.gs_sched32 ZH.gs_cfg ZH.gs_errno ghost_of] in LG1, SG1, CG1, ER1.
    subst lg1 sc1 cf1.
    pose (GH1 := ZH.mkGS tk1 (DState.d_sched32 d) (DState.d_cfg d) sy1 er1 []).
    pose (G1 := if er1 =? WM.EAGAIN_W then GS.gz_set_again 1 gf else gf).
    pose (ME := fun (_ : unit) (hk : ZH.gzhooks ZH.zgS) =>
                  ZIface.sbind (GzErrorS.gz_error_h hk G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)))
                    (fun g2 => ZIface.sret (-1, g2, ef))).
    unfold GW.gz_comp_z.
    rewrite (zliftS_ext_gs0 _ (fun hk => ZIface.sbind ((fun _ _ => Prog.MRet (tt, GH1)) hk) (fun a => ME a hk)) d).
    2: { cbv beta. rewrite (comp_x_direrr g ext flush d gf ef _ SZ DR WD). reflexivity. }
    destruct (gz_error_ret_run G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) GH1)
      as (a2' & gh2 & E2 & S2 & C2).
    destruct gh2 as [tk2 sc2 cf2 sy2 er2 lg2]. cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. unfold GH1 in S2, C2.
    cbn [ZH.gs_sched32 ZH.gs_cfg] in S2, C2. subst sc2 cf2.
    match goal with |- implM _ _ _ ?POST ?MS0 =>
      refine (ZK.zliftS_seq raw_malloc raw_free psegsUS _ _ ZHooksD.G0 (fun _ _ => Prog.MRet (tt, GH1)) ME d tt tk1 sy1
                er1 [] a2' tk2 sy2 er2 lg2 st
                (fun r s ms => implM psegsUS (ZH.zliftS raw_malloc raw_free ZHooksD.G0 (ME (fst r)) (snd r)) s POST ms)
                POST MS0 eq_refl _ _ (fun d1 s1 ms1 H => H))
    end.
    { intros l. exact (lfr_gz_error_ret G1 WM.ZW_ERRNO (Some (StrError.strerror_m er1)) (fun g2 => (-1, g2, ef)) _ _ _ E2 l). }
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d tt GH1); [reflexivity| reflexivity|].
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & DIR & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & DR1C & _).
    assert (DR1 : GS.gz_direct g = 1) by (destruct DIR as [H|H]; [contradiction| exact H]).
    clear DIR.
    destruct (DR1C DR1) as (GON & GSN).
    destruct NIC as [(a' & Ha')|[(AV0 & _)|(q' & NIQ' & Q0 & AVP & QB)]];
      [rewrite NIQ in Ha'; discriminate Ha'| contradiction|].
    rewrite NIQ in NIQ'. injection NIQ' as <-.
    destruct (NI SZ) as (b & s & k & Ein & Lk & C136).
    rewrite GIN in Ein. injection Ein as <- <-.
    rewrite NIQ in C136. cbn [GSP.gz_ptr_val GSP.c8] in C136.
    pose proof REP as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 5 CL ltac:(cbn; lia)) as C28.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 14 CL ltac:(cbn; lia)) as C76.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C28, C76. cbn [Nat.add] in C28, C76.
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _).
    assert (ILV : GS.gz_in_live g = (q, q + GS.gz_avail_in g)).
    { unfold GS.gz_in_live. rewrite NIQ.
      replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact AVN). reflexivity. }
    rewrite ILV, GIN in BI. cbn [fst snd] in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & CINa).
    rewrite Lk in Lk'. injection Lk' as <-. subst iaw.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    
     
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (proj1 (proj2 HIN) bi IBB) as (kk & Lkk & Ikk).
    rewrite Lk in Lkk. injection Lkk as <-.
    assert (IKL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ikk).
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR IKL) as (KA0 & KS0 & KAB).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m k HR IKL) as KPOS.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
     
    destruct (KIT.gzk_cells_split psegsUS m (blk_addr k) [CB (Z.to_nat q) j1] _ _ CINa) as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by (clear - Q0; lia).
    replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) in CMID by ring.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    assert (SRCE : WM.in_src g ext = GS.gz_slice bsi q (q + GS.gz_avail_in g)).
    { unfold WM.in_src, WM.zfirst, WM.zskip, GS.gz_slice. rewrite NIQ, GIN. cbn [WM.buf_bytes].
      replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) by ring. reflexivity. }
    assert (LBS : length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)).
    { rewrite SRCE. unfold GS.gz_slice. rewrite length_firstn, length_skipn. clear - Hh Q0 AVP. lia. }
    assert (BYT : Forall (fun b => 0 <= b < 256) (WM.in_src g ext)).
    { rewrite SRCE. unfold GS.gz_slice. apply forall_firstn_keep, forall_skipn_keep. exact BLI. }
    pose proof (comp_state_align st m d LB LBL p g HR REP HIN) as PA.
    pose proof GZ_ERRNO_ALIGN as EAL. pose proof GZ_ERRNO_NONNULL as ENN0.
    unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in ENN0. rewrite <- HTP in EAL, ENN0.
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD HD_WRITE GZERR_DEPTH; lia) MU1).
    assert (KPC : forall A cs, rw_cells psegsUS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells psegsUS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree psegsUS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    pose proof (KPC _ _ C136 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C136'.
    pose proof (KPC _ _ C28 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C28'.
    pose proof (KPC _ _ C76 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C76'.
    assert (CIN1 : bytes_at psegsUS m1 (in_addr (blk_addr k) g) (map (Z_to_bv 8) (WM.in_src g ext))).
    { unfold in_addr. rewrite NIQ, SRCE. apply (bytes_at_agree psegsUS m m1 _ _ BAm). intros a Ha.
      rewrite length_map in Ha. unfold GS.gz_slice in Ha. rewrite length_firstn, length_skipn in Ha.
      apply KP. clear - Ha KA0 KAB Hh Hn' Q0 AVP. lia. }
    rewrite DR1 in C64'.
    apply (CU.cp_dav1 _ p 1 (GS.gz_avail_in g));
      [clear - PA; lia| clear - PB HAH; lia| clear; lia| clear; lia| clear - AVP QB W8 Q0 SZW; lia| exact AVN|
       exact C64'| exact C144'|].
    apply comp_eloc_leaf.
    rewrite (ret_pc_even CU.CP_70) by (unfold CU.CP_70; first [lia| reflexivity]).
    apply (CU.cp_eloc _ p (bv_unsigned tp + -164) (blk_addr k + q));
      [clear - PA; lia| clear - PB HAH; lia| clear - ENN0 TPRg; lia| exact EAL| exact C136'|].
     
    pose proof (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  D T 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(clear - HD_WRITE; lia) PRE) as INIT.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK ltac:(lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by lia.
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
    assert (XSB : forall a, p <= a < p + 248 -> X a) by (intros a Ha; left; exact Ha).
    destruct RG as (_ & _ & _ & RFD & _).
    replace (blk_addr k + q) with (in_addr (blk_addr k) g) by (unfold in_addr; rewrite NIQ; reflexivity).
    eapply (comp_dloop (S (Z.to_nat (GS.gz_avail_in g))) _ ra sp gp tp fc m st d LB LBL lo B X p (blk_addr k) (GS.gz_fd g)
              [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] F ext g m1 d
              (wz (GS.gz_again g)));
      [exact PRE| exact XIN| exact XSB| clear - PA; lia| clear - PB; lia| exact RFD| reflexivity| reflexivity|
       rewrite NIQ; exact Q0| unfold in_addr; rewrite NIQ; clear - KPOS Q0; lia| | | |
       unfold in_addr; rewrite NIQ; clear - KAB HAH Hh Hn' Q0 AVP; lia| clear - AVP QB W8 Q0 SZW; lia|
       clear; lia| exact LBS| exact BYT| exact RP1|
       reflexivity| reflexivity| reflexivity| symmetry; exact (ZK.zexit_gs0 d)| exact FR1| exact ST1|
       unfold in_addr; rewrite NIQ; exact C136'| exact C144'| exact C28'| exact C76'| exact CIN1| | ].
    -  
      intros a Ha. unfold in_addr in Ha. rewrite NIQ in Ha. rewrite HTP.
      apply (GZ_HEAP_APART_XSYS st (LB ++ LBL) m a HR). exists k. split; [exact IKL|].
      clear - Ha Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. left. clear - KAB HATOP Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. pose proof (APT bi k (GSP.in_owned_in g bi bsi GIN) Lk) as KAP.
      destruct KAP as [H|H]; [left| right]; clear - H Hh Hn' Q0 AVP; lia.
    -  
      intros gh2 m3 d3 w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 EQ.
      rewrite WD in EQ. discriminate EQ.
    -  
      intros k0 r gh2 m2 d2 w1 w5 w6 w7 w11 w13 w14 w15 w16 w17 w28 w29 w30 w31 K0 EQ GH DKE2 R0 RP2 DS2 DC2 DA2 FR2 ST2
             MI2 WMK2 C136e C144e C76e AG2.
      rewrite WD in EQ. injection EQ as EG EE EH.
      rewrite <- EH in GH.
      assert (ED2 : ZK.zexit GH1 d = d2) by (unfold GH1; rewrite GH; symmetry; exact DKE2).
      assert (EER : er1 = DslZlibS.zt_errno (DState.d_t d2)) by (apply (f_equal ZH.gs_errno) in GH; exact GH).
      assert (DB2 : DState.d_blocks d2 = DState.d_blocks d).
      { rewrite DKE2. unfold ZK.zexit. destruct d. reflexivity. }
      set (v := if er1 =? WM.EAGAIN_W then 1 else 0).
      assert (V01 : v = 0 \/ v = 1) by (unfold v; destruct (er1 =? WM.EAGAIN_W); [right| left]; reflexivity).
      assert (G1E : G1 = GS.gz_set_avail_in (GS.gz_avail_in g - k0)
                           (GS.gz_set_next_in (GS.GpBuf (q + k0)) (GS.gz_set_again v g))).
      { unfold G1, v. rewrite EG. destruct (er1 =? WM.EAGAIN_W).
        - exact (proj1 (g1_norm g ext q k0 1 NIQ)).
        - exact (proj2 (g1_norm g ext q k0 0 NIQ)). }
      eapply (comp_werr_pre _ ra sp gp tp fc m st d LB LBL lo B X p r
                [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] m2 d2 F);
        [exact PRE| exact RP2| exact XIN| exact XSB| exact DS2| exact DC2| exact DA2| clear - PA; lia| clear - PB; lia|
         exact FR2| reflexivity| exact ST2| exact MI2| exact C76e| rewrite <- EER; exact ER1|].
      intros m3 b0 MU3 WM3 MI3 RP3 FR3 ST3 C763 B1 B2 BA.
      apply evt_done. cbv beta. cbn [fst snd]. rewrite ED2. unfold ME. cbv beta.
      rewrite G1E. rewrite <- EER in B2, BA.
      unfold in_addr in C136e. rewrite NIQ in C136e.
      assert (AG3 : forall a, 0 <= a < 2^64 -> ~ (p + 76 <= a < p + 80) -> m3 (wa a) = m2 (wa a))
        by exact (munch1_agree _ _ m2 m3 MU3).
      assert (WMm3 : FR.wmono psegsUS m m3)
        by exact (FR.wmono_trans psegsUS _ _ _ (FR.wmono_trans psegsUS _ _ _ WM1 WMK2) WM3).
      assert (C136f : rw_cells psegsUS m3 (p + 136) [C8 (wz (blk_addr k + q + k0))]).
      { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C136e WM3). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG3; clear - Ha PB HAH; lia. }
      assert (C144f : rw_cells psegsUS m3 (p + 144) [C4 (wz (GS.gz_avail_in g - k0))]).
      { apply (GSP.rw_cells_agree psegsUS m2 m3 _ _ C144e WM3). intros a Ha. cbn [cells_size csize] in Ha.
        apply AG3; clear - Ha PB HAH; lia. }
      assert (C76f : rw_cells psegsUS m3 (p + 76) [C4 (wz v)]).
      { revert C763. unfold v. rewrite <- EER. change WM.EAGAIN_W with 11.
        destruct (er1 =? 11); intros C; exact C. }
      assert (AGm : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                      m3 (wa a) = m (wa a)).
      { intros a Ha H76 H136.
        pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
        rewrite (AG3 a ltac:(clear - Hb HAH; lia) H76).
        rewrite (AG2 a ltac:(clear - Hb HAH; lia) (XIN a Ha) H76 H136). exact (KP a Hb). }
      assert (REP3 : GSP.gzrep psegsUS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (GS.gz_set_avail_in (GS.gz_avail_in g - k0) (GS.gz_set_next_in (GS.GpBuf (q + k0))
                          (GS.gz_set_again v g)))).
      { refine (comp_gzrep_dir m m3 (Lof d LBL) p q k0 v (blk_addr k + q + k0) (GS.GpBuf (q + k0)) g bi bsi k REP WMm3
                  GSN GON NIQ GIN Lk eq_refl ltac:(clear - K0; lia) _ _ AGm C76f C136f C144f).
        - unfold GS.gz_s32, v. destruct (er1 =? WM.EAGAIN_W); lia.
        - intros _. ring. }
      eapply (comp_err_tail false WM.ZW_ERRNO (StrError.strerror_m er1) ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc
                fc m st d LB LBL lo B p g _ ef j m3 d2 F b0 _ _ _ _ _ _ _ _ _ _ (wz 0));
        [exact PRE| exact WH| clear - PA; lia| clear - PA; lia| clear - PB; lia| intros HE; vm_compute in HE; discriminate HE|
         unfold GS.gz_s32, WM.ZW_ERRNO; clear; lia| vm_compute; reflexivity| |
         intros b5 s5' E5; rewrite GON in E5; discriminate E5| | | | exact RP3| exact DS2| exact DC2| exact DA2| exact DB2|
         exact FR3| exact ST3| exact MI3| exact REP3|
         intros FBL; exact (comp_err_msg st m m3 LB LBL (Z_to_bv 64 (bv_unsigned sp - 96)) tp _ p _ b0 er1 HR MI3 REP3 FBL
                              B1 B2 BA)|
         exact (comp_ibk_fp st m m3 _ LB LBL p g HR REP HIN AGm)].
      +  
        unfold gz_samexo. cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_mode GS.gz_have GS.gz_size
          GS.gz_in GS.gz_msg GS.gz_err GS.gz_blks GS.gz_self]. repeat split; reflexivity.
      +  
        apply comp_err_res.
        * intros HE; vm_compute in HE; discriminate HE.
        * split; [exact (wokc_dir_step g q k0 v (proj1 WK) SZ NIQ ltac:(clear - K0; lia) V01)| exact WX].
        * intros (_ & _ & _ & (WKs & _) & _). destruct WKs as (WKs & WXs).
          split; [exact (wok_dir_step g q k0 v WKs SZ NIQ ltac:(clear - K0; lia) V01)| exact WXs].
        * cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_avail_in]. clear - K0; lia.
      + intros q2 _ _. exists (q + k0). reflexivity.
      + intros _. exists bi, bsi, k. split; [exact GIN|]. split; [exact Lk|].
        cbn [GSP.gz_ptr_val GSP.c8 GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        replace (blk_addr k + (q + k0)) with (blk_addr k + q + k0) by ring. exact C136f.
  Qed.
  

  Lemma comp_body_dirOK :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
           (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z) (j : list byte) (q : Z) (gf : GS.gzst) (ef : list Z)
           (gh' : ZH.zgS),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 -> GS.gz_avail_in g <> 0 -> GS.gz_next_in g = GS.GpBuf q ->
      WM.wr_direct (ZH.hooksS ZHooksD.G0) (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)
        = Prog.MRet ((true, gf, ef), gh') ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20
                 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_58) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush ext lo B j q gf ef gh' WH PRE (MU1 & WM1 & MI1 & ST1 & FR1) SZ DR AVN NIQ WD.
    destruct (wr_direct_mret (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)) as (ok2 & g2 & e2 & gh2 & WD2 & LG).
    rewrite WD in WD2. injection WD2 as <- <- <- <-.
    unfold GW.gz_comp_z.
    eapply (KIT.gzk_zlift_nolog raw_malloc raw_free psegsUS _ ZHooksD.G0 _ d (0, gf, ef) gh').
    { unfold WM.gz_comp_x.
      destruct (Z.eqb_spec (GS.gz_size g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0].
      destruct (Z.eqb_spec (GS.gz_direct g) 0) as [E|_]; [contradiction|].
      cbn -[WM.wr_direct WM.gz_comp_tail ZH.hooksS ZH.gs0].
      unfold ZIface.sbind. cbv beta. change (ZH.gs0 d) with (ghost_of d). rewrite WD. reflexivity. }
    { exact LG. }
     
    pose proof WH as (MD & REP & HV & (WK & NI) & HIN).
    destruct (comp_fields m _ p g REP) as (C40 & C64 & C144 & RG).
    pose proof WK as ((MDW & W2 & W8 & DIR & _ & _ & _ & _ & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & (bi & bsi & GIN & LBI & BLI) & NIC & DR1C & _).
    assert (DR1 : GS.gz_direct g = 1) by (destruct DIR as [H|H]; [contradiction| exact H]).
    clear DIR.
    destruct (DR1C DR1) as (GON & GSN).
    destruct NIC as [(a' & Ha')|[(AV0 & _)|(q' & NIQ' & Q0 & AVP & QB)]];
      [rewrite NIQ in Ha'; discriminate Ha'| contradiction|].
    rewrite NIQ in NIQ'. injection NIQ' as <-.
    destruct (NI SZ) as (b & s & k & Ein & Lk & C136).
    rewrite GIN in Ein. injection Ein as <- <-.
    rewrite NIQ in C136. cbn [GSP.gz_ptr_val GSP.c8] in C136.
    pose proof REP as (pa & ma & iaw & oa & nx & stw & jk & hw & efw & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & BS & CL & _ & _ & _ & _ & _ & (Hpb & Hpc & Hmsg & Hbuf & Hs) & _ & _ & APT).
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 5 CL ltac:(cbn; lia)) as C28.
    pose proof (KIT.gzk_cells_nth psegsUS m p _ 14 CL ltac:(cbn; lia)) as C76.
    cbn [GSP.gz_cells firstn nth cells_size csize GSP.c4 GSP.c8] in C28, C76. cbn [Nat.add] in C28, C76.
    assert (BU : GSP.gz_bufs g = true) by (unfold GSP.gz_bufs; rewrite (proj2 (Z.eqb_neq _ _) SZ); reflexivity).
    destruct (Hbuf BU) as (BI & _).
    assert (ILV : GS.gz_in_live g = (q, q + GS.gz_avail_in g)).
    { unfold GS.gz_in_live. rewrite NIQ.
      replace (GS.gz_avail_in g =? 0) with false by (symmetry; apply Z.eqb_neq; exact AVN). reflexivity. }
    rewrite ILV, GIN in BI. cbn [fst snd] in BI.
    destruct BI as ((k' & Lk' & HA' & Hn') & Hlh & Hh & j1 & j2 & CINa).
    rewrite Lk in Lk'. injection Lk' as <-. subst iaw.
    pose proof PRE as ((HR & _ & _ & _ & HSPB & (SC & ST & LOD & MI & SAP & TPR) & _ & _ & HATOP & _) & (HTP & _)).
    pose proof (@ATOP_lo rc) as HA. pose proof (@ATOP_hi rc) as HAH.
    pose proof (bv_unsigned_in_range _ sp) as SPR. unfold bv_modulus in SPR.
    pose proof (bv_unsigned_in_range _ tp) as TPRg. unfold bv_modulus in TPRg.
    
    assert (IBB : In bi (GS.gz_blks g)).
    { pose proof (GSP.in_owned_in g bi bsi GIN) as H. unfold GSP.gz_owned in H.
      destruct (GS.gz_blks g); [destruct H| right; exact H]. }
    destruct (proj1 (proj2 HIN) bi IBB) as (kk & Lkk & Ikk).
    rewrite Lk in Lkk. injection Lkk as <-.
    assert (IKL : In k (LB ++ LBL)) by (apply in_or_app; right; exact Ikk).
    destruct (GZ_RHEAP_BELOW st (LB ++ LBL) m k HR IKL) as (KA0 & KS0 & KAB).
    pose proof (GZ_RHEAP_POS st (LB ++ LBL) m k HR IKL) as KPOS.
    assert (PB : 0 <= p /\ p + 248 <= ATOP).
    { assert (H0 := comp_gzfp_below_r st m _ LB LBL p g p HR REP HIN ltac:(left; clear; lia)).
      assert (H1 := comp_gzfp_below_r st m _ LB LBL p g (p + 247) HR REP HIN ltac:(left; clear; lia)). clear - H0 H1. lia. }
    destruct (KIT.gzk_cells_split psegsUS m (blk_addr k) [CB (Z.to_nat q) j1] _ _ CINa) as (_ & CMID & _).
    cbn [cells_size csize] in CMID. rewrite Nat.add_0_r, Z2Nat.id in CMID by (clear - Q0; lia).
    replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) in CMID by ring.
    pose proof (rw_cells_bytes_at _ _ _ _ CMID) as BAm. cbn [cells_bytes cbytes app] in BAm. rewrite app_nil_r in BAm.
    assert (SRCE : WM.in_src g ext = GS.gz_slice bsi q (q + GS.gz_avail_in g)).
    { unfold WM.in_src, WM.zfirst, WM.zskip, GS.gz_slice. rewrite NIQ, GIN. cbn [WM.buf_bytes].
      replace (q + GS.gz_avail_in g - q) with (GS.gz_avail_in g) by ring. reflexivity. }
    assert (LBS : length (WM.in_src g ext) = Z.to_nat (GS.gz_avail_in g)).
    { rewrite SRCE. unfold GS.gz_slice. rewrite length_firstn, length_skipn. clear - Hh Q0 AVP. lia. }
    assert (BYT : Forall (fun b => 0 <= b < 256) (WM.in_src g ext)).
    { rewrite SRCE. unfold GS.gz_slice. apply forall_firstn_keep, forall_skipn_keep. exact BLI. }
    pose proof (comp_state_align st m d LB LBL p g HR REP HIN) as PA.
    pose proof GZ_ERRNO_ALIGN as EAL. pose proof GZ_ERRNO_NONNULL as ENN0.
    unfold GZ_ERRNO_NONNULL_lawSU.GZ_ERRNO_NONNULL in ENN0. rewrite <- HTP in EAL, ENN0.
     
    assert (KP := comp_frame_keep m m1 (bv_unsigned sp) lo HATOP ltac:(clear - LOD HD_WRITE GZERR_DEPTH; lia) MU1).
    assert (KPC : forall A cs, rw_cells psegsUS m A cs -> 0 <= A -> A + Z.of_nat (cells_size cs) <= ATOP ->
                    rw_cells psegsUS m1 A cs).
    { intros A cs C H0 H1. apply (GSP.rw_cells_agree psegsUS m m1 _ _ C WM1). intros a Ha. apply KP.
      clear - H0 H1 Ha. lia. }
    pose proof (KPC _ _ C64 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C64'.
    pose proof (KPC _ _ C144 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C144'.
    pose proof (KPC _ _ C136 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C136'.
    pose proof (KPC _ _ C28 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C28'.
    pose proof (KPC _ _ C76 ltac:(clear - PB; lia) ltac:(cbn [cells_size csize Nat.add]; clear - PB; cbn; lia)) as C76'.
    assert (CIN1 : bytes_at psegsUS m1 (in_addr (blk_addr k) g) (map (Z_to_bv 8) (WM.in_src g ext))).
    { unfold in_addr. rewrite NIQ, SRCE. apply (bytes_at_agree psegsUS m m1 _ _ BAm). intros a Ha.
      rewrite length_map in Ha. unfold GS.gz_slice in Ha. rewrite length_firstn, length_skipn in Ha.
      apply KP. clear - Ha KA0 KAB Hh Hn' Q0 AVP. lia. }
    rewrite DR1 in C64'.
    apply (CU.cp_dav1 _ p 1 (GS.gz_avail_in g));
      [clear - PA; lia| clear - PB HAH; lia| clear; lia| clear; lia| clear - AVP QB W8 Q0 SZW; lia| exact AVN|
       exact C64'| exact C144'|].
    apply comp_eloc_leaf.
    rewrite (ret_pc_even CU.CP_70) by (unfold CU.CP_70; first [lia| reflexivity]).
    apply (CU.cp_eloc _ p (bv_unsigned tp + -164) (blk_addr k + q));
      [clear - PA; lia| clear - PB HAH; lia| clear - ENN0 TPRg; lia| exact EAL| exact C136'|].
    pose proof (KIT.gzk_inv_init psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS RATPS prelro0S
                  GZ_RHEAP_FRAME GZ_RHEAP_BELOW GZ_RAUXV_FRAME GZ_SCHED_FRAME GZ_SCHED_BELOW GZ_RPRES_STK
                  D T 96 m st d LB LBL ra sp tp fc lo B m1
                  ltac:(clear - HD_WRITE; lia) PRE) as INIT.
    assert (STF1 : stk psegsUS m1 lo (bv_unsigned sp)).
    { pose proof (FR.stk_of_rw_cells psegsUS m1 _ _ FR1) as SK. cbn [cells_size csize] in SK.
      replace (bv_unsigned sp + -96 + Z.of_nat 96) with (bv_unsigned sp) in SK by lia.
      exact (FR.stk_merge psegsUS m1 lo (bv_unsigned sp + -96) (bv_unsigned sp) ST1 SK ltac:(lia)). }
    replace (bv_unsigned sp + -96) with (bv_unsigned sp - 96) in MU1 by lia.
    specialize (INIT MU1 WM1 MI1 STF1).
    replace (bv_unsigned sp - 96) with (bv_unsigned sp + -96) in MU1 by lia.
    set (X := GSP.gzfp (Lof d LBL) p g).
    assert (RP1 : cpost sp tp LB LBL X lo m st d m1 LBL fc B).
    { apply (KIT.gzk_cpost_weaken psegsUS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS GZ_RPRES_WEAKEN
               sp tp LB LBL (fun _ => False) X lo m st d m1 LBL fc B INIT). intros x []. }
    assert (XIN : forall a, X a -> GC.gz_in_blks (LB ++ LBL) a)
      by (intros a Ha; exact (comp_gzfp_listed_r m _ LB LBL p g a REP HIN Ha)).
    assert (XSB : forall a, p <= a < p + 248 -> X a) by (intros a Ha; left; exact Ha).
    destruct RG as (_ & _ & _ & RFD & _).
    replace (blk_addr k + q) with (in_addr (blk_addr k) g) by (unfold in_addr; rewrite NIQ; reflexivity).
    eapply (comp_dloop (S (Z.to_nat (GS.gz_avail_in g))) _ ra sp gp tp fc m st d LB LBL lo B X p (blk_addr k) (GS.gz_fd g)
              [CB 8 j; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] F ext g m1 d
              (wz (GS.gz_again g)));
      [exact PRE| exact XIN| exact XSB| clear - PA; lia| clear - PB; lia| exact RFD| reflexivity| reflexivity|
       rewrite NIQ; exact Q0| unfold in_addr; rewrite NIQ; clear - KPOS Q0; lia| | | |
       unfold in_addr; rewrite NIQ; clear - KAB HAH Hh Hn' Q0 AVP; lia| clear - AVP QB W8 Q0 SZW; lia|
       clear; lia| exact LBS| exact BYT| exact RP1|
       reflexivity| reflexivity| reflexivity| symmetry; exact (ZK.zexit_gs0 d)| exact FR1| exact ST1|
       unfold in_addr; rewrite NIQ; exact C136'| exact C144'| exact C28'| exact C76'| exact CIN1| | ].
    - intros a Ha. unfold in_addr in Ha. rewrite NIQ in Ha. rewrite HTP.
      apply (GZ_HEAP_APART_XSYS st (LB ++ LBL) m a HR). exists k. split; [exact IKL|].
      clear - Ha Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. left. clear - KAB HATOP Hh Hn' Q0 AVP. lia.
    - unfold in_addr. rewrite NIQ. pose proof (APT bi k (GSP.in_owned_in g bi bsi GIN) Lk) as KAP.
      destruct KAP as [H|H]; [left| right]; clear - H Hh Hn' Q0 AVP; lia.
    -  
      intros gh2 m3 d3 w1 w5 w6 w7 w10 w11 w12 w13 w14 w15 w16 w17 w28 w29 w30 w31 EQ GH DKE3 RP3 DS3 DC3 DA3 FR3 ST3
             MI3 WMK3 C136f C144f C76f AG3.
      rewrite WD in EQ. injection EQ as EG EE EH.
      eapply (CU.cp_epi _ (bv_unsigned sp) lo j); [exact MI3| exact ST3| clear - LOD HD_WRITE GZERR_DEPTH; lia| exact FR3|].
      intros STF. rewrite wz_unsigned.
      apply evt_done.
      assert (DD : ZK.zexit gh' d = d3) by (rewrite EH, GH; symmetry; exact DKE3).
      rewrite <- DD in RP3.
      rewrite EG, NIQ. cbn [WM.ptr_add].
      replace (GS.gz_avail_in g - GS.gz_avail_in g) with 0 by ring.
      unfold in_addr in C136f. rewrite NIQ in C136f.
      assert (WMm3 : FR.wmono psegsUS m m3) by exact (FR.wmono_trans psegsUS _ _ _ WM1 WMK3).
      assert (AGm : forall a, GSP.gzfp (Lof d LBL) p g a -> ~ (p + 76 <= a < p + 80) -> ~ (p + 136 <= a < p + 148) ->
                      m3 (wa a) = m (wa a)).
      { intros a Ha H76 H136.
        pose proof (comp_gzfp_below_r st m _ LB LBL p g a HR REP HIN Ha) as Hb.
        rewrite (AG3 a ltac:(clear - Hb HAH; lia) (XIN a Ha) H76 H136). exact (KP a Hb). }
      assert (REP3 : GSP.gzrep psegsUS gz_defrep gz_infrep m3 (Lof d LBL) p
                       (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g)) (GS.gz_set_again 0 g))))
        by exact (comp_gzrep_dirdone m m3 (Lof d LBL) p (blk_addr k + q + GS.gz_avail_in g)
                    (GS.GpBuf (q + GS.gz_avail_in g)) g REP WMm3 GSN GON AGm C76f C136f C144f).
      assert (CELL : GS.gz_size (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g))
                       (GS.gz_set_again 0 g))) <> 0 ->
                exists b s k0, GS.gz_in (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g))
                                 (GS.gz_set_again 0 g))) = Some (b, s)
                  /\ Lof d LBL b = Some k0
                  /\ rw_cells psegsUS m3 (p + 136) [GSP.c8 (GSP.gz_ptr_val (blk_addr k0) (GS.gz_next_in
                       (GS.gz_set_avail_in 0 (GS.gz_set_next_in (GS.GpBuf (q + GS.gz_avail_in g)) (GS.gz_set_again 0 g)))))]).
      { intros _. exists bi, bsi, k. split; [exact GIN|]. split; [exact Lk|].
        cbn [GSP.gz_ptr_val GSP.c8 GS.gz_next_in GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again].
        replace (blk_addr k + (q + GS.gz_avail_in g)) with (blk_addr k + q + GS.gz_avail_in g) by ring. exact C136f. }
      unfold comp_c_post5, GW.gz_w_post.
      do 14 eexists. exists F, fc, m3, LBL.
      split; [reflexivity|].
      split; [exact RP3|].
      split; [intros x e H; left; exact H|].
      split; [intros x e k0 H1 H2 H3; exact (BMAP_IN _ _ _ _ H3)|].
      split.
      { split; [exact MDW|]. split; [exact REP3|]. split; [exact HV|]. split; [| exact HIN].
        split; [split; [exact (wokc_dirdone g q (proj1 WK) SZ NIQ ltac:(clear - AVP; lia))| exact WX]| exact CELL]. }
      split; [split; intros b0 s0' E0; exists s0'; split; [exact E0| reflexivity| exact E0| reflexivity]|].
      split.
      { intros (_ & _ & _ & (WKs & _) & _).
        split; [exact MDW|]. split; [exact REP3|]. split; [exact HV|]. split; [| exact HIN].
        split; [exact (wok_dirdone g q WKs NIQ Q0 ltac:(clear - AVP; lia) QB)| exact CELL]. }
      split; [cbn [GS.gz_set_avail_in GS.gz_set_next_in GS.gz_set_again GS.gz_avail_in]; clear - AVP; lia|].
      split; [intros q2 _ _; exists (q + GS.gz_avail_in g); reflexivity|].
      exact (comp_ibk_fp st m m3 _ LB LBL p g HR REP HIN AGm).
    -  
      intros k0 r gh2 m2 d2 w1 w5 w6 w7 w11 w13 w14 w15 w16 w17 w28 w29 w30 w31 K0 EQ.
      rewrite WD in EQ. discriminate EQ.
  Qed.

  

  Lemma comp_body_dir :
    forall (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
           (y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31 : word)
           (F : bvmap 5 word) (fc : bv 32) (m m1 : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z)
           (g : GS.gzst) (flush : Z) (ext : list Z) (lo B : Z) (j : list byte),
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      comp_handoff ra sp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 lo m m1 j ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 ->
      (GS.gz_avail_in g <> 0 -> exists q, GS.gz_next_in g = GS.GpBuf q) ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR y1 (wz (bv_unsigned sp + -96)) gp tp y5 y6 y7 (wz p) y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20
                 y21 y22 y23 y24 y25 s10 s11 y28 y29 y30 y31)
            F (wz CU.CP_58) fc None m1 (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
           y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
           F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DR HNQ.
    destruct (Z.eq_dec (GS.gz_avail_in g) 0) as [AV0|AVN].
    - exact (comp_body_dirA0 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
               y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
               F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DR AV0).
    - destruct (HNQ AVN) as (q & NIQ).
      destruct (wr_direct_mret (S (Z.to_nat (GS.gz_avail_in g))) g ext (ghost_of d)) as (ok & gf & ef & gh' & WD & _).
      destruct ok.
      + exact (comp_body_dirOK ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
                 F fc m m1 st d LB LBL p g flush ext lo B j q gf ef gh' WH PRE HO SZ DR AVN NIQ WD).
      + exact (comp_body_dirErr ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                 y1 y5 y6 y7 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y28 y29 y30 y31
                 F fc m m1 st d LB LBL p g flush ext lo B j q gf ef gh' WH PRE HO SZ DR AVN NIQ WD).
  Qed.

   
  Lemma comp_path_dir_c :
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (p : Z) (g : GS.gzst)
           (flush : Z) (ext : list Z) (lo B : Z),
      bv_unsigned a0 = p ->
      GW.gz_whandle_c psegsUS bmapS gz_defrep gz_infrep m d LBL p g ->
      cpre D T m st d LB LBL ra sp tp fc lo B ->
      GS.gz_size g <> 0 -> GS.gz_direct g <> 0 ->
      (GS.gz_avail_in g <> 0 -> exists q, GS.gz_next_in g = GS.GpBuf q) ->
      implM psegsUS (GW.gz_comp_z g ext flush d) st
        (comp_c_post5 ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (wz AddrUS.f_gz_comp) fc None m (seg_rom psegsUS)).
  Proof.
    intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           F fc m st d LB LBL p g flush ext lo B HA0 WH PRE SZ DR HNQ.
    refine (implM_evt psegsUS _ _ _ _ _ _ (fun ms1 H1 => H1)).
    apply (comp_entry_prologue _ ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3
             t4 t5 t6 F fc m st d LB LBL p g lo B HA0 WH PRE SZ).
    intros m1 j HO.
    exact (comp_body_dir ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
             _ _ _ _ F fc m m1 st d LB LBL p g flush ext lo B j WH PRE HO SZ DR HNQ).
  Qed.

   
  Lemma comp_strict_gpbuf : forall (m : mem) (d : DS) (LBL : list block) (p : Z) (g : GS.gzst),
    GW.gz_whandle psegsUS bmapS gz_defrep gz_infrep m d LBL p g -> GS.gz_size g <> 0 ->
    GS.gz_avail_in g <> 0 -> exists q, GS.gz_next_in g = GS.GpBuf q.
  Proof.
    intros m d LBL p g (MD & REP & HV & (WK & NI) & HIN) SZ AVN.
    destruct WK as ((MDW & W2 & W8 & DIR & SK & AG & RS & FN & S0 & SN) & WX).
    destruct (SN SZ) as (SZW & _ & NIC & _).
    destruct NIC as [(AV0 & _)|(q & NIQ & _)]; [contradiction| exists q; exact NIQ].
  Qed.

End GzCompPathsU.
