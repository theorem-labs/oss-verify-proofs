(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_pieces Printf_sn Printf_lines.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DP Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import RDriver_kit RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import F_printf_iface F_pop_arg Pf_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpPres.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DP.Sp Require Import PSpMD.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_vnote.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import P_fr_lib.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_model.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope dmd_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

 
 
 
Definition wnote (W : list (Z * Z)) (lo hi : Z) : Prop :=
  Forall (fun iv : Z * Z => (lo <= fst iv /\ snd iv <= hi) \/ (fst iv = RSTDOUT /\ snd iv = RSTDOUT + 232) \/ (fst iv = RSTDOUT_BUF /\ snd iv = RSTDOUT_BUF + 1024)) W.

Lemma wnote_disjoint : forall W lo hi A n, wnote W lo hi -> (A + n <= lo \/ hi <= A) ->
  (A + n <= RSTDOUT \/ RSTDOUT + 232 <= A) -> (A + n <= RSTDOUT_BUF \/ RSTDOUT_BUF + 1024 <= A) -> disjoint_from W A n.
Proof.
  intros W lo hi A n HW HA HB HC. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wnote_outside : forall W lo hi x, wnote W lo hi -> (x < lo \/ hi <= x) ->
  ~ (RSTDOUT <= x < RSTDOUT + 232) -> ~ (RSTDOUT_BUF <= x < RSTDOUT_BUF + 1024) -> outside W x.
Proof.
  intros W lo hi x HW Hx HB HC. induction W as [|[l h] W IH]; cbn; [exact I|].
  inversion HW as [|iv W' F1 F2]; subst. cbn in F1. split; [lia| apply IH; exact F2].
Qed.

Lemma wnote_of_wbelow_app : forall W lo hi, wbelow W lo hi -> wnote (W ++ [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]) lo hi.
Proof.
  intros W lo hi HW. apply Forall_app. split.
  - eapply Forall_impl; [| exact HW]. intros [l h] [F1 F2]. left. cbn in *. lia.
  - constructor; [right; left; cbn; lia|]. constructor; [right; right; cbn; lia| constructor].
Qed.

 
Lemma bytes_at_u64s_prefix : forall m A (ws : list word) (rest : list byte) k,
  bytes_at psegsUS m A (u64s ws ++ rest) -> bytes_at psegsUS m A (u64s (firstn k ws)).
Proof.
  intros m A ws rest k B. rewrite <- (firstn_skipn k ws) in B. rewrite u64s_app, <- app_assoc in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

Lemma mod16_mod8_off : forall sp k, sp mod 16 = 0 -> (sp + 8 * k) mod 8 = 0.
Proof.
  intros sp k H. pose proof (Z_div_mod_eq_full sp 16) as E. rewrite H, Z.add_0_r in E. rewrite E.
  replace (16 * (sp / 16) + 8 * k) with ((2 * (sp / 16) + k) * 8) by lia. apply Z_mod_mult.
Qed.

 
 
 
Lemma udigits_aux_length : forall f v, (length (udigits_aux v f) <= f)%nat.
Proof.
  induction f as [|f IH]; intros v; cbn [udigits_aux length]; [lia|].
  destruct (v =? 0); cbn [length]; [lia|]. rewrite length_app. cbn [length]. specialize (IH (v / 10)). lia.
Qed.
Lemma udecZ_length : forall v, (1 <= length (udecZ v) <= 24)%nat.
Proof.
  intros v. unfold udecZ, dec_fuel. destruct (v =? 0) eqn:E; cbn [length]; [lia|].
  change (udigits_aux v 24) with (if v =? 0 then [] else udigits_aux (v / 10) 23 ++ [48 + v mod 10]).
  rewrite E. rewrite length_app. cbn [length]. pose proof (udigits_aux_length 23 (v / 10)). lia.
Qed.
Lemma sdecZ_length : forall v, (1 <= length (sdecZ v) <= 25)%nat.
Proof.
  intros v. unfold sdecZ. pose proof (udecZ_length (- v)). pose proof (udecZ_length v). destruct (v <? 0); cbn [length]; lia.
Qed.
Lemma udecN_length : forall n, (1 <= length (udecN n) <= 24)%nat.
Proof.
  intros n. unfold udecN. apply udecZ_length.
Qed.
Lemma hex_aux_length : forall k v acc, length (hex_aux k v acc) = (k + length acc)%nat.
Proof.
  induction k as [|k IH]; intros v acc; cbn [hex_aux]; [reflexivity|]. rewrite IH. cbn [length]. lia.
Qed.
Lemma hex16_length : forall v, length (hex16 v) = 16%nat.
Proof.
  intros v. unfold hex16. rewrite hex_aux_length. reflexivity.
Qed.

 
 
 
Abbreviation vnote_d := PA_model.vnote_d (only parsing).
Abbreviation vnote_em := PA_model.vnote_em (only parsing).

Lemma vnote_d_same : forall fold l (d : DS),
  d_arena (vnote_d fold l d) = d_arena d /\ d_h (vnote_d fold l d) = d_h d /\ d_t (vnote_d fold l d) = d_t d
  /\ d_blocks (vnote_d fold l d) = d_blocks d /\ d_prog (vnote_d fold l d) = d_prog d /\ d_cfg (vnote_d fold l d) = d_cfg d
  /\ d_sched32 (vnote_d fold l d) = d_sched32 d /\ d_alloc_n (vnote_d fold l d) = d_alloc_n d
  /\ d_pc (vnote_d fold l d) = d_pc d /\ d_fe (vnote_d fold l d) = d_fe d /\ d_live (vnote_d fold l d) = d_live d.
Proof.
  intros fold l d. unfold vnote_d. destruct (d_terse d); [| destruct (262144 <? d_out_written d + zlength l)]; dvcbn; repeat split; reflexivity.
Qed.

Section FrNote.
  Context {rc : runConstT}.
  #[local] Abbreviation mem := (word -> option byte).
  Variable librep : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.
   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis TW : towrite_stmt.

  #[local] Abbreviation MINV := (MemInvSU librep hp).

   
   
   
  Lemma arena_chain_frame_note : forall st LB m m' W lo hi head ar LA,
    arena_chain psegsUS m head ar LA -> RHEAP st LB m -> (forall b, In b LA -> In b LB) ->
    munch W m m' -> wmono psegsUS m m' -> wnote W lo hi -> ATOP <= lo ->
    arena_chain psegsUS m' head ar LA.
  Proof using.
    intros st LB m m' W lo hi head ar LA CH HP SUB MU WM WB CE. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
      eapply wnote_disjoint; [exact WB| | |].
      { left. cbn. lia. }
      { cbn. destruct R5 as [R5|R5]; [left|right]; lia. }
      { cbn. destruct R5 as [R5|R5]; [left|right]; lia. }
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma aef_cells_frame_note : forall m m' W lo hi (d : DS),
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d -> munch W m m' -> wmono psegsUS m m' -> wnote W lo hi -> AddrUS.img_hi <= lo ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d.
  Proof using.
    intros m m' W lo hi d (A1 & A2 & A3 & rest & LR & A4) MU WM WB GT. unfold PAEF_BLOCK, PAEF_EXT in *.
    split; [| split; [| split]].
    - eapply rw_cells_transport; [exact A1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact A2| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact A3| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact A4| exact MU| exact WM|].
      change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
  Qed.

  Lemma stdout_ptr_cells_frame_note : forall m m' W lo hi,
    stdout_ptr_cells m -> munch W m m' -> wmono psegsUS m m' -> wnote W lo hi -> AddrUS.img_hi <= lo -> stdout_ptr_cells m'.
  Proof using.
    intros m m' W lo hi UU MU WM WB GT. unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UU as [U1 U2]. split.
    - eapply rw_cells_transport; [exact U1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact U2| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
  Qed.

  Lemma prelro_cells0_frame_note : forall m m' W lo hi,
    prelro_cells0 m -> munch W m m' -> wnote W lo hi -> AddrUS.img_hi <= lo -> prelro_cells0 m'.
  Proof using.
    intros m m' W lo hi UR MU WB GT a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (UR a Ha).
    apply MU. unfold wz. rewrite unsigned_lit by lia. eapply wnote_outside; [exact WB| lia| lia| lia].
  Qed.

   
  Lemma sys_cells_frame_note : forall m m' W lo hi (z : SysState.sysS),
    TrampSysStmtSU.sys_cells m z -> munch W m m' -> wmono psegsUS m m' -> wnote W lo hi -> AddrUS.img_hi <= lo ->
    TrampSysStmtSU.sys_cells m' z.
  Proof using.
    intros m m' W lo hi z SC MU WM WB GT.
    unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
    destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
    pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
    assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
    assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
    { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
    unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
    split; [| split; [| split; [| split; [| split]]]].
    - eapply rw_cells_transport; [exact S1| exact MU| exact WM| eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia]].
    - eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
      rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD.
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
    - eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1536 (map (Z_to_bv 8) (concat (SysState.s_tab z)))])) with 1536 by reflexivity.
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
    - eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 1048576 (map (Z_to_bv 8) (SysState.s_bytes z))])) with 1048576 by (vm_compute; reflexivity).
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
    - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 4096 junk])) with 4096 by reflexivity.
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
    - exact WF.
  Qed.

  Lemma sbufs_cellsSU_frame_note : forall m m' W lo hi,
    sbufs_cellsSU m -> munch W m m' -> wmono psegsUS m m' -> wnote W lo hi -> AddrUS.img_hi <= lo -> sbufs_cellsSU m'.
  Proof using.
    intros m m' W lo hi ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)) MU WM WB GT.
    unfold sbufs_cellsSU. unfold SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
    split; [| split; [| split]].
    - exists io. eapply rw_cells_transport; [exact B1| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity).
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
    - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity).
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
    - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity).
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
    - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity).
      eapply wnote_disjoint; [exact WB| cbn; lia| cbn; lia| cbn; lia].
  Qed.

  Lemma bytes_at_block_frame_note : forall st LB m m' W lo hi b A bs,
    bytes_at psegsUS m A bs -> RHEAP st LB m -> blk_addr b <= A -> In b LB -> A + zlength bs <= blk_addr b + blk_size b ->
    munch W m m' -> wnote W lo hi -> ATOP <= lo ->
    bytes_at psegsUS m' A bs.
  Proof using.
    intros st LB m m' W lo hi b A bs BA HP IB HIN END MU WB CE.
    pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP HIN) as (_ & _ & _ & R4 & R5). cbn in R4, R5.
    eapply bytes_at_transport; [exact BA| exact MU|].
    eapply wnote_disjoint; [exact WB| unfold zlength in END; lia| unfold zlength in END; cbn; lia| unfold zlength in END; cbn; lia].
  Qed.

  Lemma scratch_ok_frame_note : forall st LB m m' W lo hi (d d' : DS) LA,
    scratch_ok m d LA -> RHEAP st LB m -> (forall b, In b LA -> In b LB) ->
    munch W m m' -> wmono psegsUS m m' -> wnote W lo hi -> ATOP <= lo -> d_t d' = d_t d ->
    scratch_ok m' d' LA.
  Proof using.
    intros st LB m m' W lo hi d d' LA (O1 & O2 & O3 & O4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & PC & J1 & J2 & J3) HP SUB MU WM WN CE ET.
    pose proof ATOP_lo as AL.
    assert (R : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrUS.img_lo \/ AddrUS.img_hi <= A)).
    { intros p A sz Hin. pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ Hin)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia. }
    assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
    pose proof (R _ _ _ I1) as R1. pose proof (R _ _ _ I2) as R2. pose proof (R _ _ _ I3) as R3.
    unfold scratch_ok. rewrite ET. split; [exact O1|]. split; [exact O2|]. split; [exact O3|]. split; [exact O4|].
    exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
    unfold PDSL_STATICS in *.
    split; [eapply rw_cells_transport; [exact PC| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32; eapply wnote_disjoint; [exact WN| lia| cbn; lia| cbn; lia]]|].
    split; [eapply rw_cells_transport; [exact J1| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 8192; eapply wnote_disjoint; [exact WN| lia| cbn; lia| cbn; lia]]|].
    split; [eapply rw_cells_transport; [exact J2| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 16384; eapply wnote_disjoint; [exact WN| lia| cbn; lia| cbn; lia]]|].
    eapply rw_cells_transport; [exact J3| exact MU| exact WM| change (Z.of_nat (cells_size _)) with 32768; eapply wnote_disjoint; [exact WN| lia| cbn; lia| cbn; lia]].
  Qed.

   
  Lemma presSU_of_munch_note : forall F st LB m m' W,
    RHEAP st (ac_lb F ++ LB) m -> ATOP <= ac_lo F -> ac_lo F <= ac_sp F -> munch W m m' -> wmono psegsUS m m' ->
    wnote W (ac_lo F) (ac_sp F + SU_TR_FRAME) ->
    presSU F (winSpSU F) m m'.
  Proof using.
    intros F st LB m m' W HP CE LS MU WM WB a Ha HC. pose proof ATOP_lo as AL. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia.
    destruct HC as [[H1 H2]|[HC|[HC NU]]]; unfold winSpSU, winFSU, winTRSU, SU_TR_FRAME, SU_DS_FRAME, PRELRO_LO in *.
    - eapply wnote_outside; [exact WB| lia| cbn; lia| cbn; lia].
    - destruct HC as (b & Hb & Hr). pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
      cbn in R1, R4, R5. eapply wnote_outside; [exact WB| lia| cbn; lia| cbn; lia].
    - unfold GLOBALS_TOP in HC. eapply wnote_outside; [exact WB| lia| |]; intros X; apply NU; unfold plib_wSU;
        [right; right; left; exact X| right; right; right; exact X].
  Qed.

  Lemma minv_reframe_note : forall F (d d' : DS) st st' m m' W (c c' : vmc) LA LBL,
    VAT psegsUS m (ac_sp F + SU_V_OFF) c -> vm_rel hp (ac_pay F) (ac_cfg F) d c -> vm_wf d ->
    arena_chain psegsUS m (mv_arena c) (d_arena d) LA -> scratch_ok m d LA -> RHEAP st (ac_lb F ++ LA ++ LBL) m ->
    Malloc.c_brk (Malloc.s_ctx (ps_m st)) <> Malloc.BrkUntried -> librep m d (pws c) LA LBL ->
    aef_cells psegsUS PAEF_BLOCK PAEF_EXT m d ->
    bytes_at psegsUS m (ac_pay F) (to_bytes (d_prog d)) -> bytes_at psegsUS m (ac_cfg F) (to_bytes (d_cfg d)) ->
    blk_addr (ac_buf F) <= ac_cfg F -> ac_cfg F + zlength (d_cfg d) <= ac_pay F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    rw_cells psegsUS m RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d)))] -> stdout_ptr_cells m -> prelro_cells0 m ->
    TrampSysStmtSU.sys_cells m (DslZlibS.zt_sys (d_t d)) -> sbufs_cellsSU m ->
    rauxv_ok m (ac_ab F) ->
    ((forall i g, (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d) g) /\ astr_okSU m) ->    
    suactx_ok F -> ac_pay F + zlength (d_prog d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) ->
    ac_cfg F + zlength (d_cfg d) <= blk_addr (ac_buf F) + blk_size (ac_buf F) -> arena_blocks_of d LA ->
     
    munch (W ++ [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024)]) m m' -> wmono psegsUS m m' -> wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) -> stdout_file m' (ps_so st') -> ps_heap st' = ps_heap st ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = d_t d -> d_blocks d' = d_blocks d ->
    d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d -> d_steps d' = d_steps d ->    
    MINV F d' st' m'.
  Proof using LR_FRAME LR_VM.
    intros F d d' st st' m m' W c c' LA LBL V REL WF CH SC HP CB LR AEF PAY CFG IB1 IB2 IB3 ERR UP UR SYS SB AUX G23
           AOK PEND CEND ABO MU WM WB MI' ST' SO' HEQ V' REL' WF' EAR EHC EA EH ET EB EP EC ES EN EST.
    destruct G23 as [G23 ASTRm].    
    pose proof AOK as (A16 & CE & ALO & AAB & AB47 & INB & PKC). pose proof ATOP_lo as AL. unfold SU_TR_FRAME, ARM_STACK_SU, SU_V_OFF, SU_DS_FRAME in *.
    pose proof (wnote_of_wbelow_app _ _ _ WB) as WN.
    exists c', LA, LBL.
    split; [exact V'|]. split; [exact REL'|]. split; [exact WF'|].
    split. { rewrite EAR, EA. eapply (arena_chain_frame_note st (ac_lb F ++ LA ++ LBL)); [exact CH| exact HP| | exact MU| exact WM| exact WN| exact CE].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply (scratch_ok_frame_note st (ac_lb F ++ LA ++ LBL)); [exact SC| exact HP| | exact MU| exact WM| exact WN| exact CE| exact ET].
             intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    split. { eapply RMalloc_iface.RHEAP_ext with (s := st); [| unfold ps_heap in HEQ; congruence| unfold ps_heap in HEQ; congruence].
             eapply RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             apply Forall_app. split.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn in *. lia.
             - unfold rclient_write_ok, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP. constructor; [right; left; cbn; lia|]. constructor; [right; left; cbn; lia| constructor]. }
    split. { unfold ps_heap in HEQ. replace (ps_m st') with (ps_m st) by congruence. exact CB. }    
    split. { unfold pws. rewrite EHC. apply (LR_VM m' d d' (pws c) LA LBL); [| exact EH| exact ET| exact EB| exact EA].
             apply (LR_FRAME m m' d (pws c) LA LBL LR); [| exact ABO]. intros a Ha. apply MU.
             assert (R : (0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a)) \/ (PLIB_W_LO <= a < PLIB_W_HI)).
             { destruct Ha as [Ha|[Ha|Ha]]; [| | right; exact Ha]; left.
               - destruct Ha as (b & Hb & Hr).
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia.
               - destruct Ha as (b & Hb & Hr). apply in_lib_arena in Hb.
                 pose proof (RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). cbn in R1, R4, R5. lia. }
             unfold PLIB_W_LO, PLIB_W_HI in R. rewrite wa_unsigned by lia. eapply wnote_outside; [exact WN| lia| cbn; lia| cbn; lia]. }
    split. { rewrite <- EC in *. unfold aef_cells. rewrite EC, ES, EN. eapply aef_cells_frame_note; [exact AEF| exact MU| exact WM| exact WN| lia]. }
    split; [exact SO'|].
    split. { rewrite EP. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact PAY| exact HP| unfold zlength in *; lia| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    split. { rewrite EC. eapply (bytes_at_block_frame_note st (ac_lb F ++ LA ++ LBL) _ _ _ _ _ (ac_buf F)); [exact CFG| exact HP| exact IB1| apply in_or_app; left; exact INB| | exact MU| exact WN| exact CE].
             unfold zlength in *. rewrite to_bytes_length. lia. }
    rewrite EP, EC.
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { rewrite ET. unfold RERRNO, RATP in *. eapply rw_cells_transport; [exact ERR| exact MU| exact WM| eapply wnote_disjoint; [exact WN| cbn; lia| cbn; lia| cbn; lia]]. }
    split; [eapply stdout_ptr_cells_frame_note; [exact UP| exact MU| exact WM| exact WN| lia]|].
    split; [eapply prelro_cells0_frame_note; [exact UR| exact MU| exact WN| lia]|].
    split. { rewrite ET. eapply sys_cells_frame_note; [exact SYS| exact MU| exact WM| exact WN| lia]. }
    split; [eapply sbufs_cellsSU_frame_note; [exact SB| exact MU| exact WM| exact WN| lia]|].
    split; [exact MI'|]. split; [exact ST'|].
    split. { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
             apply Forall_app. split.
             - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn in *. unfold RAUXV_CELL. lia.
             - unfold RAUXV_CELL. constructor; [cbn; lia|]. constructor; [cbn; lia| constructor]. }
    rewrite EH, EST. split; [exact G23|].    
    destruct ASTRm as (saK & CK & AOKK). exists saK. split; [| exact AOKK].    
    eapply rw_cells_transport; [exact CK| exact MU| exact WM|].
    replace (Z.of_nat (cells_size [Cells.CB 40001 saK])) with 40001 by (vm_compute; reflexivity).
    eapply wnote_disjoint; [exact WN| unfold SU_SC_ASTR; cbn; lia| unfold SU_SC_ASTR; cbn; lia| unfold SU_SC_ASTR; cbn; lia].
  Qed.

   
  Variable L : dsl_limits.
  Hypothesis LLINE : DslState.DSL_LINE_MAX L = 240%N.
  Hypothesis LOUT : DslState.DSL_OUT_MAX L = 262144%N.

   
  Lemma implM_dsl_vnote_v : forall (fold : bool) (line : list Z) (d : DS) (st : PState) (em : bool)
      (Q : unit * DS -> PState -> machine_state -> Prop) (ms : machine_state),
    em = vnote_em d (zlength (firstn 239 line)) ->
    implM psegsUS (if em then stdout_fwritex ps_so set_so_ps (firstn 239 line) else mret tt) st
          (fun _ st' ms' => Q (tt, vnote_d fold (firstn 239 line) d) st' ms') ms ->
    implM psegsUS (DslPrimD.dsl_vnote_v ps_so set_so_ps L fold line d) st Q ms.
  Proof using LLINE LOUT.
    intros fold line d st em Q ms EM H.
    unfold DslPrimD.dsl_vnote_v, DslPrimD.note_clip. rewrite LLINE, LOUT.
    change (N.pred 240%N) with 239%N. rewrite KitFacts.ltakeN_firstn. change (N.to_nat 239%N) with 239%nat.
    change (Z.of_N 262144%N) with 262144.
    apply implM_getD. apply implMD_modify_bind.
    unfold vnote_d, vnote_em in *.
    destruct (d_terse d) eqn:TE.
    - cbn [negb andb] in EM. subst em. apply implMD_ret. exact H.
    - cbn [negb andb] in EM.
      destruct (Z.leb_spec (d_out_written d + zlength (firstn 239 line)) 262144) as [LE|GT].
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with false in * by (symmetry; apply Z.ltb_ge; lia).
        subst em. apply implMD_modify_bind. unfold DslPrimD.emitD. eapply implMD_liftP; [exact H|].
        intros [] s' ms' HQ. apply evt_done. dvcbn_in HQ. dvcbn. exact HQ.
      + replace (262144 <? d_out_written d + zlength (firstn 239 line)) with true in * by (symmetry; apply Z.ltb_lt; lia).
        subst em. apply implMD_ret. exact H.
  Qed.

End FrNote.
