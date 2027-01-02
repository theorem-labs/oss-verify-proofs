(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectUbsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS GzqS GzqLeaf SysState SysStateBody ZHooksS LibBlkMap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState KLink.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Malloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zc Require ZcLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import SUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require PA_fr_lib PA_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts VmRep DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require BudLift BlkLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require TrampSysStmtSU GzHandleSU GzqStmtSU GzRepsC LawTsysSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require HStoreKitSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.      
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RDriver_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require hget0_siteSU note_siteGSU towrite_proof_r2_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require Import SU_A53_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A53.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).

Lemma S53U_ENTRY_arm : SU_ARM_ENTRY 53 = S53U_ENTRY.
Proof. vm_compute. reflexivity. Qed.

 
Lemma sys_lseek_errnoU : forall s e1 e2 fd off wh,
  fst (fst (SysState.sys_lseek s e1 fd off wh)) = fst (fst (SysState.sys_lseek s e2 fd off wh))
  /\ snd (SysState.sys_lseek s e1 fd off wh) = snd (SysState.sys_lseek s e2 fd off wh)
  /\ ((snd (fst (SysState.sys_lseek s e1 fd off wh)) = e1 /\ snd (fst (SysState.sys_lseek s e2 fd off wh)) = e2)
      \/ snd (fst (SysState.sys_lseek s e1 fd off wh)) = snd (fst (SysState.sys_lseek s e2 fd off wh))).
Proof.
  intros. unfold SysState.sys_lseek. destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| cbn; auto].
  cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn; auto.
Qed.

 
Lemma sys_lseek_errno_rangeU : forall s e fd off wh, - 2 ^ 31 <= e < 2 ^ 31 ->
  - 2 ^ 31 <= snd (fst (SysState.sys_lseek s e fd off wh)) < 2 ^ 31.
Proof.
  intros s e fd off wh He. unfold SysState.sys_lseek. destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|];
    [| cbn; first [exact He | split; vm_compute; first [reflexivity | intro HH; discriminate HH] | lia]].
  cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b end; cbn;
    first [exact He | split; vm_compute; first [reflexivity | intro HH; discriminate HH] | lia].
Qed.

 
Lemma sys_lseek_rangeU : forall s e fd off wh, let r := fst (fst (SysState.sys_lseek s e fd off wh)) in r = -1 \/ 0 <= r < 2^63.
Proof.
  intros. unfold r, SysState.sys_lseek. destruct (SysState.tick s SysState.K_LSEEK) as [en s0].
  destruct (SysState.desc_of s0 fd) as [dd|]; [| cbn; auto].
  cbv zeta.
  repeat match goal with |- context [if ?b then _ else _] => destruct b eqn:? end.
  all: cbn [fst snd].
  all: first [ (left; reflexivity)
             | (right; match goal with H : (SysState.s64 ?x <? 0) = false |- _ =>
                  apply Z.ltb_ge in H; pose proof (SysStateBody.s64_range x); lia end) ].
Qed.

Lemma vm_rel_tsysU : forall hp PAY CFG (d : DS) c t, vm_rel hp PAY CFG d c -> vm_rel hp PAY CFG (sd_alloc_n (sd_t d t) (d_alloc_n d)) c.
Proof. intros hp PAY CFG d c t R. destruct d. exact R. Qed.
Lemma vm_wf_tsysU : forall (d : DS) t, vm_wf d -> vm_wf (sd_alloc_n (sd_t d t) (d_alloc_n d)).
Proof. intros d t W. destruct d. destruct W. constructor; cbn in *; assumption. Qed.
Lemma mf_tsysU : forall (d : DS) t, d_pc d <= d_fe d -> mf 0 d (sd_alloc_n (sd_t d t) (d_alloc_n d)).
Proof. intros d t P. destruct d. constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. Qed.
Lemma mf_sd_pcU : forall (d : DS) x, d_pc d <= x <= d_fe d -> mf 0 d (sd_pc d x).
Proof. intros d x R. destruct d; constructor; cbn in *; try reflexivity; try lia; try (exists []; reflexivity). Qed.

 
Lemma stk_store4U : forall (m m' : word -> option byte) lo hi q w, stk psegsUS m lo hi -> munch [(q, q + 4)] m m' ->
  wmono psegsUS m m' -> rw_cells psegsUS m' q [C4 w] -> 0 <= q -> stk psegsUS m' lo hi.
Proof.
  intros m m' lo hi q w (L0 & H0 & HS) MU WM [[_ HB] _] Q0. split; [exact L0|]. split; [exact H0|].
  intros a Ha. destruct (HS a Ha) as [W [b B]]. split; [apply WM; exact W|].
  destruct HB as (B0 & B1 & HB). cbn [cells_bytes cbytes app] in HB, B1.
  destruct (Z_lt_ge_dec a q) as [L|L]; [| destruct (Z_lt_ge_dec a (q + 4)) as [L2|L2]].
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
  - assert (I4 : (Z.to_nat (a - q) < length (le4 w ++ []))%nat) by (rewrite app_nil_r, length_le4; lia).
    pose proof (HB _ I4) as HBi.
    destruct (nth_error (le4 w ++ []) (Z.to_nat (a - q))) as [x|] eqn:NE; [| apply nth_error_None in NE; lia].
    exists x. replace (wa a) with (wa (q + Z.of_nat (Z.to_nat (a - q)))) by (f_equal; lia). exact HBi.
  - exists b. unfold mrd in *. rewrite MU; [exact B|]. rewrite wa_unsigned by lia. cbn [outside]. split; [lia| exact I].
Qed.



Lemma locals_C4_53 : forall segs (m : word -> option byte) A (bs : list byte), rw_cells segs m A [CB 248 bs] ->
  exists x y w, length x = 128%nat /\ length y = 116%nat /\ rw_cells segs m A [CB 128 x; C4 w; CB 116 y].
Proof.
  intros segs m A bs H.
  pose proof (proj1 (proj1 H)) as WF. cbn [cells_wf cell_wf] in WF. destruct WF as [LB _].
  pose proof (Step.rw_cells_cb_split segs m A [CB 248 bs] _ 128 4 H eq_refl eq_refl) as H2. cbn in H2.
  assert (L4 : length (firstn 4 (skipn 128 bs)) = 4%nat) by (rewrite length_firstn, length_skipn; lia).
  destruct (firstn 4 (skipn 128 bs)) as [|b0 [|b1 [|b2 [|b3 [|b4 r]]]]] eqn:EB; cbn in L4; try discriminate L4.
  destruct (RDriver_kit.le4_of_bytes b0 b1 b2 b3) as [w Hw4].
  exists (firstn 128 bs), (skipn 132 bs), w.
  split; [rewrite length_firstn; lia|]. split; [rewrite length_skipn; lia|].
  destruct H2 as [[Wf Hb] Hw]. split; [split|].
  - cbn in Wf |- *. tauto.
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite Hw4. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

Lemma locals_merge53 : forall segs (m : word -> option byte) A x y w, length x = 128%nat -> length y = 116%nat ->
  rw_cells segs m A [CB 128 x; C4 w; CB 116 y] -> rw_cells segs m A [CB 248 (x ++ le4 w ++ y)].
Proof.
  intros segs m A x y w Lx Ly [[Wf Hb] Hw]. split; [split|].
  - cbn [cells_wf cell_wf]. split; [rewrite !length_app, Mem.length_le4, Lx, Ly; reflexivity| exact I].
  - cbn [cells_bytes cbytes] in Hb |- *. rewrite !app_nil_r in *. exact Hb.
  - cbn [cells_size csize] in Hw |- *. exact Hw.
Qed.

 
Lemma gzrep_gzerror_cells53 : forall segs gz_defrep gz_infrep (m : word -> option byte) L p g,
  GzStateP.gzrep segs gz_defrep gz_infrep m L p g -> 0 < p ->
  exists msg, GzqLeaf.gzerror_cells segs m p (GzStateS.gz_mode g) (GzStateS.gz_err g) msg.
Proof.
  intros segs gz_defrep gz_infrep m L p g HR P0.
  pose proof (GzqRepCellsP.gzrep_bounds segs gz_defrep gz_infrep m L p g HR) as (B0 & B1 & Hr).
  destruct HR as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                  Hs & Hc & L1 & L2 & L3 & L4 & _).
  unfold GzStateS.gz_ranges in Hr. exists (bv_unsigned (Z_to_bv 64 ma)).
  unfold GzqLeaf.gzerror_cells.
  split; [exact P0|]. split; [exact B1|]. split; [tauto|]. split; [tauto|].
  split; [pose proof (bv_unsigned_in_range 64 (Z_to_bv 64 ma)) as R; unfold bv_modulus in R; exact R|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 4 1 Hc) as X; cbn in X; exact X|].
  split; [pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 23 1 Hc) as X; cbn in X; exact X|].
  pose proof (GzqRepCellsP.rw_cells_slice segs m p _ 25 1 Hc) as X; cbn in X. rewrite Z_to_bv_bv_unsigned. exact X.
Qed.

Lemma cells_size_map_C8_53 : forall (l : list word), Z.of_nat (cells_size (map C8 l)) = 8 * Z.of_nat (length l).
Proof.
  induction l as [|x l IH]; [reflexivity|]. cbn [map cells_size length]. rewrite Nat2Z.inj_add, IH. cbn [csize]. lia.
Qed.

 
 
 
Definition sys_winSU : list (Z * Z) :=
  [(TrampSysStmt.PLAN_TAB AddrUS.d_fabsent, TrampSysStmt.SYS_END AddrUS.d_fabsent); (RERRNO, RERRNO + 4)].

Lemma outside_app_sysU : forall (W1 W2 : list (Z * Z)) x, outside W1 x -> outside W2 x -> outside (W1 ++ W2) x.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 x O1 O2; cbn [app outside] in *; [exact O2|].
  destruct O1 as [O O1]. split; [exact O| exact (IH W2 x O1 O2)].
Qed.

Lemma disjoint_from_app_sysU : forall (W1 W2 : list (Z * Z)) A n, disjoint_from W1 A n -> disjoint_from W2 A n ->
  disjoint_from (W1 ++ W2) A n.
Proof.
  induction W1 as [|[l h] W1 IH]; intros W2 A n D1 D2; cbn [app disjoint_from] in *; [exact D2|].
  destruct D1 as [D D1]. split; [exact D| exact (IH W2 A n D1 D2)].
Qed.

Section MinvcSysU.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  Lemma arena_chain_sysU : forall st L m m' W' head ar LA,
    arena_chain psegsUS m head ar LA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st L m -> (forall b, In b LA -> In b L) ->
    munch W' m m' -> wmono psegsUS m m' ->
    (forall A n, A + n <= ATOP -> (A + n <= AddrUS.img_lo \/ AddrUS.img_hi <= A) -> disjoint_from W' A n) ->
    arena_chain psegsUS m' head ar LA.
  Proof using.
    intros st L m m' W' head ar LA CH HP SUB MU WM DJH. revert head LA CH SUB.
    induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH SUB; cbn in CH |- *; try exact CH.
    destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
    exists next. split.
    - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|].
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUB _ (or_introl eq_refl))) as (_ & _ & _ & R4 & R5).
      cbn in R4, R5. apply DJH; cbn [cells_size csize Nat.add]; lia.
    - apply IH; [exact CH'|]. intros b0 Hb0. apply SUB. right. exact Hb0.
  Qed.

  Lemma minvc_sysNLU : forall F (d d' : DS) st m m' W (c c' : vmc) (LA LBL : list block) (s' : SysState.sysS) (e' : Z),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d))) ->
    munch (W ++ sys_winSU) m m' -> wmono psegsUS m m' -> PA_fr_lib.wbelow W (ac_lo F) (ac_sp F + SU_V_OFF + 648) ->
    mem_inv psegsUS m' -> stk psegsUS m' (ac_lo F) (ac_sp F) ->
    TrampSysStmtSU.sys_cells m' s' -> rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 e')] ->
    VAT psegsUS m' (ac_sp F + SU_V_OFF) c' -> vm_rel hp (ac_pay F) (ac_cfg F) d' c' -> vm_wf d' -> mv_arena c' = mv_arena c -> mv_h c' = mv_h c ->
    d_arena d' = d_arena d -> d_h d' = d_h d -> d_t d' = DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d) s') e' ->
    d_blocks d' = d_blocks d -> d_prog d' = d_prog d -> d_cfg d' = d_cfg d -> d_sched32 d' = d_sched32 d -> d_alloc_n d' = d_alloc_n d ->
    d_steps d' = d_steps d ->
    MemInvSUcNL hp F d' st m' c' LA LBL (Z_to_bv 64 (DslZlibS.zt_errno (d_t d'))).
  Proof using.
    intros F d d' st m m' W c c' LA LBL s' e' AOK MI MU WM WB MI' ST' SYS' ERR' V' REL' WF' EAR EHV EA EH ET EB EP EC ES EN EST.
    destruct MI as (V & REL & WF & CH & SC & HP & BRK & AXC & SOF & PAY & CFG & B1 & B2 & B3 & ERR & SOP & PRE & SYSC & SB &
                    MEMI & ST & AUX & GZB).
    lazymatch type of GZB with _ /\ _ => destruct GZB as [GZB ASTRm] | _ => idtac end.
    pose proof AOK as (A16 & CE & AROOM & AAB & AB47 & INB & PKC).
    pose proof (@ATOP_lo rc) as AL.
    assert (DJ : forall A n, A + n <= ac_lo F ->
                 (A + n <= TrampSysStmt.PLAN_TAB AddrUS.d_fabsent \/ TrampSysStmt.SYS_END AddrUS.d_fabsent <= A) ->
                 (A + n <= RERRNO \/ RERRNO + 4 <= A) -> disjoint_from (W ++ sys_winSU) A n).
    { intros A n H1 H2 H3. apply disjoint_from_app_sysU.
      - eapply PA_fr_lib.wbelow_disjoint; [exact WB| left; exact H1].
      - unfold sys_winSU. cbn [disjoint_from]. split; [exact H2| split; [exact H3| exact I]]. }
    assert (DJH : forall A n, A + n <= ATOP -> (A + n <= AddrUS.img_lo \/ AddrUS.img_hi <= A) ->
                  disjoint_from (W ++ sys_winSU) A n).
    { intros A n H1 H2. apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO in *; lia. }
    assert (SUBA : forall b, In b LA -> In b (ac_lb F ++ LA ++ LBL)).
    { intros b Hb. apply in_or_app. right. apply in_or_app. left. exact Hb. }
    assert (LTB : forall l, Z.of_nat (length (to_bytes l)) = zlength l).
    { intros l. unfold to_bytes, zlength. rewrite length_map. reflexivity. }
    assert (ZP : 0 <= zlength (d_prog d)) by (unfold zlength; lia).
    assert (ZC : 0 <= zlength (d_cfg d)) by (unfold zlength; lia).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (in_or_app _ _ _ (or_introl INB))) as (Q1 & _ & Q3 & Q4 & Q5).
    assert (CH' : arena_chain psegsUS m' (mv_arena c') (d_arena d') LA).
    { rewrite EAR, EA. exact (arena_chain_sysU st _ m m' _ _ _ LA CH HP SUBA MU WM DJH). }
    assert (SC' : scratch_ok m' d' LA).
    { destruct SC as (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SCS & J1 & J2 & J3).
      unfold scratch_ok. rewrite ET.
      split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
      exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
      assert (BRA : forall p A sz, In (p, A, sz) LA -> 0 < A /\ A + sz <= ATOP /\ (A + sz <= AddrUS.img_lo \/ AddrUS.img_hi <= A)).
      { intros p A sz HIN. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP (SUBA _ HIN)) as (R1 & _ & _ & R4 & R5).
        cbn in R1, R4, R5. lia. }
      assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
      assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
      pose proof (BRA _ _ _ I1) as K1. pose proof (BRA _ _ _ I2) as K2. pose proof (BRA _ _ _ I3) as K3. clear BRA.
      split. { eapply rw_cells_transport; [exact SCS| exact MU| exact WM|]. unfold PDSL_STATICS.
               apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO;
                 cbn [cells_size csize Nat.add Z.of_nat Pos.of_succ_nat Pos.succ]; lia. }
      split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 8192 j1])) with 8192 by reflexivity. apply DJH; lia. }
      split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|].
               replace (Z.of_nat (cells_size [CB 16384 j2])) with 16384 by reflexivity. apply DJH; lia. }
      eapply rw_cells_transport; [exact J3| exact MU| exact WM|].
      replace (Z.of_nat (cells_size [CB 32768 j3])) with 32768 by reflexivity. apply DJH; lia. }
    assert (HP' : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.RHEAP st (ac_lb F ++ LA ++ LBL) m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|]. apply Forall_app. split.
      - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. left. cbn [fst snd] in F1 |- *. lia.
      - unfold sys_winSU. constructor; [| constructor; [| constructor]]; right; left; cbn [fst snd];
          unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP; lia. }
    assert (AXC' : aef_cells psegsUS PAEF_BLOCK PAEF_EXT m' d').
    { unfold aef_cells. rewrite EC, ES, EN.
      destruct AXC as (G1 & G2 & G3 & rest & LR & G4). unfold PAEF_BLOCK, PAEF_EXT in *.
      split; [| split; [| split]].
      - eapply rw_cells_transport; [exact G1| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact G2| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact G3| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact G4| exact MU| exact WM|].
        change (Z.of_nat (cells_size [CB 4096 (map (Z_to_bv 8) (sched_ext (d_cfg d)) ++ rest)])) with 4096.
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia. }
    assert (SOF' : stdout_file m' (ps_so st)).
    { destruct SOF as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
      exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| auto]]].
      - eapply rw_cells_transport; [exact F1| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact F3| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia. }
    assert (SOP' : stdout_ptr_cells m').
    { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct SOP as [U1 U2]. split.
      - eapply rw_cells_transport; [exact U1| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia.
      - eapply rw_cells_transport; [exact U2| exact MU| exact WM|].
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; cbn; lia. }
    assert (PRE' : prelro_cells0 m').
    { intros a Ha. unfold PRELRO_LO, PRELRO_HI in *. rewrite <- (PRE a Ha). apply MU. unfold wz.
      rewrite unsigned_lit by lia. apply outside_app_sysU.
      - eapply PA_fr_lib.wbelow_outside; [exact WB| left; lia].
      - unfold sys_winSU, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. cbn [outside]. repeat split; lia. }
    assert (SB' : sbufs_cellsSU m').
    { destruct SB as ((io & S1) & (fb & S2) & (sa & S3) & (sw & S4)).
      unfold sbufs_cellsSU, SU_SC_IO, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
      split; [| split; [| split]].
      - exists io. eapply rw_cells_transport; [exact S1| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 32769 io])) with 32769 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia.
      - exists fb. eapply rw_cells_transport; [exact S2| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 65536 fb])) with 65536 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia.
      - exists sa. eapply rw_cells_transport; [exact S3| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 40001 sa])) with 40001 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia.
      - exists sw. eapply rw_cells_transport; [exact S4| exact MU| exact WM|].
        replace (Z.of_nat (cells_size [CB 32768 sw])) with 32768 by (vm_compute; reflexivity).
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia. }
    assert (PAY' : bytes_at psegsUS m' (ac_pay F) (to_bytes (d_prog d'))).
    { rewrite EP. eapply bytes_at_transport; [exact PAY| exact MU|]. rewrite LTB. apply DJH; unfold zlength in *; lia. }
    assert (CFG' : bytes_at psegsUS m' (ac_cfg F) (to_bytes (d_cfg d'))).
    { rewrite EC. eapply bytes_at_transport; [exact CFG| exact MU|]. rewrite LTB. apply DJH; unfold zlength in *; lia. }
    assert (AUX' : rauxv_ok m' (ac_ab F)).
    { eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|]. apply Forall_app. split.
      - eapply Forall_impl; [| exact WB]. intros [l h] [F1 F2]. cbn [fst snd] in F1, F2 |- *.
        unfold RAUXV_CELL, SU_TR_FRAME, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *. lia.
      - unfold sys_winSU. apply Forall_cons; [| apply Forall_cons; [| apply Forall_nil]]; cbn [fst snd];
          unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, RAUXV_CELL in *.
        + unfold SU_TR_FRAME, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in AAB, AROOM. split; [lia| left; lia].
        + unfold SU_TR_FRAME, SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in AAB, AROOM. split; [lia| left; lia]. }
    assert (B2' : ac_cfg F + zlength (d_cfg d') <= ac_pay F) by (rewrite EC; exact B2).
    assert (B3' : ac_pay F + zlength (d_prog d') <= blk_addr (ac_buf F) + blk_size (ac_buf F)) by (rewrite EP; exact B3).
    assert (ERR2 : rw_cells psegsUS m' RERRNO [C4 (Z_to_bv 64 (DslZlibS.zt_errno (d_t d')))]) by (rewrite ET; exact ERR').
    assert (SYS2 : TrampSysStmtSU.sys_cells m' (DslZlibS.zt_sys (d_t d'))) by (rewrite ET; exact SYS').
    assert (GZB' : forall i g, (i < 16)%N -> h_p (nthN i (d_h d') h_empty) = Some (ZO_gz g) -> GzBoundS.gz_runU (d_steps d') g).
    { intros i g Hi Hg. rewrite EST. rewrite EH in Hg. exact (GZB i g Hi Hg). }
    first
      [ exact (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj BRK (conj AXC' (conj SOF' (conj PAY'
             (conj CFG' (conj B1 (conj B2' (conj B3' (conj ERR2 (conj SOP' (conj PRE' (conj SYS2 (conj SB' (conj MI'
             (conj ST' (conj AUX' GZB'))))))))))))))))))))))
      | refine (conj V' (conj REL' (conj WF' (conj CH' (conj SC' (conj HP' (conj BRK (conj AXC' (conj SOF' (conj PAY'
             (conj CFG' (conj B1 (conj B2' (conj B3' (conj ERR2 (conj SOP' (conj PRE' (conj SYS2 (conj SB' (conj MI'
             (conj ST' (conj AUX' (conj GZB' _)))))))))))))))))))))));
        destruct ASTRm as (saK & CK & AOKK); exists saK; split; [| exact AOKK];
        unfold SU_SC_ASTR in CK |- *; eapply rw_cells_transport; [exact CK| exact MU| exact WM|];
        replace (Z.of_nat (cells_size [CB 40001 saK])) with 40001 by (vm_compute; reflexivity);
        apply DJ; unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO; lia ].
  Qed.
End MinvcSysU.

Section Arm53SU.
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
  Variable librep    : mem -> DS -> list Z -> list block -> list block -> Prop.
  Variable hp        : option DslZlibS.zobj -> Z -> Prop.

   
  Hypothesis LR_FRAME : LR_FRAME_lawSU librep.
  Hypothesis LR_VM : LR_VM_lawSU librep.
  Hypothesis LR_KINDS : LR_KINDS_lawSU GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp.
  Hypothesis LR_HP_NZ : LR_HP_NZ_lawSU hp.
  Hypothesis LR_TSYS : LawTsysSU.LR_TSYS_lawSU librep.
  Hypothesis LR_ZTINV : LR_ZTINV_lawSU librep.    
  Hypothesis HGET0 : hget0_siteSU.hget0_siteSU_stmt.
  Hypothesis NOTE : note_siteGSU.note_siteGSU_stmt.
  Hypothesis Z53S : zstepS 53%N = ArmsGzqS.op_gz_offset raw_malloc raw_free ps_so set_so_ps.
  Hypothesis BK53S : BudLift.bud_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 53%N.
  Hypothesis BKK53S : BlkLift.blk_keep zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd (fun _ => True) 53%N.

  Lemma presSU_monoG53 : forall F (W W' : Z -> Prop) (m m' : mem), presSU F W m m' -> (forall a, W a -> W' a) -> presSU F W' m m'.
  Proof using.
    intros F W W' m m' P H a Ha HC. apply P; [exact Ha|].
    unfold pclientSU in *. destruct HC as [[H1 H2]|HC]; [left; split; [exact H1| intros X; apply H2, H, X]| right; exact HC].
  Qed.

   
  Lemma presSU_of_munch_out53 : forall F (Wn : Z -> Prop) W (m m' : mem), munch W m m' -> wmono psegsUS m m' ->
    (forall a, 0 <= a < 2^64 -> pclientSU F Wn a -> outside W a) -> presSU F Wn m m'.
  Proof using.
    intros F Wn W m m' MU WM H a Ha HC. split; [| intros X; apply WM; exact X].
    apply MU. rewrite wa_unsigned by lia. exact (H a Ha HC).
  Qed.

  Theorem offset_SU_core : arm_stmtSUx zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp 53%N.
  Proof using HGET0 LR_FRAME LR_HP_NZ LR_KINDS LR_TSYS LR_VM LR_ZTINV NOTE Z53S.
    unfold arm_stmtSUx.
    intros F d st ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 sv loc FR fc m
           AOK [c MC] DI ROOM NB0 LSV SV LOC -> -> FRM FSZ GR XK.
    pose proof AOK as (A16 & ALO & ARS & ATR & AB47 & INB & PKC). pose proof (@ATOP_lo rc) as AL.
    pose proof (@ATOP_hi rc) as AH. unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in ARS, ATR.
    pose proof ROOM as (RM1 & RM2 & RM3). unfold ARM_OUT_MAX, ARM_NOTES_MAX, ARM_TICKS_MAX in RM2, RM3.
    cbn [dtD_step zlib_targetSP zlib_targetS zlib_targetS_e]. unfold z_stepS.
    change ((53 =? 27)%N) with false. change ((28 <=? 53)%N) with true. cbv iota.
    apply PA_fr_lib.implMD_pure_bind. cbn [fst snd].
    rewrite (proj2 (Z.ltb_ge _ _) (proj1 (FSZ ltac:(lia)))).
    rewrite Z53S. unfold ArmsGzqS.op_gz_offset, ArmsGzqS.gzq_handle.
    rewrite S53U_ENTRY_arm.
    assert (SPD16 : (ac_sp F - SU_DS_FRAME) mod 16 = 0) by (unfold SU_DS_FRAME; rewrite Zminus_mod, A16; reflexivity).
    assert (SPA : ATOP <= ac_sp F - SU_DS_FRAME) by (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia).
     
    apply PA_fr_lib.implM_prefix'. apply su53_s0. apply evt_done.
    apply ZcLift.implMD_assoc_l.
    eapply implMD_bind.
    { unfold wz.
      eapply (HGET0 GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC librep hp LR_FRAME LR_VM
                LR_KINDS LR_HP_NZ F d st m c K_GZ (ac_sp F - SU_DS_FRAME));
        first [ exact AOK | exact MC | (cbn; tauto) | (unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)
              | (match goal with |- ?G => idtac "SU53_HG_LEFT" G end; fail 1) ]. }
    cbv beta. intros w d2 st2 ms2 PO2.
    destruct PO2 as (y1 & y11 & y12 & y13 & y14 & y15 & m2 & -> & -> & ED & MC2 & A0R & FOUND & MU2 & WM2 & PR2).
    cbn [snd] in ED, MC2. cbn [fst] in A0R, FOUND. subst d2.
    rewrite (ret_pc_even S53U_RET_HGET) by (unfold S53U_RET_HGET; cbn; lia).
    unfold wz in *.
    set (d2 := sd_pc d (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    set (c2 := set_pc c (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d)) in *.
    assert (DH2 : d_h d2 = d_h d) by (unfold d2; destruct d; reflexivity).
    assert (OB2 : d_out_bytes d2 = d_out_bytes d) by (unfold d2; destruct d; reflexivity).
    assert (MF2 : mf 0 d d2).
    { apply mf_sd_pcU. pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _). pose proof (vw_cur _ WF0).
      destruct (Z.ltb_spec (d_pc d) (d_fe d)); lia. }
    assert (PC2 : d_pc d2 <= d_fe d2).
    { pose proof MC as (LA0 & LBL0 & _ & _ & WF0 & _). pose proof (vw_cur _ WF0).
      unfold d2. destruct d; cbn in *. destruct (Z.ltb_spec d_pc d_fe); lia. }
    assert (SV2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
    { pose proof (cells_size_map_C8_53 sv) as CS. rewrite LSV in CS.
      eapply (rw_cells_transport psegsUS); [exact SV| exact MU2| exact WM2|].
      rewrite CS; cbn [disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME, SU_DS_SAVES_OFF; lia. }
    assert (LOC2 : rw_cells psegsUS m2 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
    { eapply (rw_cells_transport psegsUS); [exact LOC| exact MU2| exact WM2|].
      cbn [cells_size csize disjoint_from]; unfold SU_V_OFF, SU_DS_FRAME; lia. }
    assert (PRA2 : presSU F (winArmSU F) m m2) by (eapply presSU_monoG53; [exact PR2| intros q X; left; exact X]).
    destruct w as [[slot e]|].
    -  
      cbn in A0R, FOUND |- *.
      destruct FOUND as (SL & EE & HK & HPN & HPA & P0).
      set (pv := nthN slot (pws c) 0) in *.
      destruct (proj1 (MemInvSUc_NL librep hp F d2 st m2 c2) MC2) as (LA2 & LBL2 & NL2 & LR2).
      pose proof NL2 as (V2 & REL2 & WF2 & CH2 & SCR2 & HP2 & CB2 & AEF2 & SO2 & PAY2 & CFG2 & IB12 & IB22 & IB32
                         & ERR2 & UP2 & UR2 & SYS2 & SB2 & MEMI2 & ST2 & AUX2 & GZB2).
      destruct (LR_KINDS m2 d2 (pws c2) LA2 LBL2 LR2) as (KE & KG & _).
      assert (EIN : In e (d_h d2)).
      { rewrite DH2, EE. rewrite nthN_nth. apply nth_In. pose proof (vw_h_len _ WF2) as HL. rewrite DH2 in HL. lia. }
      pose proof (KE e EIN) as (_ & _ & _ & _ & _ & _ & KGZ & _).
      destruct (proj1 KGZ HK) as (g & HPG).
      assert (HPG2 : h_p (nthN slot (d_h d2) h_empty) = Some (ZO_gz g)) by (rewrite DH2, <- EE; exact HPG).
      pose proof (KG slot g SL HPG2) as HINV.
      change (pws c2) with (pws c) in HINV. fold pv in HINV.
      destruct HINV as (GRP & GRD & GWR).
      pose proof (HStoreKitSU.gzrep_cells37U GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 _ pv g GRP)
        as (CM & CS & CW & CE & (ma0 & CMSG) & BIS & PP0 & P248 & GRG & GMODE).
      destruct BIS as (k0 & Hk0 & HA0 & Hn0).
      assert (K0L : In k0 LBL2) by exact (LibBlkMap.bmap_In _ _ _ _ Hk0).
      assert (K0F : In k0 (ac_lb F ++ LA2 ++ LBL2)) by (apply in_or_app; right; apply in_or_app; right; exact K0L).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 K0F) as (KR1 & KR2 & KR3 & KR4 & KR5).
      assert (PTR : 0 < pv /\ pv mod 8 = 0).
      { split; [lia|]. rewrite <- HA0. Z.div_mod_to_equations. lia. }
      assert (PVR : pv + 248 <= ATOP /\ (pv + 248 <= AddrUS.img_lo \/ AddrUS.img_hi <= pv)) by lia.
      pose proof (GzqRepCellsP.gzrep_gzoffset_cells psegsUS GzRepsC.gz_defrepC GzRepsC.gz_infrepC m2 _ pv g GRP P0) as GO.
      destruct (gzrep_gzerror_cells53 psegsUS _ _ m2 _ pv g GRP P0) as (ma & GE).
       
      cbv iota. rewrite HPG. rewrite bindD_retD. cbv iota zeta.
      assert (EA : errno_addr (Z_to_bv 64 RATP) = RERRNO).
      { first [unfold errno_addr| idtac]. rewrite (unsigned_lit RATP) by (unfold RATP; lia). unfold RATP, RERRNO.
        reflexivity. }
      assert (SPDR : bv_unsigned (Z_to_bv 64 (ac_sp F - SU_DS_FRAME)) = ac_sp F - SU_DS_FRAME) by (apply unsigned_lit; clear - SPA AL ATR AB47; unfold SU_DS_FRAME, SU_TR_FRAME in *; lia).
      assert (TPR : bv_unsigned (Z_to_bv 64 RATP) = RATP) by (apply unsigned_lit; unfold RATP; lia).
      destruct (stk_split psegsUS m2 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) ST2 ltac:(clear - ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)) as [STL2 STH2].
      destruct (GzqS.gz_valid g) eqn:GV.
      +  
        unfold ZHooksS.zliftS.
        apply ZcLift.implMD_assoc_l.
        apply PA_fr_lib.implMD_getD.
        cbn [ZHooksS.gh_lseek ZHooksS.hooksS].
        unfold ZIface.sbind, ZHooksS.sys_step, ZIface.sret.
        cbn [ZHooksS.gs0 ZHooksS.gs_sys ZHooksS.gs_errno].
        destruct (SysState.sys_lseek (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) (GzStateS.gz_fd g) 0 1)
          as [[o x1'] s1'] eqn:LS.
        cbn [Prog.mbind fst snd ZHooksS.gs_with ZHooksS.gs_log ZHooksS.gs_sys ZHooksS.gs_errno ZHooksS.gs_tick ZHooksS.gs0
             rev ZHooksD.replayD].
        apply ZcLift.implMD_assoc_l. rewrite bindD_retD.
        apply ZcLift.implMD_assoc_l. apply PA_fr_lib.implMD_modify_bind.
        rewrite bindD_retD. cbv beta.
        set (d3 := sd_alloc_n (sd_t d2 (DslZlibS.zt_set_errno (DslZlibS.zt_set_sys (d_t d2) s1') x1')) (d_alloc_n d2)).
        set (v := GzqS.gzoffset_m g o).
        set (ERRM := bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2)))).
        destruct (SysState.sys_lseek (DslZlibS.zt_sys (d_t d2)) ERRM (GzStateS.gz_fd g) 0 1) as [[om xm] sm] eqn:LSM.
        pose proof (sys_lseek_errnoU (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) ERRM (GzStateS.gz_fd g) 0 1)
          as (EO & ES & EX).
        rewrite LS, LSM in EO, ES, EX. cbn [fst snd] in EO, ES, EX. subst om sm.
        assert (EXW : Z_to_bv 64 xm = Z_to_bv 64 x1').
        { destruct EX as [[X1 X2]|X]; [| rewrite X; reflexivity].
          rewrite X1, X2. unfold ERRM. rewrite Z_to_bv_bv_unsigned. reflexivity. }
        assert (VALID : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true) by exact GV.
         
        apply PA_fr_lib.implM_prefix'.
        eapply (su53_s1 _ (ac_sp F - SU_DS_FRAME) pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros _.
        eapply (InspectUbsan.offset _ pv (GzStateS.gz_mode g) (GzStateS.gz_fd g) (GzStateS.gz_avail_in g) m2 FR fc
                  (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) (ac_lo F)).
        { exact MEMI2. }
        { right. split; [exact GO| unfold GzHandleSU.gz_ptrU; exact PTR]. }
        { exact SYS2. }
        { rewrite EA. exact ERR2. }
        { rewrite SPDR. exact STL2. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
        { rewrite TPR. unfold RATP. lia. }
        { rewrite EA, SPDR. unfold GzqLeaf.GZOFF_DEPTH, RERRNO, SU_DS_FRAME in *. lia. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_DS_FRAME in *. lia. }
        { rewrite EA. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
        { right. rewrite EA, SPDR. pose proof (@ATOP_hi rc) as AHx. clear - PVR ALO ARS AHx AL. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, RATP, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
        { intros m' y11' y12' NC. exfalso. unfold GzqLeaf.gzoffset_calls in NC.
          rewrite VALID, (proj2 (Z.eqb_neq pv 0)) in NC by lia. discriminate. }
        intros m3 y5 y6 y7 y11' y12' y13' y14' y15' y16' y17 y28 y29 y30 y31 CALLS.
        change (bv_unsigned (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2)))) with ERRM.
        rewrite LSM. cbv beta iota.
        intros MU3 WM3 MI3 STK3 SYS3 ERR3.
        rewrite EA, SPDR in *.
        assert (EV : GzqLeaf.gzoffset_val pv (GzStateS.gz_mode g) (GzStateS.gz_avail_in g) o = v).
        { unfold GzqLeaf.gzoffset_val, v, GzqS.gzoffset_m. rewrite (proj2 (Z.eqb_neq pv 0)) by lia.
          change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g)) with (GzqS.gz_valid g). rewrite GV. reflexivity. }
        rewrite EV.
        assert (VR : -2^63 <= v < 2^63).
        { pose proof (sys_lseek_rangeU (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) (GzStateS.gz_fd g) 0 1) as OR.
          rewrite LS in OR. cbn [fst snd] in OR.
          destruct GO as (GO1 & GO2 & GO3 & GO4 & GO5 & GO6 & GO7).
          unfold v, GzqS.gzoffset_m. rewrite GV. cbn [negb].
          destruct (Z.eqb_spec o (-1)); [lia|]. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); clear - OR n GO5; lia. }
        rewrite (ret_pc_even S53U_RET_OFF) by (unfold S53U_RET_OFF; cbn; lia).
        unfold GzqLeaf.GZOFF_DEPTH in MU3.
        assert (STH3 : stk psegsUS m3 (ac_sp F - SU_DS_FRAME) (ac_sp F)).
        { eapply (stk_transport_disjoint psegsUS); [exact STH2| exact MU3| exact WM3|].
          cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_FRAME in *.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
          by exact (stk_merge psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) STK3 STH3 ltac:(clear - ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)).
        assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V2| exact MU3| exact WM3|].
          rewrite vcells_size. cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_V_OFF, SU_DS_FRAME in *.
          first [solve [clear - SPA AL AH ALO ARS; split; [lia| split; [lia| split; [lia| exact I]]]] | (split; [lia| split; [lia| split; [lia| exact I]]])]. }
        assert (LR3 : librep m3 d3 (pws c2) LA2 LBL2).
        { apply (LR_TSYS m2 m3 d2 d3 (pws c2) LA2 LBL2 s1' x1' LR2); try reflexivity.
          intros a Ha. apply MU3.
          assert (AR : 0 <= a < ATOP /\ (a < AddrUS.img_lo \/ AddrUS.img_hi <= a) \/ (PDSL_STATICS <= a < PDSL_STATICS + 88)).
          { destruct Ha as [(b & Hb & Hr)|[(b & Hb & Hr)|Hs]]; [left| left| right; exact Hs].
            - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                            ltac:(apply in_or_app; right; apply in_or_app; right; exact Hb)) as (R1 & _ & _ & R4 & R5). clear - R1 R4 R5 Hr AL AH; lia.
            - apply PA_fr_lib.In_lib_arena in Hb.
              pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2
                            ltac:(apply in_or_app; right; apply in_or_app; left; exact Hb)) as (R1 & _ & _ & R4 & R5). clear - R1 R4 R5 Hr AL AH; lia. }
          rewrite wa_unsigned by (unfold PDSL_STATICS in AR; clear - AR AH AL; lia).
          cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, PDSL_STATICS, SU_DS_FRAME in *.
          destruct AR as [[A1 A2]|A3].
          + first [solve [clear - A1 A2 SPA AL AH ALO ARS; split; [lia| split; [lia| split; [lia| exact I]]]] | (split; [lia| split; [lia| split; [lia| exact I]]])].
          + first [solve [clear - A3 SPA AL; split; [lia| split; [lia| split; [lia| exact I]]]] | split; [lia| split; [lia| split; [lia| exact I]]]].
          + destruct (LR_ZTINV _ _ _ _ _ LR2) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ZER).
            pose proof (sys_lseek_errno_rangeU (DslZlibS.zt_sys (d_t d2)) (DslZlibS.zt_errno (d_t d2)) (GzStateS.gz_fd g) 0 1 ZER)
              as XR.
            rewrite LS in XR. cbn [fst snd] in XR. exact XR. }
        assert (MC3 : MemInvSUc librep hp F d3 st m3 c2).
        { apply (proj2 (MemInvSUc_NL librep hp F d3 st m3 c2)). exists LA2, LBL2. split; [| exact LR3].
          apply (minvc_sysNLU hp F d2 d3 st m2 m3 [(ac_sp F - SU_DS_FRAME - 32, ac_sp F - SU_DS_FRAME)] c2 c2 LA2 LBL2 s1' x1');
            try reflexivity.
          - exact AOK.
          - exact NL2.
          - unfold sys_winSU. exact MU3.
          - exact WM3.
          - unfold PA_fr_lib.wbelow. repeat constructor; cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia.
          - exact MI3.
          - exact ST3.
          - exact SYS3.
          - rewrite <- EXW. exact ERR3.
          - exact V3.
          - exact (vm_rel_tsysU hp _ _ d2 c2 _ REL2).
          - exact (vm_wf_tsysU d2 _ WF2). }
         
        assert (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
        { eapply (rw_cells_transport psegsUS); [exact LOC2| exact MU3| exact WM3|].
          cbn [cells_size csize disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_FRAME in *.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        destruct (locals_C4_53 psegsUS m3 _ loc LOC3) as (lx & ly & lw & Llx & Lly & SPL3).
        assert (CW3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 1 1 SPL3) as X. cbn in X. exact X. }
        eapply (su53_s2 _ (Z_to_bv 64 v) (ac_sp F - SU_DS_FRAME) lw m3 FR fc); [exact CW3| exact MI3|].
        intros m4 CQ4 MU4 WM4 MI4.
        assert (TRH : forall A cs, rw_cells psegsUS m2 A cs -> A + Z.of_nat (cells_size cs) <= ATOP ->
                        (A + Z.of_nat (cells_size cs) <= AddrUS.img_lo \/ AddrUS.img_hi <= A) -> rw_cells psegsUS m4 A cs).
        { intros A cs RC HA1 HA2.
          eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4|].
          - eapply (rw_cells_transport psegsUS); [exact RC| exact MU3| exact WM3|].
            cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_FRAME in *.
            first [solve [clear - HA1 HA2 SPA AL AH ALO ARS; split; [lia| split; [lia| split; [lia| exact I]]]] | (split; [lia| split; [lia| split; [lia| exact I]]])].
          - cbn [disjoint_from]. first [solve [clear - HA1 HA2 SPA AL AH ALO ARS; split; [lia| exact I]] | (split; [lia| exact I])]. }
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        eapply (InspectUbsan.error _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g) (GzStateS.gz_err g) ma m4 FR fc).
        { exact MI4. }
        { right. split; [| unfold GzHandleSU.gz_ptrU; exact PTR].
          split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH; [exact GE6| cbn; lia| cbn; lia]|].
          split; [apply TRH; [exact GE7| cbn; lia| cbn; lia]|].
          apply TRH; [exact GE8| cbn; lia| cbn; lia]. }
        { right. split; [unfold SU_DS_FRAME in *; lia|]. split; [unfold SU_DS_FRAME in *; lia|].
          split; [unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ4|]. right. lia. }
        { intros y11'' y12'' y13'' NS. exfalso. unfold GzqLeaf.gzerror_stores in NS.
          rewrite VALID, (proj2 (Z.eqb_neq pv 0)), (proj2 (Z.eqb_neq (ac_sp F - SU_DS_FRAME + 128) 0)) in NS by lia. discriminate. }
        intros m5 y11'' y12'' y13'' STO CQ5 MU5 WM5 MI5.
        rewrite (ret_pc_even S53U_RET_ERR) by (unfold S53U_RET_ERR; cbn; lia).
         
        assert (ER : - 2 ^ 31 <= GzStateS.gz_err g < 2 ^ 31) by (unfold GzStateS.gz_s32 in GE4; lia).
        eapply (su53_s3 _ (Z_to_bv 64 v) _ (ac_sp F - SU_DS_FRAME) (GzStateS.gz_err g) m5 FR fc); [exact ER| exact CQ5|].
        apply evt_done.
        assert (MU45 : munch [(ac_sp F - SU_DS_FRAME + 128, ac_sp F - SU_DS_FRAME + 132)] m3 m5).
        { intros x Hx. rewrite (MU5 x).
          - apply MU4. exact Hx.
          - cbn [outside] in *. replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) by lia. exact Hx. }
        assert (WM45 : wmono psegsUS m3 m5) by exact (wmono_trans psegsUS m3 m4 m5 WM4 WM5).
        assert (ST5 : stk psegsUS m5 (ac_lo F) (ac_sp F)).
        { apply (stk_store4U m3 m5 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME + 128) (Z_to_bv 64 (GzStateS.gz_err g)) ST3);
            [| exact WM45| exact CQ5| unfold SU_DS_FRAME in *; lia].
          replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) by lia. exact MU45. }
        assert (V5 : VAT psegsUS m5 (ac_sp F + SU_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V3| exact MU45| exact WM45|].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME. split; [lia| exact I]. }
        assert (PC3 : d_pc d3 <= d_fe d3) by (unfold d3; destruct d2; cbn in *; lia).
        assert (MC5 : MemInvSUc librep hp F d3 st m5 c2).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d3 d3 st m3 m5 _ c2 c2);
            first [ exact AOK| exact MC3| exact MU45| exact WM45| exact MI5| exact ST5| exact V5
                  | exact (vm_rel_tsysU hp _ _ d2 c2 _ REL2) | exact (vm_wf_tsysU d2 _ WF2)
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia)
                  | reflexivity | apply Z.le_refl | apply Nat.le_refl ]. }
         
        assert (LX5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 0 1 SPL3) as X. cbn in X. rewrite ?Z.add_0_r in X.
          eapply (rw_cells_transport psegsUS); [exact X| exact MU45| exact WM45| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LY5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 2 1 SPL3) as X. cbn in X.
          eapply (rw_cells_transport psegsUS); [exact X| exact MU45| exact WM45| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LOC5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g)) ++ ly)]).
        { apply locals_merge53; [exact Llx| exact Lly|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ [CB 128 lx] [C4 (Z_to_bv 64 (GzStateS.gz_err g)); CB 116 ly])).
          split; [exact LX5|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ [C4 (Z_to_bv 64 (GzStateS.gz_err g))] [CB 116 ly])).
          split.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CQ5.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY5. }
        assert (SV5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { pose proof (cells_size_map_C8_53 sv) as CSV. rewrite LSV in CSV.
          eapply (rw_cells_transport psegsUS); [| exact MU45| exact WM45| rewrite CSV; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
          eapply (rw_cells_transport psegsUS); [exact SV2| exact MU3| exact WM3|].
          rewrite CSV. cbn [disjoint_from]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_SAVES_OFF, SU_DS_FRAME in *.
          split; [lia| split; [lia| split; [lia| exact I]]]. }
        assert (FR5 : rw_cells psegsUS m5 (ac_sp F - SU_DS_FRAME)
                        ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g)) ++ ly)] ++ map C8 sv)).
        { apply (proj2 (Startup_kit.rw_cells_app psegsUS m5 _ _ _)). split; [exact LOC5|].
          match goal with |- rw_cells _ _ ?A _ =>
            replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
          exact SV5. }
        assert (ERRN : GzqS.gz_errnum g = GzStateS.gz_err g) by (unfold GzqS.gz_errnum; rewrite GV; reflexivity).
        rewrite ERRN.
        assert (OB3 : d_out_bytes d3 + 239 < 2^63).
        { change (d_out_bytes d3) with (d_out_bytes d2). rewrite OB2. lia. }
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d3 st m5 c2
                    SU_A53_H.ZF_gz_offset53 (SU_A53_H.off53_line v (GzStateS.gz_err g))
                    (SU_A53_H.off53_args v (GzStateS.gz_err g)) S53U_FMT []
                    ([CB 248 (lx ++ le4 (Z_to_bv 64 (GzStateS.gz_err g)) ++ ly)] ++ map C8 sv));
            [ exact AOK
            | exact MC5
            | exact FR5
            | pose proof (cells_size_map_C8_53 sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize]; unfold SU_DS_FRAME in *; lia
            | exact SPD16
            | unfold SU_DS_FRAME in *; lia
            | unfold SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
            | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
            | exact SU_A53_H.off53_fmt_static
            | apply SU_A53_H.off53_args_static; assumption
            | apply SU_A53_H.off53_renders_args; assumption
            | apply SU_A53_H.off53_fp_calls_args
            | apply SU_A53_H.off53_line_len
            | apply SU_A53_H.off53_line_bytes
            | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; lia
            | exact OB3
            | exact FRM ]. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                         & MC6 & FRM6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6, MC6. subst d6.
        apply implMD_ret.
        rewrite (ret_pc_even S53U_RET_NOTE) by (unfold S53U_RET_NOTE; cbn; lia).
        eapply (su53_s4 _ v); [exact VR|]. apply evt_done.
        pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6].
        match type of SV6 with rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV6 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
         
        assert (PR23 : presSU F (winArmSU F) m2 m3).
        { apply (presSU_of_munch_out53 F _ _ m2 m3 MU3 WM3). intros a Ha HC.
          unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_FRAME in *.
            first [solve [clear - H1 SPA AL; split; [lia| split; [lia| split; [lia| exact I]]]] | split; [lia| split; [lia| split; [lia| exact I]]]].
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, SU_DS_FRAME in *.
            split; [first [solve [clear - R1 R4 R5 Hr Ha AL AH SPA ALO ARS; lia] | (lia)]| split; [first [solve [clear - R1 R4 R5 Hr Ha AL AH SPA ALO ARS; lia] | (lia)]| split; [first [solve [clear - R1 R4 R5 Hr Ha AL AH SPA ALO ARS; lia] | (lia)]| exact I]]].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP in H1.
            split; [unfold SU_DS_FRAME in *; lia|]. split.
            + intros X. apply H2. unfold plib_wSU, ralloc_static, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP,
                TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *. lia.
            + split; [| exact I]. intros X. apply H2. unfold plib_wSU, ralloc_static, PLIB_W_LO, PLIB_W_HI, RLIBC, RCTX, RERRNO,
                RSSP_GUARD, RGOT_SSP in *. lia. }
        assert (PR35 : presSU F (winArmSU F) m3 m5).
        { apply (presSU_of_munch_out53 F _ _ m3 m5 MU45 WM45). intros a Ha HC.
          unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDSU, SU_DS_SAVES_OFF, SU_DS_FRAME in *. clear - X. lia.
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. unfold SU_DS_FRAME in *. split; [first [solve [clear - Hr R4 SPA; lia] | lia]| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP, SU_DS_FRAME in *. split; [lia| exact I]. }
        assert (PRA6 : presSU F (winArmSU F) m m6).
        { eapply PA_fr_lib.presSU_trans; [exact PRA2|]. eapply PA_fr_lib.presSU_trans; [exact PR23|].
          eapply PA_fr_lib.presSU_trans; [exact PR35|]. eapply presSU_monoG53; [exact PR6| intros q X; left; exact X]. }
        assert (MF3 : mf 0 d d3).
        { change 0 with (0 + 0). eapply mf_trans; [exact MF2| apply mf_tsysU; exact PC2| lia| lia]. }
        pose proof (SU_A53_H.off53_line_len v (GzStateS.gz_err g)) as LL.
        assert (MF6 : mf (0 + 1) d (PA_model.vnote_d true (SU_A53_H.off53_line v (GzStateS.gz_err g)) d3)).
        { eapply mf_trans; [exact MF3| apply PA_model.vnote_d_mf; [lia| exact PC3]| lia| lia]. }
        unfold arm_postSU. cbv beta iota.
        do 31 eexists. split; [reflexivity|].
        split; [exact FC6|]. split; [destruct (v <? 0); unfold DSL_LIBERR, DSL_OK; lia|].
        split; [eexists; exact MC6|].
        split; [exact SV6|]. split; [exact LO6|]. split; [exact PRA6|].
        eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
      +  
        rewrite bindD_retD. cbv beta.
        assert (ERRN : GzqS.gz_errnum g = 0) by (unfold GzqS.gz_errnum; rewrite GV; reflexivity).
        rewrite ERRN.
        assert (NVALID : GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = false) by exact GV.
        apply PA_fr_lib.implM_prefix'.
        eapply (su53_s1 _ (ac_sp F - SU_DS_FRAME) pv m2 FR fc); [exact A0R| intros PZ; exfalso; lia|]. intros _.
        eapply (InspectUbsan.offset _ pv (GzStateS.gz_mode g) (GzStateS.gz_fd g) (GzStateS.gz_avail_in g) m2 FR fc
                  (DslZlibS.zt_sys (d_t d2)) (Z_to_bv 64 (DslZlibS.zt_errno (d_t d2))) (ac_lo F)).
        { exact MEMI2. }
        { right. split; [exact GO| unfold GzHandleSU.gz_ptrU; exact PTR]. }
        { exact SYS2. }
        { rewrite EA. exact ERR2. }
        { rewrite SPDR. exact STL2. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *. lia. }
        { rewrite TPR. unfold RATP. lia. }
        { rewrite EA, SPDR. unfold GzqLeaf.GZOFF_DEPTH, RERRNO, SU_DS_FRAME in *. lia. }
        { rewrite SPDR. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, SU_DS_FRAME in *. lia. }
        { rewrite EA. unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO. lia. }
        { right. rewrite EA, SPDR. pose proof (@ATOP_hi rc) as AHx. clear - PVR ALO ARS AHx AL. unfold GzqLeaf.GZOFF_DEPTH, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END, RERRNO, RATP, SU_DS_FRAME, ARM_STACK_SU in *. lia. }
        2:{ intros m' y5 y6 y7 y11' y12' y13' y14' y15' y16' y17 y28 y29 y30 y31 CALLS. exfalso.
            unfold GzqLeaf.gzoffset_calls in CALLS. rewrite NVALID in CALLS. destruct (negb (pv =? 0)); discriminate. }
        intros m3 y11' y12' NC MU3 WM3 MI3 STK3.
        rewrite SPDR in *.
        rewrite (ret_pc_even S53U_RET_OFF) by (unfold S53U_RET_OFF; cbn; lia).
        assert (STH3 : stk psegsUS m3 (ac_sp F - SU_DS_FRAME) (ac_sp F)).
        { eapply (stk_transport_disjoint psegsUS); [exact STH2| exact MU3| exact WM3|]. cbn [disjoint_from]. split; [lia| exact I]. }
        assert (ST3 : stk psegsUS m3 (ac_lo F) (ac_sp F))
          by exact (stk_merge psegsUS m3 (ac_lo F) (ac_sp F - SU_DS_FRAME) (ac_sp F) STK3 STH3 ltac:(clear - ARS; unfold ARM_STACK_SU, SU_DS_FRAME in *; lia)).
        assert (V3 : VAT psegsUS m3 (ac_sp F + SU_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V2| exact MU3| exact WM3|].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME. split; [lia| exact I]. }
        assert (MC3 : MemInvSUc librep hp F d2 st m3 c2).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d2 st m2 m3 _ c2 c2);
            first [ exact AOK| exact MC2| exact MU3| exact WM3| exact MI3| exact ST3| exact V3| exact REL2| exact WF2
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia)
                  | reflexivity | apply Z.le_refl | apply Nat.le_refl ]. }
        assert (LOC3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME) [CB 248 loc]).
        { eapply (rw_cells_transport psegsUS); [exact LOC2| exact MU3| exact WM3|].
          cbn [cells_size csize disjoint_from]. split; [lia| exact I]. }
        destruct (locals_C4_53 psegsUS m3 _ loc LOC3) as (lx & ly & lw & Llx & Lly & SPL3).
        assert (CW3 : rw_cells psegsUS m3 (ac_sp F - SU_DS_FRAME + 128) [C4 lw]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 1 1 SPL3) as X. cbn in X. exact X. }
        eapply (su53_s2 _ (Z_to_bv 64 (-1)) (ac_sp F - SU_DS_FRAME) lw m3 FR fc); [exact CW3| exact MI3|].
        intros m4 CQ4 MU4 WM4 MI4.
        destruct GE as (GE1 & GE2 & GE3 & GE4 & GE5 & GE6 & GE7 & GE8).
        assert (TRH : forall A cs, rw_cells psegsUS m2 A cs -> A + Z.of_nat (cells_size cs) <= ATOP -> rw_cells psegsUS m4 A cs).
        { intros A cs RC HA1.
          eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4|].
          - eapply (rw_cells_transport psegsUS); [exact RC| exact MU3| exact WM3|]. cbn [disjoint_from]. unfold SU_DS_FRAME in *. split; [clear - HA1 SPA ALO ARS; lia| exact I].
          - cbn [disjoint_from]. unfold SU_DS_FRAME in *. split; [clear - HA1 SPA ALO ARS; lia| exact I]. }
        eapply (InspectUbsan.error _ pv (ac_sp F - SU_DS_FRAME + 128) (GzStateS.gz_mode g) (GzStateS.gz_err g) ma m4 FR fc).
        { exact MI4. }
        { right. split; [| unfold GzHandleSU.gz_ptrU; exact PTR].
          split; [exact GE1|]. split; [exact GE2|]. split; [exact GE3|]. split; [exact GE4|]. split; [exact GE5|].
          split; [apply TRH; [exact GE6| cbn; lia]|].
          split; [apply TRH; [exact GE7| cbn; lia]|].
          apply TRH; [exact GE8| cbn; lia]. }
        { right. split; [unfold SU_DS_FRAME in *; lia|]. split; [unfold SU_DS_FRAME in *; lia|].
          split; [unfold SU_DS_FRAME in *; clear - A16; Z.div_mod_to_equations; lia|].
          split; [exists (Z_to_bv 64 0); exact CQ4|]. right. lia. }
        2:{ intros m' y11'' y12'' y13'' STO. exfalso. unfold GzqLeaf.gzerror_stores in STO. rewrite NVALID in STO.
            destruct (negb (pv =? 0)); discriminate. }
        intros y11'' y12'' y13'' NS.
        rewrite (ret_pc_even S53U_RET_ERR) by (unfold S53U_RET_ERR; cbn; lia).
        eapply (su53_s3 _ (Z_to_bv 64 (-1)) _ (ac_sp F - SU_DS_FRAME) 0 m4 FR fc); [lia| exact CQ4|].
        apply evt_done.
        assert (ST4 : stk psegsUS m4 (ac_lo F) (ac_sp F)).
        { apply (stk_store4U m3 m4 (ac_lo F) (ac_sp F) (ac_sp F - SU_DS_FRAME + 128) (Z_to_bv 64 0) ST3);
            [| exact WM4| exact CQ4| unfold SU_DS_FRAME in *; lia].
          replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) by lia. exact MU4. }
        assert (V4 : VAT psegsUS m4 (ac_sp F + SU_V_OFF) c2).
        { unfold VAT in *. eapply (rw_cells_transport psegsUS); [exact V3| exact MU4| exact WM4|].
          rewrite vcells_size. cbn [disjoint_from]. unfold SU_V_OFF, SU_DS_FRAME. split; [lia| exact I]. }
        assert (MC4 : MemInvSUc librep hp F d2 st m4 c2).
        { eapply (PA_fr_lib.minvc_step librep hp LR_FRAME LR_VM F d2 d2 st m3 m4 _ c2 c2);
            first [ exact AOK| exact MC3| exact MU4| exact WM4| exact MI4| exact ST4| exact V4| exact REL2| exact WF2
                  | (unfold PA_fr_lib.wbelow; repeat constructor; cbn [fst snd]; unfold SU_V_OFF, SU_DS_FRAME, ARM_STACK_SU in *; lia)
                  | reflexivity | apply Z.le_refl | apply Nat.le_refl ]. }
        replace (ac_sp F - SU_DS_FRAME + 128 + 4) with (ac_sp F - SU_DS_FRAME + 132) in MU4 by lia.
        assert (LX4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 128 lx]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 0 1 SPL3) as X. cbn in X. rewrite ?Z.add_0_r in X.
          eapply (rw_cells_transport psegsUS); [exact X| exact MU4| exact WM4| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LY4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + 132) [CB 116 ly]).
        { pose proof (GzqRepCellsP.rw_cells_slice psegsUS m3 _ _ 2 1 SPL3) as X. cbn in X.
          eapply (rw_cells_transport psegsUS); [exact X| exact MU4| exact WM4| cbn [cells_size csize disjoint_from]; lia]. }
        assert (LOC4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) [CB 248 (lx ++ le4 (Z_to_bv 64 0) ++ ly)]).
        { apply locals_merge53; [exact Llx| exact Lly|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m4 _ [CB 128 lx] [C4 (Z_to_bv 64 0); CB 116 ly])).
          split; [exact LX4|].
          apply (proj2 (Startup_kit.rw_cells_app psegsUS m4 _ [C4 (Z_to_bv 64 0)] [CB 116 ly])).
          split.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 128) by (cbn; lia) end. exact CQ4.
          - match goal with |- rw_cells _ _ ?A _ => replace A with (ac_sp F - SU_DS_FRAME + 132) by (cbn; lia) end. exact LY4. }
        assert (SV4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) (map C8 sv)).
        { pose proof (cells_size_map_C8_53 sv) as CSV. rewrite LSV in CSV.
          eapply (rw_cells_transport psegsUS); [| exact MU4| exact WM4| rewrite CSV; cbn [disjoint_from]; unfold SU_DS_SAVES_OFF; lia].
          eapply (rw_cells_transport psegsUS); [exact SV2| exact MU3| exact WM3|].
          rewrite CSV. cbn [disjoint_from]. unfold SU_DS_SAVES_OFF. split; [lia| exact I]. }
        assert (FR4 : rw_cells psegsUS m4 (ac_sp F - SU_DS_FRAME) ([CB 248 (lx ++ le4 (Z_to_bv 64 0) ++ ly)] ++ map C8 sv)).
        { apply (proj2 (Startup_kit.rw_cells_app psegsUS m4 _ _ _)). split; [exact LOC4|].
          match goal with |- rw_cells _ _ ?A _ =>
            replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
          exact SV4. }
        assert (VR : -2^63 <= -1 < 2^63) by lia.
        assert (ER : -2^31 <= 0 < 2^31) by lia.
        assert (OB4 : d_out_bytes d2 + 239 < 2^63) by (rewrite OB2; lia).
        eapply implMD_bind.
        { eapply (NOTE librep hp LR_FRAME LR_VM towrite_proof_r2_proof.towrite_proof_r2 F (ac_sp F - SU_DS_FRAME) d2 st m4 c2
                    SU_A53_H.ZF_gz_offset53 (SU_A53_H.off53_line (-1) 0) (SU_A53_H.off53_args (-1) 0) S53U_FMT []
                    ([CB 248 (lx ++ le4 (Z_to_bv 64 0) ++ ly)] ++ map C8 sv));
            [ exact AOK
            | exact MC4
            | exact FR4
            | pose proof (cells_size_map_C8_53 sv) as CSV; rewrite LSV in CSV; cbn [cells_size app csize]; unfold SU_DS_FRAME in *; lia
            | exact SPD16
            | unfold SU_DS_FRAME in *; lia
            | unfold SU_VNOTE_DEPTH, ARM_STACK_SU, SU_DS_FRAME in *; lia
            | cbn [u64s map app concat]; apply bytes_at_nil; unfold SU_DS_FRAME, SU_TR_FRAME, ARM_STACK_SU in *; lia
            | exact SU_A53_H.off53_fmt_static
            | apply SU_A53_H.off53_args_static; assumption
            | apply SU_A53_H.off53_renders_args; assumption
            | apply SU_A53_H.off53_fp_calls_args
            | apply SU_A53_H.off53_line_len
            | apply SU_A53_H.off53_line_bytes
            | unfold zlength; cbn [length Z.of_nat]; unfold SU_V_OFF, SU_DS_FRAME; lia
            | exact OB4
            | exact FRM ]. }
        cbv beta. intros [] d6 st6 ms6 PO6.
        destruct PO6 as (o0 & o1 & o2 & q0 & q1 & q2 & q3 & q4 & q5 & q6 & q7 & o3 & o4 & o5 & o6 & FR6 & fc6 & m6 & -> & FC6 & Ed6
                         & MC6 & FRM6 & PR6 & MU6 & WM6).
        cbn [snd] in Ed6, MC6. subst d6.
        apply implMD_ret.
        rewrite (ret_pc_even S53U_RET_NOTE) by (unfold S53U_RET_NOTE; cbn; lia).
        eapply (su53_s4 _ (-1)); [exact VR|]. apply evt_done.
        pose proof (proj1 (Startup_kit.rw_cells_app psegsUS _ _ [_] _) FRM6) as [LO6 SV6].
        match type of SV6 with rw_cells _ _ ?A _ =>
          replace A with (ac_sp F - SU_DS_FRAME + SU_DS_SAVES_OFF) in SV6 by (cbn [cells_size csize]; unfold SU_DS_SAVES_OFF; lia) end.
        assert (PR23 : presSU F (winArmSU F) m2 m3).
        { apply (presSU_of_munch_out53 F _ _ m2 m3 MU3 WM3). intros a Ha HC.
          unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. unfold SU_DS_FRAME in *. split; [lia| exact I].
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. unfold SU_DS_FRAME in *. split; [first [solve [clear - Hr R4 SPA; lia] | lia]| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP, SU_DS_FRAME in *. split; [lia| exact I]. }
        assert (PR34 : presSU F (winArmSU F) m3 m4).
        { apply (presSU_of_munch_out53 F _ _ m3 m4 MU4 WM4). intros a Ha HC.
          unfold pclientSU in HC. destruct HC as [[H1 H2]|[(b & Hb & Hr)|[H1 H2]]].
          - cbn [outside]. split; [| exact I]. intros X. apply H2. right. unfold winDSU, SU_DS_SAVES_OFF, SU_DS_FRAME in *. clear - X. lia.
          - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP2 (in_or_app _ _ _ (or_introl Hb))) as (R1 & _ & _ & R4 & R5).
            cbn [outside]. unfold SU_DS_FRAME in *. split; [first [solve [clear - Hr R4 SPA; lia] | lia]| exact I].
          - cbn [outside]. unfold PRELRO_LO, GLOBALS_TOP, SU_DS_FRAME in *. split; [lia| exact I]. }
        assert (PRA6 : presSU F (winArmSU F) m m6).
        { eapply PA_fr_lib.presSU_trans; [exact PRA2|]. eapply PA_fr_lib.presSU_trans; [exact PR23|].
          eapply PA_fr_lib.presSU_trans; [exact PR34|]. eapply presSU_monoG53; [exact PR6| intros q X; left; exact X]. }
        pose proof (SU_A53_H.off53_line_len (-1) 0) as LL.
        assert (MF6 : mf (0 + 1) d (PA_model.vnote_d true (SU_A53_H.off53_line (-1) 0) d2)).
        { eapply mf_trans; [exact MF2| apply PA_model.vnote_d_mf; [lia| exact PC2]| lia| lia]. }
        unfold arm_postSU. cbv beta iota.
        do 31 eexists. split; [reflexivity|].
        split; [exact FC6|]. split; [cbn; unfold DSL_LIBERR; lia|].
        split; [eexists; exact MC6|].
        split; [exact SV6|]. split; [exact LO6|]. split; [exact PRA6|].
        eapply mf_arm_frame; [exact MF6| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
    -  
      cbv iota. rewrite bindD_retD. cbv iota.
      apply PA_fr_lib.implM_prefix'.
      eapply (su53_s1 _ (ac_sp F - SU_DS_FRAME) 0 m2 FR fc); [lia| |intros X; exfalso; apply X; reflexivity].
      intros _. apply evt_done. apply implMD_ret. apply evt_done.
      unfold arm_postSU. cbv beta iota.
      do 31 eexists. split; [reflexivity|].
      split; [exact FRM|]. split; [unfold DSL_SKIP; lia|]. split; [exists c2; exact MC2|].
      split; [exact SV2|]. split; [exact LOC2|]. split; [exact PRA2|].
      eapply mf_arm_frame; [exact MF2| unfold ARM_OUT_MAX, ARM_NOTES_MAX; lia].
  Qed.

   
  Theorem SU_A53_proof : SU_A53.SU_A53_stmt zstepS zkill_def zkill_inf zkill_gz zser_def zser_inf zser_gz zser_fd librep hp.
  Proof using BK53S BKK53S HGET0 LR_FRAME LR_HP_NZ LR_KINDS LR_TSYS LR_VM LR_ZTINV NOTE Z53S.
    unfold SU_A53.SU_A53_stmt. eapply arm_stmtSUxB_of0; [exact offset_SU_core | exact BK53S | exact BKK53S].
  Qed.
End Arm53SU.
