(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Mem Cells Step Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad PState Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require AddrUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg RMallocRep RMallocTree RMalloc_iface SUSpFrame StdioFiles RDriver_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzLocaleP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzRepsC GzReadFrameHU GzRepsCFrame RMalloc_ifaceP ExitKitUS TrampSysStmtSU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require gzgets_sitePSU_facts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import ArmStmtSU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation mem := (word -> option byte).

 
 
 
Lemma ff_dj1 : forall lo hi A n, A + n <= lo \/ hi <= A -> disjoint_from [(lo, hi)] A n.
Proof. intros lo hi A n H. cbn. split; [exact H| exact I]. Qed.

Lemma ff_out1 : forall lo hi x, ~ (lo <= x < hi) -> outside [(lo, hi)] x.
Proof. intros lo hi x H. cbn. split; [exact H| exact I]. Qed.

Lemma ff_nodup_disj : forall {A : Type} (l1 l2 : list A) x, List.NoDup (l1 ++ l2) -> In x l1 -> In x l2 -> False.
Proof.
  intros A l1. induction l1 as [|y l1 IH]; intros l2 x ND I1 I2; [destruct I1|].
  cbn in ND. inversion ND as [|y' l' NI ND']; subst.
  destruct I1 as [<-|I1]; [apply NI; apply in_or_app; right; exact I2| exact (IH l2 x ND' I1 I2)].
Qed.

 
Ltac ffsz :=
  match goal with
  | |- context [Z.of_nat (cells_size ?cs)] =>
      let v := eval vm_compute in (Z.of_nat (cells_size cs)) in
      replace (Z.of_nat (cells_size cs)) with v by (vm_compute; reflexivity)
  end.

 
Lemma ff_arena : forall (m m' : mem) lo hi head ar LA,
  arena_chain psegsUS m head ar LA -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
  (forall b, In b LA -> blk_addr b + blk_size b <= lo \/ hi <= blk_addr b) ->
  arena_chain psegsUS m' head ar LA.
Proof.
  intros m m' lo hi head ar LA CH MU WM HB. revert head LA CH HB.
  induction ar as [|[b t] ar IH]; intros head [|[[b' A] sz] LA] CH HB; cbn in CH |- *; try exact CH.
  destruct CH as (E1 & E2 & E3 & A0 & TR & next & CELLS & CH'). repeat (split; [assumption|]).
  exists next. split.
  - eapply rw_cells_transport; [exact CELLS| exact MU| exact WM|]. apply ff_dj1. ffsz.
    specialize (HB _ (or_introl eq_refl)). cbn in HB. lia.
  - apply IH; [exact CH'|]. intros b0 Hb0. apply HB. right. exact Hb0.
Qed.

 
Lemma ff_scratch : forall (m m' : mem) lo hi (d : DS) LA,
  scratch_ok m d LA -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
  PDSL_STATICS + 40 <= lo \/ hi <= PDSL_STATICS + 8 ->
  (forall b, In b LA -> blk_addr b + blk_size b <= lo \/ hi <= blk_addr b) ->
  scratch_ok m' d LA.
Proof.
  intros m m' lo hi d LA (T1 & T2 & T3 & T4 & LA0 & p1 & p2 & p3 & p4 & A1 & A2 & A3 & A4 & j1 & j2 & j3 & ELA & SC & J1 & J2 & J3)
    MU WM HS HB.
  unfold scratch_ok. split; [exact T1|]. split; [exact T2|]. split; [exact T3|]. split; [exact T4|].
  exists LA0, p1, p2, p3, p4, A1, A2, A3, A4, j1, j2, j3. split; [exact ELA|].
  assert (I1 : In (p1, A1, 8208) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I2 : In (p2, A2, 16400) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  assert (I3 : In (p3, A3, 32784) LA) by (rewrite ELA; apply in_or_app; right; cbn; tauto).
  pose proof (HB _ I1) as B1. pose proof (HB _ I2) as B2. pose proof (HB _ I3) as B3. cbn in B1, B2, B3.
  split. { eapply rw_cells_transport; [exact SC| exact MU| exact WM|]. apply ff_dj1. ffsz. lia. }
  split. { eapply rw_cells_transport; [exact J1| exact MU| exact WM|]. apply ff_dj1. ffsz. lia. }
  split. { eapply rw_cells_transport; [exact J2| exact MU| exact WM|]. apply ff_dj1. ffsz. lia. }
  eapply rw_cells_transport; [exact J3| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
Qed.

 
Lemma ff_sys : forall (m m' : mem) lo hi (z : SysState.sysS),
  TrampSysStmtSU.sys_cells m z -> munch [(lo, hi)] m m' -> wmono psegsUS m m' ->
  hi <= AddrUS.d_fabsent - 1054208 \/ AddrUS.d_fabsent + 1624 <= lo ->
  TrampSysStmtSU.sys_cells m' z.
Proof.
  intros m m' lo hi z SC MU WM HS.
  unfold TrampSysStmtSU.sys_cells, TrampSysStmt.sys_cells in *.
  destruct SC as (S1 & S2 & S3 & S4 & (junk & S5) & WF).
  pose proof WF as (_ & _ & LF & _ & _ & LL & LP & LC & _).
  assert (C4L : forall l, cells_size (map (fun v => C4 (Z_to_bv 64 v)) l) = (4 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity| rewrite IH; lia]. }
  assert (CDL : forall l, cells_size (concat (map TrampSysStmt.desc_cells l)) = (24 * length l)%nat).
  { induction l as [|x l IH]; cbn; [reflexivity|]. rewrite IH. lia. }
  unfold TrampSysStmt.PLAN_TAB, TrampSysStmt.FBYTES, TrampSysStmt.SINK in *.
  split; [| split; [| split; [| split; [| split]]]].
  - eapply rw_cells_transport; [exact S1| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
  - eapply rw_cells_transport; [exact S2| exact MU| exact WM|]. apply ff_dj1.
    rewrite !cells_size_app, !C4L, CDL, LF, LL, LP, LC. unfold SysState.NFD. cbn. lia.
  - eapply rw_cells_transport; [exact S3| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
  - eapply rw_cells_transport; [exact S4| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
  - exists junk. eapply rw_cells_transport; [exact S5| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
  - exact WF.
Qed.

 
Lemma ff_io_cells : forall (m m' : mem) io,
  rw_cells psegsUS m SU_SC_IO [CB 32769 io] -> wmono psegsUS m m' -> exists io', rw_cells psegsUS m' SU_SC_IO [CB 32769 io'].
Proof.
  intros m m' io B WM.
  assert (E : Z.of_nat 32769 = 32769) by (vm_compute; reflexivity).
  pose proof (stk_of_rw_cells psegsUS m SU_SC_IO _ B) as S0. cbn [cells_size csize] in S0. rewrite Nat.add_0_r, E in S0.
  pose proof (GzReadFrameHU.grfh_stk_wmono m m' _ _ S0 WM) as S1.
  destruct (stk_carve psegsUS m' SU_SC_IO (SU_SC_IO + 32769) 32769 S1 ltac:(rewrite E; lia)) as [_ (junk & J)].
  rewrite E in J. replace (SU_SC_IO + 32769 - 32769) with SU_SC_IO in J by lia. exists junk. exact J.
Qed.

Section FactsFrame.
  Context {rc : runConstT}.
  Variable hp : option DslZlibS.zobj -> Z -> Prop.

  

  Lemma ff_minv : forall (F : actxSU) (d : DS) (st : PState) (m m' : mem) (c : vmc) (LA LBL : list block) (errv : word) (lo hi : Z),
    suactx_ok F -> MemInvSUcNL hp F d st m c LA LBL errv ->
    munch [(lo, hi)] m m' -> wmono psegsUS m m' -> mem_inv psegsUS m' ->
    lo <= hi -> hi <= ATOP ->
    (hi <= AddrUS.img_lo \/ AddrUS.img_hi <= lo) \/ (SU_SC_IO <= lo /\ hi <= SU_SC_IO + 32769) ->
    (forall b, In b (ac_lb F ++ LA) -> blk_addr b + blk_size b <= lo \/ hi <= blk_addr b) ->
    rclient_write_ok (ac_lb F ++ LA ++ LBL) (lo, hi) ->
    MemInvSUcNL hp F d st m' c LA LBL errv.
  Proof using Type.
    intros F d st m m' c LA LBL errv lo hi AOK MI MU WM MI' LH HA WIN HB RW.
    destruct MI as (V & REL & WF & CH & SCR & HP & CB & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR & UP & UR & SYS & SB &
                    MEMI & ST & AUX & RU).
    pose proof AOK as (A16 & ALO & AROOM & AAB & AB47 & INB & PKC).
    unfold ARM_STACK_SU, SU_DS_FRAME, SU_TR_FRAME in *.
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    unfold SU_SC_IO in WIN.
    assert (HBL : forall b, In b LA -> blk_addr b + blk_size b <= lo \/ hi <= blk_addr b)
      by (intros b Hb; apply HB; apply in_or_app; right; exact Hb).
    assert (HBF : blk_addr (ac_buf F) + blk_size (ac_buf F) <= lo \/ hi <= blk_addr (ac_buf F))
      by (apply HB; apply in_or_app; left; exact INB).
    unfold zlength in *.
    split. { unfold VAT in *. eapply rw_cells_transport; [exact V| exact MU| exact WM|]. apply ff_dj1.
             rewrite vcells_size. unfold VSIZE, SU_V_OFF. lia. }
    split; [exact REL|]. split; [exact WF|].
    split; [exact (ff_arena m m' lo hi _ _ _ CH MU WM HBL)|].
    split; [apply (ff_scratch m m' lo hi d LA SCR MU WM); [unfold PDSL_STATICS; lia| exact HBL]|].
    split. { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_frame_proof; [exact HP| exact MU| exact WM|].
             apply Forall_cons; [exact RW| apply Forall_nil]. }
    split; [exact CB|].
    split. { unfold aef_cells, PAEF_BLOCK, PAEF_EXT in *. destruct AEF as (E1 & E2 & E3 & (rest & LR & E4)).
             split; [| split; [| split]].
             - eapply rw_cells_transport; [exact E1| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
             - eapply rw_cells_transport; [exact E2| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
             - eapply rw_cells_transport; [exact E3| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
             - exists rest. split; [exact LR|]. eapply rw_cells_transport; [exact E4| exact MU| exact WM|].
               apply ff_dj1. ffsz. lia. }
    split. { unfold stdout_file in *. destruct SO as (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
             exists flags, mode, tail, bufbytes.
             split. { eapply rw_cells_transport; [exact F1| exact MU| exact WM|]. apply ff_dj1. ffsz. lia. }
             split; [exact F2|].
             split. { eapply rw_cells_transport; [exact F3| exact MU| exact WM|]. apply ff_dj1. ffsz. lia. }
             exact (conj F4 (conj F5 F6)). }
    split. { eapply bytes_at_transport; [exact PAY| exact MU|]. apply ff_dj1. unfold to_bytes. rewrite length_map. lia. }
    split. { eapply bytes_at_transport; [exact CFG| exact MU|]. apply ff_dj1. unfold to_bytes. rewrite length_map. lia. }
    split; [exact IB1|]. split; [exact IB2|]. split; [exact IB3|].
    split. { eapply rw_cells_transport; [exact ERR| exact MU| exact WM|]. apply ff_dj1. ffsz. unfold RERRNO. lia. }
    split. { unfold stdout_ptr_cells, PGOT_STDOUT, PSTDOUT_CONST in *. destruct UP as [U1 U2]. split.
             - eapply rw_cells_transport; [exact U1| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
             - eapply rw_cells_transport; [exact U2| exact MU| exact WM|]. apply ff_dj1. ffsz. lia. }
    split. { unfold prelro_cells0, PRELRO_LO, PRELRO_HI in *. intros a Ha. rewrite <- (UR a Ha).
             apply MU. unfold wz. rewrite unsigned_lit by lia. apply ff_out1. lia. }
    split. { apply (ff_sys m m' lo hi _ SYS MU WM). lia. }
    split. { unfold sbufs_cellsSU, SU_SC_FILE, SU_SC_ASTR, SU_SER_WIN in *.
             destruct SB as ((io & B1) & (fb & B2) & (sa & B3) & (sw & B4)).
             split; [| split; [| split]].
             - exact (ff_io_cells m m' io B1 WM).
             - exists fb. eapply rw_cells_transport; [exact B2| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
             - exists sa. eapply rw_cells_transport; [exact B3| exact MU| exact WM|]. apply ff_dj1. ffsz. lia.
             - exists sw. eapply rw_cells_transport; [exact B4| exact MU| exact WM|]. apply ff_dj1. ffsz. lia. }
    split; [exact MI'|].
    split. { eapply stk_transport_disjoint; [exact ST| exact MU| exact WM|]. apply ff_dj1. lia. }
    split; [| split; [exact (proj1 RU)| destruct (proj2 RU) as (sa & SA1 & SA2); exists sa; split; [| exact SA2];
                       unfold SU_SC_ASTR in *; eapply rw_cells_transport; [exact SA1| exact MU| exact WM|]; apply ff_dj1; ffsz; lia]].
    eapply rauxv_ok_frame; [exact AUX| exact MU| exact WM|].
    apply Forall_cons; [| apply Forall_nil]. cbn [fst snd]. unfold RAUXV_CELL. lia.
  Qed.

   
  Lemma io_minv : gzgets_sitePSU_facts.io_minv_stmt hp.
  Proof using Type.
    intros F d st m m' c LA LBL errv lo hi AOK MI L1 L2 L3 MU WM MI'.
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    pose proof (@ATOP_lo rc) as AL.
    apply (ff_minv F d st m m' c LA LBL errv lo hi AOK MI MU WM MI'); [lia| unfold SU_SC_IO in *; lia| right; lia| |].
    - intros b Hb.
      assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
      pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP Hb') as (_ & _ & _ & _ & R5).
      unfold SU_SC_IO in *. lia.
    - unfold rclient_write_ok. right. left. cbn [fst snd]. unfold SU_SC_IO, RLIBC, RCTX, RSSP_GUARD, RGOT_SSP in *. lia.
  Qed.

   
  Lemma state_minv : gzgets_sitePSU_facts.state_minv_stmt hp.
  Proof using Type.
    intros F d st m m' c LA LBL errv k p AOK MI Ik Ek Sk MU WM MI'.
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    assert (IkL : In k (ac_lb F ++ LA ++ LBL)) by (apply in_or_app; right; apply in_or_app; right; exact Ik).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP IkL) as (K1 & _ & K3 & K4 & K5).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_nodup_proof _ _ _ HP) as ND.
    subst p.
    apply (ff_minv F d st m m' c LA LBL errv _ _ AOK MI MU WM MI'); [lia| lia| left; lia| |].
    - intros b Hb.
      assert (Hb' : In b (ac_lb F ++ LA ++ LBL)) by (rewrite app_assoc; apply in_or_app; left; exact Hb).
      assert (NE : blk_id b <> blk_id k).
      { intros E. rewrite app_assoc, map_app in ND.
        apply (ff_nodup_disj _ _ (blk_id b) ND); [apply in_map; exact Hb| rewrite E; apply in_map; exact Ik]. }
      destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof _ _ _ _ _ HP Hb' IkL NE); lia.
    - unfold rclient_write_ok. right. right. exists k. cbn [fst snd]. split; [exact IkL| lia].
  Qed.

   
  Lemma io_rep : gzgets_sitePSU_facts.io_rep_stmt hp.
  Proof using Type.
    intros F d st m m' c LA LBL errv L p g lo hi MI REP INH L1 L2 L3 MU WM.
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    pose proof REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                       & (k0 & Lk0 & Ak0 & Sk0) & _).
    destruct INH as (_ & INB & _).
    assert (BR : forall b k, In b (gz_blks g) -> L b = Some k -> rblock_range (blk_addr k) (blk_size k)).
    { intros b k Hb Lk. destruct (INB b Hb) as (k' & Lk' & Ik'). rewrite Lk in Lk'. injection Lk' as <-.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP). rewrite <- app_assoc in Ik'. exact Ik'. }
    assert (IS : In (gz_self g) (gz_blks g)) by (unfold gz_blks; cbn; left; reflexivity).
    apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.GzRepsCFrame.gzrepC_agree m m' L L p g REP); [intros; reflexivity|].
    intros a Ha. unfold SU_SC_IO in *.
    assert (IN : exists k, rblock_range (blk_addr k) (blk_size k) /\ blk_addr k <= a < blk_addr k + blk_size k).
    { destruct Ha as [Ha|(b & k & Hb & _ & Lk & Hr)].
      - exists k0. split; [exact (BR _ _ IS Lk0)| lia].
      - exists k. split; [exact (BR _ _ Hb Lk)| exact Hr]. }
    destruct IN as (k & (R1 & _ & R3 & R4 & R5) & Hr).
    pose proof (@ATOP_hi rc) as AH.
    apply MU. rewrite wa_unsigned by lia. apply ff_out1. lia.
  Qed.

   
  Lemma locale_keep : gzgets_sitePSU_facts.locale_keep_stmt hp.
  Proof using Type.
    intros F d st m m' c LA LBL errv lo hi AOK MI LOC WIN MU WM.
    pose proof MI as (_ & _ & _ & _ & _ & HP & _).
    pose proof AOK as (_ & ALO & _).
    pose proof (@ATOP_lo rc) as AL.
    apply (ExitKitUS.LOCALE_OK_magreeSU (fun a => outside [(lo, hi)] a) m m');
      [exact (DrvAgree.magree_of_munch psegsUS [(lo, hi)] m m' MU WM)| |exact LOC].
    intros a Ha. unfold ExitKitUS.locale_tlsSU, RATP in Ha. apply ff_out1.
    destruct WIN as [[W1 W2]|[(k & Ik & K1 & K2)|[W1 W2]]].
    - unfold SU_SC_IO in *. lia.
    - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_ifaceP.RHEAP_block_range_proof _ _ _ _ HP
                    ltac:(apply in_or_app; right; apply in_or_app; right; exact Ik)) as (_ & _ & _ & _ & R5).
      lia.
    - lia.
  Qed.
End FactsFrame.
