(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS GzWrite_m GzWriteRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRunFacts GzVprintfRunW6 GzReadLfrS GzCompRunCPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzErrorRun GzReadRun GzRunS GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzLiftSeqP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg GzStateP TrampSysStmt GzCallP GzWriteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzVacateS GzDpostSeqP SysCellsP GzStateRebuildP ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzBmapLawsP GzKeepSeqP GzRpresFreshP GzCstoreP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS GzVprintfS RoLitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require GzMsgRoKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require Import GzVprintfPhases.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzVprintfWalkP.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge SysStep Nodes Decode Arr FP RunConst InitMem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).
Module TVW := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzVprintfRunW6.
Module TRF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzRunFacts.

 
Definition tl_adv (g : gzst) (r : Z) : gzst :=
  gz_set_pos (SysState.s64 (gz_pos g + r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g + r)) g).
Definition tl_undo (g : gzst) (r : Z) : gzst :=
  gz_set_pos (SysState.s64 (gz_pos g - r)) (gz_set_avail_in (SysState.m32 (gz_avail_in g - r)) g).
Definition tl_k (r : Z) (p : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let '(v, g) := p in
  if v =? 1 then
    if negb (gz_again (tl_undo g r) =? 0) then gzv_stall hk (tl_undo g r)
    else ZIface.sret (gz_err (tl_undo g r), tl_undo g r)
  else if negb (gz_err g =? Z_OK) && (gz_again g =? 0) then ZIface.sret (gz_err g, g)
  else ZIface.sret (r, g).

Lemma tl_s64_small : forall x, 0 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x H. unfold SysState.s64, SysState.m64. rewrite Z.mod_small by lia.
  rewrite (proj2 (Z.ltb_lt _ _)) by lia. reflexivity.
Qed.

Lemma tl_adv_plain : forall g r, 0 <= gz_avail_in g + r < 2^32 -> 0 <= gz_pos g + r < 2^63 ->
  tl_adv g r = gz_set_pos (gz_pos g + r) (gz_set_avail_in (gz_avail_in g + r) g).
Proof.
  intros g r HA HP. unfold tl_adv. rewrite tl_s64_small by exact HP. unfold SysState.m32.
  rewrite (Z.mod_small (gz_avail_in g + r)) by lia. reflexivity.
Qed.

Lemma tl_undo_plain : forall g r, 0 <= gz_avail_in g - r < 2^32 -> 0 <= gz_pos g - r < 2^63 ->
  tl_undo g r = gz_set_pos (gz_pos g - r) (gz_set_avail_in (gz_avail_in g - r) g).
Proof.
  intros g r HA HP. unfold tl_undo. rewrite tl_s64_small by exact HP. unfold SysState.m32.
  rewrite (Z.mod_small (gz_avail_in g - r)) by lia. reflexivity.
Qed.

Lemma tl_split : forall (hk : GH) g r,
  gzv_tail hk g r = ZIface.sbind (vacate_x hk (tl_adv g r)) (fun p => tl_k r p hk).
Proof. intros hk g r. reflexivity. Qed.

 
Lemma tl_k_runL : forall g0 r v g3 kept, TVW.vw_post g0 (v, g3) kept -> gz_size g0 <> 0 -> 0 < r ->
  r < gz_size g0 -> gz_avail_in g0 <= gz_size g0 + r ->
  TRF.gz_runL 1 1 ZHooksD.G0 (tl_k r (v, g3)) (gz_blks g3) (fun _ _ => True).
Proof.
  intros g0 r v g3 kept (P2 & W2' & SF2 & AV2 & V01 & V0 & V1 & SZ2 & E2 & PO2 & SK2 & HV2) S0 R0 RS AS.
  cbn [fst snd] in *. unfold tl_k.
  destruct (Z.eqb_spec v 1) as [Ev | Ev].
  - destruct (V1 Ev) as (NX2 & SL2).
    assert (SZ2' : gz_size g3 <> 0) by lia.
    assert (W2 : 2 * gz_want g3 <= 8388640) by (destruct W2' as [(_ & _ & W2 & _) _]; exact W2).
    assert (WS2 : gz_size g3 = gz_want g3) by exact (TVW.vw_wokwc_size g3 W2' SZ2').
    assert (AV3 : SysState.m32 (gz_avail_in g3 - r) = gz_avail_in g3 - r).
    { unfold SysState.m32. apply Z.mod_small. lia. }
    assert (WW3 : GzWriteRun.gz_wokw (tl_undo g3 r)).
    { unfold tl_undo. apply TVW.vw_wokwc_strict.
      - rewrite AV3. exact (TVW.vw_wokwc_setavail g3 0 (gz_avail_in g3 - r) _ W2' SZ2' NX2 ltac:(lia) ltac:(lia) ltac:(lia)).
      - intros _. cbn [gz_set_pos gz_set_avail_in gz_next_in gz_avail_in gz_size]. split.
        + intros a E. exfalso. rewrite NX2 in E. discriminate E.
        + intros q' E _. rewrite NX2 in E. injection E as <-. rewrite AV3. lia. }
    destruct (negb (gz_again (tl_undo g3 r) =? 0)).
    + change (gz_blks g3) with (gz_blks (tl_undo g3 r)).
      eapply (TRF.gz_runL_weaken 1 1 1 1); [lia | lia | intros p k _; exact I | apply TVW.vw_stall_runL].
      * destruct WW3 as (_ & HX & _). exact HX.
      * destruct WW3 as (_ & _ & _ & HPO). exact HPO.
    + apply TRF.gz_runL_ret; [lia | lia | exact I].
  - destruct (negb (gz_err g3 =? Z_OK) && (gz_again g3 =? 0));
      (apply TRF.gz_runL_ret; [lia | lia | exact I]).
Qed.

Lemma tl_k_lfr : forall r p, TRF.gz_lfr ZHooksD.G0 (tl_k r p).
Proof.
  intros r [v g]. unfold tl_k.
  apply TRF.gz_lfr_if.
  - apply TRF.gz_lfr_if.
    + unfold gzv_stall. apply TRF.gz_lfr_bind;
        [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzReadLfrS.gz_error_h_lfr | intros; apply TRF.gz_lfr_ret].
    + apply TRF.gz_lfr_ret.
  - apply TRF.gz_lfr_if; apply TRF.gz_lfr_ret.
Qed.

 
Definition gzc_pre (g : gzst) (pa ma ia oa nx st jk hw ef rs fn : Z) (pad1 pad2 : list byte) : list cell :=
  [c4 (gz_have g); CB 4 pad1; c8 (if gz_next_live g then oa + gz_next g else nx); c8 (gz_pos g);
   c4 (gz_mode g); c4 (gz_fd g); c8 pa; c4 (gz_size g); c4 (gz_want g);
   c8 ia; c8 oa; c4 (gz_direct g);
   c4 (pick (gz_rd g) (gz_junk g) jk); c4 (pick (gz_rd g) (gz_how g) hw); c4 (gz_again g);
   c8 (pick (gz_rd g) (gz_start g) st); c4 (pick (gz_rd g) (gz_eof g) ef); c4 (gz_past g);
   c4 (gz_level g); c4 (gz_strategy g);
   c4 (pick (negb (gz_rd g)) (gz_reset g) rs); c4 (pick (negb (gz_rd g)) (gz_finish g) fn);
   c8 (gz_skip g); c4 (gz_err g); CB 4 pad2; c8 ma].
Definition gzc_post (g : gzst) (oa no ao : Z) (zr1 zr2 : list byte) : list cell :=
  [c4 (gz_avail_in g); CB 12 zr1; c8 (if gz_has_def g then gz_ptr_val oa (gz_next_out g) else no);
   c4 (pick (gz_has_def g) (gz_avail_out g) ao); CB 76 zr2].

Lemma gzc_split : forall g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2,
  gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 =
  gzc_pre g pa ma ia oa nx st jk hw ef rs fn pad1 pad2
  ++ [c8 (if gz_avail_in g =? 0 then ni else gz_ptr_val ia (gz_next_in g))] ++ gzc_post g oa no ao zr1 zr2.
Proof. reflexivity. Qed.

Lemma gzc_pre_size : forall g pa ma ia oa nx st jk hw ef rs fn pad1 pad2,
  cells_size (gzc_pre g pa ma ia oa nx st jk hw ef rs fn pad1 pad2) = 136%nat.
Proof. reflexivity. Qed.

 
Lemma gzc_set136 : forall (m : mem) p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v,
  gz_avail_in g = 0 ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  rw_cells psegsS m (p + 136) [c8 v] ->
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn v no ao pad1 pad2 zr1 zr2).
Proof.
  intros m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 v A0 Hc Hv.
  rewrite gzc_split in Hc |- *. rewrite A0 in Hc |- *. cbn [Z.eqb] in Hc |- *.
  apply rw_cells_app in Hc as [H1 H2]. apply rw_cells_app in H2 as [_ H3].
  apply rw_cells_app. split; [exact H1|]. apply rw_cells_app. rewrite gzc_pre_size in *.
  split; [exact Hv | exact H3].
Qed.



Lemma tl_cells_ni : forall (m : mem) L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 defrep infrep,
  rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) ->
  gz_whinv psegsS m L p g -> gz_size g <> 0 -> gzrest psegsS defrep infrep m L p g pa ma ia oa ->
  exists ni', rw_cells psegsS m p (gz_cells g pa ma ia oa nx st jk hw ef rs fn ni' no ao pad1 pad2 zr1 zr2)
              /\ (gz_avail_in g = 0 -> ni' = gz_ptr_val ia (gz_next_in g)).
Proof.
  intros m L p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 defrep infrep Hc (_ & H136) Hs
    (_ & _ & _ & Hbuf & _).
  destruct (Z.eq_dec (gz_avail_in g) 0) as [A0 | A0].
  - destruct (H136 Hs) as (b & s & k & Hin & Hk & C).
    assert (Hb : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact Hs).
    destruct (Hbuf Hb) as [Hi _]. rewrite Hin in Hi. destruct Hi as ((k' & Hk' & HA & _) & _).
    rewrite Hk in Hk'. injection Hk' as <-.
    exists (gz_ptr_val ia (gz_next_in g)). split; [| intros _; reflexivity].
    apply (gzc_set136 m p g pa ma ia oa nx st jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 _ A0 Hc).
    rewrite <- HA. exact C.
  - exists ni. split; [exact Hc | intros E; exfalso; exact (A0 E)].
Qed.

 
Lemma tl_gzrest_adv : forall (m : mem) L p g pa ma ia oa q r pos' b s k defrep infrep,
  gzrest psegsS defrep infrep m L p g pa ma ia oa -> gz_size g <> 0 ->
  gz_next_in g = GpBuf q -> 0 <= q -> 0 <= gz_avail_in g -> 0 < r ->
  gz_in g = Some (b, s) -> L b = Some k -> q + gz_avail_in g + r <= Z.of_nat (length s) ->
  (exists j1 j2, rw_cells psegsS m (blk_addr k)
     [CB (Z.to_nat q) j1; CB (Z.to_nat (gz_avail_in g + r)) (zbytes (gz_slice s q (q + gz_avail_in g + r)));
      CB (length s - Z.to_nat (q + gz_avail_in g + r)) j2]) ->
  gzrest psegsS defrep infrep m L p (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g)) pa ma ia oa.
Proof.
  intros m L p g pa ma ia oa q r pos' b s k defrep infrep (Hpb & Hpc & Hmsg & Hbuf & Hs) SZ NX Q0 A0 R0 Hin Hk LEN
    (j1 & j2 & C).
  assert (Hb : gz_bufs g = true) by (unfold gz_bufs; apply negb_true_iff; apply Z.eqb_neq; exact SZ).
  destruct (Hbuf Hb) as [Hi Ho]. rewrite Hin in Hi. destruct Hi as ((k' & Hk' & HA & Hn) & _).
  rewrite Hk in Hk'. injection Hk' as <-.
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hs].
  intros _. split; [| exact Ho].
  change (gz_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_in g). rewrite Hin.
  unfold gz_in_live. change (gz_next_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_next_in g).
  change (gz_avail_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g + r) g))) with (gz_avail_in g + r).
  rewrite NX. replace (gz_avail_in g + r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd].
  split; [exists k; split; [exact Hk | split; [exact HA | exact Hn]]|].
  split; [lia|]. split; [lia|].
  exists j1, j2. rewrite <- HA.
  replace (q + (gz_avail_in g + r) - q) with (gz_avail_in g + r) by lia.
  replace (q + (gz_avail_in g + r)) with (q + gz_avail_in g + r) by lia. exact C.
Qed.

Lemma tl_firstn_add : forall {A} n k (l : list A), firstn (n + k) l = firstn n l ++ firstn k (skipn n l).
Proof.
  induction n as [|n IH]; intros k l; [reflexivity|].
  destruct l as [|x l]; [destruct k; reflexivity | cbn [firstn skipn Nat.add app]; rewrite IH; reflexivity].
Qed.

 
Lemma tl_rw_cells_rebytes : forall m A cs cs', rw_cells psegsS m A cs -> cells_wf cs' -> cells_bytes cs' = cells_bytes cs ->
  rw_cells psegsS m A cs'.
Proof.
  intros m A cs cs' [[Hw Hb] Hwr] Hw' Heq. split; [split; [exact Hw'| rewrite Heq; exact Hb]|].
  rewrite <- (cells_bytes_length cs') by exact Hw'. rewrite Heq, (cells_bytes_length cs Hw). exact Hwr.
Qed.

 
Lemma tl_buf_ok_shrink : forall (m : mem) L o a lo hi hi',
  buf_ok psegsS m L o a lo hi -> lo <= hi' <= hi -> buf_ok psegsS m L o a lo hi'.
Proof.
  intros m L [[b s]|] a lo hi hi' H R; [| exact I].
  destruct H as (Hb & Hl & Hh & j1 & j2 & C).
  split; [exact Hb|]. split; [lia|]. split; [lia|].
  pose proof C as ((Cwf & _) & _). cbn [cells_wf cell_wf] in Cwf. destruct Cwf as (Lj1 & LX & Lj2 & _).
  exists j1, (zbytes (gz_slice s hi' hi) ++ j2).
  apply (tl_rw_cells_rebytes m a _ _ C).
  - cbn [cells_wf cell_wf]. split; [exact Lj1|].
    split; [| split; [| exact I]].
    + unfold zbytes, gz_slice. rewrite length_map, length_firstn, length_skipn. lia.
    + rewrite length_app. unfold zbytes, gz_slice. rewrite length_map, length_firstn, length_skipn, Lj2. lia.
  - cbn [cells_bytes cbytes]. rewrite !app_nil_r. f_equal. rewrite app_assoc. f_equal.
    unfold zbytes, gz_slice. rewrite <- map_app. f_equal.
    replace (Z.to_nat hi') with (Z.to_nat (hi' - lo) + Z.to_nat lo)%nat by lia.
    rewrite <- skipn_skipn, <- tl_firstn_add.
    replace (Z.to_nat (hi' - lo) + Z.to_nat (hi - hi'))%nat with (Z.to_nat (hi - lo)) by lia. reflexivity.
Qed.

 
Lemma tl_gzrest_undo : forall (m : mem) L p g pa ma ia oa r pos' defrep infrep,
  gzrest psegsS defrep infrep m L p g pa ma ia oa -> gz_next_in g = GpBuf 0 -> 0 < r < gz_avail_in g ->
  gzrest psegsS defrep infrep m L p (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g)) pa ma ia oa.
Proof.
  intros m L p g pa ma ia oa r pos' defrep infrep (Hpb & Hpc & Hmsg & Hbuf & Hs) NX R.
  split; [exact Hpb|]. split; [exact Hpc|]. split; [exact Hmsg|]. split; [| exact Hs].
  intros Hb. destruct (Hbuf Hb) as [Hi Ho]. split; [| exact Ho].
  change (gz_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g))) with (gz_in g).
  unfold gz_in_live in *.
  change (gz_next_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g))) with (gz_next_in g).
  change (gz_avail_in (gz_set_pos pos' (gz_set_avail_in (gz_avail_in g - r) g))) with (gz_avail_in g - r).
  rewrite NX in *. replace (gz_avail_in g =? 0) with false in Hi by (symmetry; apply Z.eqb_neq; lia).
  replace (gz_avail_in g - r =? 0) with false by (symmetry; apply Z.eqb_neq; lia). cbn [fst snd] in *.
  apply (tl_buf_ok_shrink m L _ ia 0 (0 + gz_avail_in g) (0 + (gz_avail_in g - r)) Hi). lia.
Qed.

 
Lemma gz_stall_lit : forall m : mem, Mem.mem_inv psegsS m ->
  exists slack : list byte,
    let a := GzVprintfS.STALL_A in let s := STALL_MSG in
    0 < a /\ a + Z.of_nat (length s) + 8 <= 2^47
    /\ Mem.bytes_at psegsS m a (zbytes (s ++ [0])) /\ Forall (fun c => 0 < c < 256) s /\ Z.of_nat (length s) <= 40
    /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr psegsS (Z_to_bv 64 x) = true)
    /\ Mem.bytes_at psegsS m (a + Z.of_nat (length s) + 1) slack
    /\ (- (a + Z.of_nat (length s) + 1)) mod 8 <= Z.of_nat (length slack) <= 7.
Proof.
  intros m MI.
  assert (RL : RoLitP.ro_lit GzVprintfS.STALL_A STALL_MSG) by (apply RoLitP.ro_lit_of_b; vm_compute; reflexivity).
  destruct RL as (RO & BY & BR).
  set (b := GzVprintfS.STALL_A + Z.of_nat (length STALL_MSG) + 1).
  exists (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.rom_slack psegsS b (Z.to_nat ((- b) mod 8))).
  cbv zeta. fold b.
  assert (LS : Z.of_nat (length STALL_MSG) = 25) by reflexivity.
  assert (AV : 0 < GzVprintfS.STALL_A /\ GzVprintfS.STALL_A + 25 + 8 <= 2^47)
    by (split; apply Z.ltb_lt || apply Z.leb_le; vm_compute; reflexivity).
  split; [lia|]. split; [lia|].
  split; [exact (BY m MI)|]. split; [exact BR|]. split; [lia|]. split; [exact RO|].
  split.
  - apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.rom_slack_at;
      [exact MI| unfold b; lia| unfold b; rewrite LS; apply Z.leb_le; vm_compute; reflexivity|].
    unfold b. vm_compute. reflexivity.
  - rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp.GzMsgRoKitP.rom_slack_length. unfold b. rewrite LS.
    split; apply Z.leb_le; vm_compute; reflexivity.
Qed.

 
Lemma tl_in_blks_dec : forall (LB : list block) a, {GzCallP.gz_in_blks LB a} + {~ GzCallP.gz_in_blks LB a}.
Proof.
  induction LB as [|k LB IH]; intros a.
  - right. intros (k & [] & _).
  - destruct (Z_le_dec (blk_addr k) a) as [H1 | H1]; [destruct (Z_lt_dec a (blk_addr k + blk_size k)) as [H2 | H2]|].
    + left. exists k. split; [left; reflexivity | lia].
    + destruct (IH a) as [H | N].
      * left. destruct H as (k' & Hk' & Ha). exists k'. split; [right; exact Hk' | exact Ha].
      * right. intros (k' & [E | Hk'] & Ha); [subst k'; lia | apply N; exists k'; split; [exact Hk' | exact Ha]].
    + destruct (IH a) as [H | N].
      * left. destruct H as (k' & Hk' & Ha). exists k'. split; [right; exact Hk' | exact Ha].
      * right. intros (k' & [E | Hk'] & Ha); [subst k'; lia | apply N; exists k'; split; [exact Hk' | exact Ha]].
Qed.

 
Lemma tl_stk_agree : forall (m m' : mem) lo hi, stk psegsS m lo hi -> wmono psegsS m m' ->
  (forall a, lo <= a < hi -> m' (wa a) = m (wa a)) -> stk psegsS m' lo hi.
Proof.
  intros m m' lo hi (H1 & H2 & H) WM E. split; [exact H1|]. split; [exact H2|].
  intros a Ha. destruct (H a Ha) as (Hw & b & Hb). split; [exact (WM _ Hw)|].
  exists b. unfold mrd in *. rewrite (E a Ha). exact Hb.
Qed.

 
Lemma tl_word_of_unsigned : forall (a : word) p, bv_unsigned a = p -> a = Z_to_bv 64 p.
Proof. intros a p H. subst p. symmetry. apply bv_eq. rewrite unsigned_lit_wrap. apply Z.mod_small. apply bv_unsigned_in_range. Qed.

 
 
Lemma gzerr_req_ok : forall (g : gzst) (s : list Z), GzPathS.gz_path_ok g -> Z.of_nat (length s) <= 40 ->
  forall b, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g s)).
Proof.
  intros g s HP HL b. unfold GzPathS.gz_path_ok, GzPathS.GZ_PATH_MAX in HP.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT, gz_msg_size.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ArmSpec.LIBREQ_MAX. lia.
Qed.

 
Lemma gzerr_h_sys : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') -> ZHooksS.gs_sys gh' = ZHooksS.gs_sys gh.
Proof.
  intros garb g err msg gh a gh' E.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|]; try destruct (err =? ZIface.Z_MEM_ERROR);
    cbn -[gz_error_m gz_msg_size] in E;
    unfold ZIface.sret, ZHooksS.tramp_alloc in E; cbn -[gz_error_m gz_msg_size] in E;
    repeat match type of E with context [if ?c then _ else _] => destruct c end;
    cbn -[gz_error_m gz_msg_size] in E;
    injection E as _ <-; reflexivity.
Qed.

 
Lemma gzerr_h_errno : forall garb (g : gzst) err msg (gh : ZHooksS.zgS) (a : gzst) (gh' : ZHooksS.zgS),
  GzErrorS.gz_error_h (ZHooksS.hooksS garb) g err msg gh = Prog.MRet (a, gh') ->
  ZHooksS.gs_errno gh' = ZHooksS.gs_errno gh \/ ZHooksS.gs_errno gh' = 12.
Proof.
  intros garb g err msg gh a gh' E.
  unfold GzErrorS.gz_error_h, GzErrorS.gz_msg_free_h in E.
  destruct (gz_msg_freed g) as [b|]; destruct msg as [s|]; try destruct (err =? ZIface.Z_MEM_ERROR);
    cbn -[gz_error_m gz_msg_size] in E;
    unfold ZIface.sret, ZHooksS.tramp_alloc in E; cbn -[gz_error_m gz_msg_size] in E;
    repeat match type of E with context [if ?c then _ else _] => destruct c end;
    cbn -[gz_error_m gz_msg_size] in E;
    injection E as _ <-; first [left; reflexivity | right; reflexivity].
Qed.

 
Lemma gzerr_granted_ge : forall es t gr own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own gr es -> In b (GzRunS.gz_granted es) -> t <= Z.of_N b.
Proof.
  induction es as [|e es IH]; intros t gr own b Ht Hb EV Hin; [cbn in Hin; contradiction|].
  destruct e as [b' n'|i|b']; cbn [GzRunS.gz_granted GzRunS.gz_events_ok GzRunS.gz_ntick] in Hb, EV, Hin.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [Eb EV]. rewrite E1 in EV. destruct Hin as [Hin|Hin].
    + subst b b'. rewrite Z2N.id by lia. lia.
    + pose proof (IH (t + Z.of_nat 1) (b' :: gr) own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq 1 t Ht ltac:(lia)) as E1.
    cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks] in E1.
    destruct EV as [_ EV]. rewrite E1 in EV. pose proof (IH (t + Z.of_nat 1) gr own b ltac:(lia) ltac:(lia) EV Hin). lia.
  - destruct EV as [_ EV]. exact (IH t gr own b Ht ltac:(lia) EV Hin).
Qed.

 
Lemma gzerr_kept_fresh : forall es t own b, 0 <= t -> t + Z.of_nat (GzRunS.gz_ntick es) < 2^32 ->
  GzRunS.gz_events_ok t own [] es -> In b (GzRunS.gz_kept own es) -> In b own \/ t <= Z.of_N b.
Proof.
  intros es t own b Ht Hb EV Hin.
  destruct (GzRunFacts.gz_kept_incl es own b Hin) as [H|H]; [left; exact H|].
  right. exact (gzerr_granted_ge es t [] own b Ht Hb EV H).
Qed.

Section GzVprintfTail.
  Context {rc : runConstT}.
   
  Variable SYS_B : Z.
  Variable RHEAP : PState -> list block -> mem -> Prop.
  Variable rpresS : list block -> Z -> (Z -> Prop) -> mem -> mem -> Prop.
  Variable lbl_relS : list (N * (bptr * Z)) -> list block -> Prop.
  Variable bmapS : list (N * (bptr * Z)) -> list block -> N -> option block.
  Variable sched_rep : mem -> DS -> Prop.
  Variable sched_fp : Z -> Prop.
  Variable rauxv_okS : mem -> Z -> Prop.
  Variable str_out : Z -> Z -> Prop.
  Variable RATPS : Z.
  Variable prelro0S : mem -> Prop.
  Variable rclientS : list block -> Z -> Z -> Prop.
  Variable gz_defrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> DeflateState.deflate_state -> Prop.
  Variable gz_infrep : mem -> (N -> option block) -> Z -> ZIface.zstrm -> InflateState.inflate_state -> Prop.
  Variable gz_rhinv : mem -> (N -> option block) -> Z -> gzst -> Prop.
  Variable GZERROR_STACK_S : Z.
  #[local] Abbreviation Lof d LBL := (bmapS (DState.d_blocks d) LBL).
  #[local] Abbreviation cpre := (@GzCallP.gz_call_pre rc psegsS SYS_B RHEAP lbl_relS sched_rep rauxv_okS RATPS prelro0S).
  #[local] Abbreviation cpost := (GzCallP.gz_call_post psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS).
  #[local] Abbreviation STK := (GzVprintfS.GZVPRINTF_STACK_S GZERROR_STACK_S).
  #[local] Abbreviation T1 := (GzVacateS.GZVACATE_TICKS_S + GzOpenS.GZERROR_TICKS).

   
  Hypothesis RHB : @GzCallP.GZ_RHEAP_BELOW rc RHEAP.
  Hypothesis SCF : GzCallP.GZ_SCHED_FRAME psegsS sched_rep sched_fp.
  Hypothesis SCB : @GzCallP.GZ_SCHED_BELOW rc sched_fp.
  Hypothesis RHH : GzCallP.GZ_RHEAP_HSTORE psegsS RHEAP.
  Hypothesis RXH : GzCallP.GZ_RAUXV_HSTORE psegsS RHEAP rauxv_okS.
  Hypothesis PRH : GzCallP.GZ_PRELRO_HSTORE psegsS RHEAP prelro0S.
  Hypothesis APX : GzCallP.GZ_HEAP_APART_XSYS SYS_B RHEAP sched_fp RATPS.
  Hypothesis RPX : GzCallP.GZ_RPRES_X psegsS rpresS.
  Hypothesis RPC : GzCallP.GZ_RPRES_CLIENT psegsS rpresS rclientS.
  Hypothesis RCA : GzCallP.GZ_RCLIENT_ABOVE rclientS.
  Hypothesis TLC : GzCallP.GZ_TLS_CLIENT SYS_B sched_fp RATPS rclientS.
  Hypothesis RHT : GzDpostSeqP.GZ_RHEAP_TLS RHEAP RATPS.
  Hypothesis BMI : GzCallP.BMAP_IN bmapS.
  Hypothesis LOOKUP : GzBmapLawsP.GZ_BMAP_LOOKUP lbl_relS bmapS.
   
  Hypothesis FDH : GZ_DEFREP_HEAP_FRAME psegsS gz_defrep.
  Hypothesis FIH : GZ_INFREP_HEAP_FRAME psegsS gz_infrep.

   
  Lemma tl_whinv_agree : forall (m m' : mem) L p g,
    gz_whinv psegsS m L p g -> wmono psegsS m m' -> (forall a, p <= a < p + 248 -> m' (wa a) = m (wa a)) ->
    gz_whinv psegsS m' L p g.
  Proof using.
    intros m m' L p g [Hw H136] WM HA. split; [exact Hw|]. intros Hs.
    destruct (H136 Hs) as (b & s & k & Hin & Hk & C). exists b, s, k. split; [exact Hin|]. split; [exact Hk|].
    apply (rw_cells_agree psegsS m m' _ _ C WM). intros a Ha. apply HA. cbn [cells_size csize c8] in Ha. lia.
  Qed.

  Lemma tl_whandle_agree : forall (m m' : mem) (d : DS) LBL p g,
    gz_whandle psegsS bmapS gz_defrep gz_infrep m d LBL p g -> wmono psegsS m m' ->
    (forall a, gzfp (Lof d LBL) p g a -> m' (wa a) = m (wa a)) ->
    gz_whandle psegsS bmapS gz_defrep gz_infrep m' d LBL p g.
  Proof using FDH FIH.
    intros m m' d LBL p g (Hm & Hr & Hh & Hw & Hi) WM HA.
    split; [exact Hm|].
    split; [exact (gzrep_agree psegsS gz_defrep gz_infrep m m' _ _ p g FDH FIH Hr WM (fun _ _ => eq_refl) HA)|].
    split; [exact Hh|]. split; [|exact Hi].
    apply (tl_whinv_agree m m' _ p g Hw WM). intros a Ha. apply HA. left. exact Ha.
  Qed.

  

  Lemma vac_callee_pre : forall (D TICKS D' TICKS' : Z) (m m2 : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra ra' sp sp' tp : word) (fc : bv 32) (lo B A n : Z) (kb : block),
    48 + D' <= D -> 48 <= D -> TICKS' <= TICKS ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp' = bv_unsigned sp - 48 -> bv_unsigned ra' mod 2 = 0 ->
    In kb (LB ++ LBL) -> blk_addr kb <= A -> A + n <= blk_addr kb + blk_size kb ->
    (forall x : word, ~ (bv_unsigned sp - 48 <= bv_unsigned x < bv_unsigned sp) -> ~ (A <= bv_unsigned x < A + n) ->
       m2 x = m x) ->
    Frame.wmono psegsS m m2 -> mem_inv psegsS m2 -> stk psegsS m2 lo (bv_unsigned sp - 48) ->
    cpre D' TICKS' m2 st d LB LBL ra' sp' tp fc lo B.
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC TLC RHT.
    intros D TICKS D' TICKS' m m2 st d LB LBL ra ra' sp sp' tp fc lo B A n kb HDD HD48 HTT Hpre Hsp' Hra' Hkb HA HAn U
      WM MI2 ST2.
    destruct Hpre as (Hdpre & Hxpre).
    destruct Hdpre as (HR & HL & HND & HAUX & HSPB & HSYSP & HERRP & HSCH & HATOP & HBRK).
    destruct HSYSP as (HSYS & HSTK & HLOD & HMI & HSAP & HTP).
    destruct HERRP as (HERR & HEAP1 & HEAP2).
    destruct Hxpre as (HTPE & HSP16 & HRA2 & HFRM & HB47 & HPRL & HLOC & HSCHB & HAN0 & HANT & HCFG & HIDS).
    pose proof (bv_unsigned_in_range _ sp) as HSPR. unfold bv_modulus in HSPR. change (2 ^ Z.of_N 64) with (2 ^ 64) in HSPR.
    pose proof (RHB st (LB ++ LBL) m kb HR Hkb) as (HK0 & HK1 & HK2).
    assert (UB : forall x : word, bv_unsigned x < ATOP -> ~ GzCallP.gz_in_blks (LB ++ LBL) (bv_unsigned x) -> m2 x = m x).
    { intros x Hx Hb. apply U; [lia|]. intros Hin. apply Hb. exists kb. split; [exact Hkb| lia]. }
    assert (MX : DrvAgree.magree psegsS (fun a => GzCallP.gz_xsys SYS_B sched_fp tp a) m m2).
    { intros a Ha Hx. split; [| apply WM].
      apply U; rewrite wa_unsigned by lia.
      - destruct Hx as [Hx|[Hx|Hx]]; [lia | lia | pose proof (SCB a Hx); lia].
      - intros Hin. subst tp. apply (APX st (LB ++ LBL) m a HR); [| exact Hx].
        exists kb. split; [exact Hkb| lia]. }
    split.
    - split; [exact (RHH st (LB ++ LBL) m m2 HR WM UB)|].
      split; [exact HL|]. split; [exact HND|].
      split.
      { apply (RXH st (LB ++ LBL) m m2 B HAUX HR WM).
        intros x [[Hx Hb]|Hx]; [exact (UB x Hx Hb)| apply U; lia]. }
      split; [lia|].
      split.
      { split.
        { apply (SysCellsP.sys_cells_magree psegsS SYS_B _ m m2 _ MX); [| exact HSYS].
          intros a Ha. left. exact Ha. }
        split; [rewrite Hsp'; exact ST2|]. split; [lia|]. split; [exact MI2|]. split; [lia | exact HTP]. }
      split.
      { split; [| split; [lia | exact HEAP2]].
        apply (DrvAgree.rw_cells_magree psegsS _ m m2 _ _ MX HERR). cbn [cells_size csize].
        intros a Ha. right. left. lia. }
      split.
      { apply (SCF m m2 d HSCH WM). intros x Hx. pose proof (SCB _ Hx) as HxB.
        apply U; [lia|]. intros Hin. apply (APX st (LB ++ LBL) m (bv_unsigned x) HR).
        - exists kb. split; [exact Hkb| lia].
        - right. right. exact Hx. }
      split; [exact HATOP | exact HBRK].
    - split; [exact HTPE|]. split; [rewrite Hsp'; lia|].
      split; [exact Hra'|]. split; [exact HFRM|]. split; [exact HB47|].
      split; [exact (PRH st (LB ++ LBL) m m2 HPRL HR WM UB)|].
      split.
      { destruct HLOC as (H48 & L & c & HL1 & HL2 & HROM). split; [exact H48|].
        assert (RP : rpresS (LB ++ LBL) (bv_unsigned sp) (fun a => A <= a < A + n) m m2).
        { apply (RPX (LB ++ LBL) lo (bv_unsigned sp) _ m m2 HATOP); [| exact WM |].
          - intros k Hk. exact (proj2 (proj2 (RHB st (LB ++ LBL) m k HR Hk))).
          - intros x Hx Hn. apply U; [lia | exact Hn]. }
        pose proof HL2 as [HL2w (HL2a & HL2b & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL2w) in HL2b.
        cbn [cells_size csize] in HL2b.
        pose proof HL1 as [HL1w (HT0 & HT1 & _)].
        rewrite (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Cells.cells_bytes_length _ HL1w) in HT1.
        cbn [cells_size csize] in HT1.
        destruct (GzDpostSeqP.gzpn_ro_c8_rom psegsS m2 (bv_unsigned L + 40) ltac:(lia) ltac:(lia) HROM) as (c' & HC').
        exists L, c'. split; [| split; [exact HC' | exact HROM]].
        apply (GzDpostSeqP.gzpn_ro_cells_agree psegsS m m2 _ _ HL1). cbn [cells_size csize]. intros i Hi.
        assert (Hti : 0 <= Z.of_nat i < 8) by lia.
        destruct (TLC (LB ++ LBL) (bv_unsigned sp) (Z.of_nat i) Hti) as (HCL & HNX).
        subst tp.
        assert (NX : ~ (A <= bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i < A + n)).
        { intros Hin.
          apply (RHT st (LB ++ LBL) m (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) HR);
            [exists kb; split; [exact Hkb | lia] | lia]. }
        destruct (RPC (LB ++ LBL) (bv_unsigned sp) _ m m2
                    (bv_unsigned (Z_to_bv 64 RATPS) - 48 + Z.of_nat i) RP ltac:(lia) HCL NX) as [E _].
        exact E. }
      split; [exact HSCHB|]. split; [exact HAN0|]. split; [lia|]. split; [exact HCFG | exact HIDS].
  Qed.

   
  Lemma tl_magree_of_rpres : forall LB sp X m m', rpresS LB sp X m m' ->
    DrvAgree.magree psegsS (fun a => rclientS LB sp a /\ ~ X a) m m'.
  Proof using RPC. intros LB sp X m m' RP a Ha [Hc Hx]. exact (RPC LB sp X m m' a RP Ha Hc Hx). Qed.

   
  Lemma keep_frameP : forall (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem) (st2 : PState)
      (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B S : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> bv_unsigned sp' = S ->
    (forall a, S <= a < S + Z.of_nat (cells_size cs) -> ~ X a /\ ~ GzCallP.gz_xsys SYS_B sched_fp tp a) ->
    rw_cells psegsS m1 S cs -> rw_cells psegsS m2 S cs.
  Proof using RCA RPC.
    intros LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B S cs ((_ & _ & _ & _ & _ & RP & _) & _) HS HX C.
    apply (DrvAgree.rw_cells_magree psegsS _ m1 m2 S cs (tl_magree_of_rpres _ _ _ _ _ RP) C).
    intros a Ha. rewrite HS. split; [apply RCA; lia|].
    intros [H|H]; [exact (proj1 (HX a Ha) H)| exact (proj2 (HX a Ha) H)].
  Qed.

   
  Lemma frame_not_xsys : forall (D TICKS fk : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp tp : word) (fc : bv 32) (lo B : Z), fk <= D ->
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    forall a, bv_unsigned sp - fk <= a < bv_unsigned sp -> ~ GzCallP.gz_xsys SYS_B sched_fp tp a.
  Proof using SCB.
    intros D TICKS fk m st d LB LBL ra sp tp fc lo B HD
      ((_ & _ & _ & _ & _ & (_ & ST & LOD & _ & SAP & _) & (_ & EAP & _) & _ & HATOP & _) & _) a Ha.
    pose proof (@ATOP_lo rc) as HA0. unfold GzCallP.gz_xsys, TrampSysStmt.PLAN_TAB, TrampSysStmt.SYS_END in *.
    intros [H|[H|H]]; [lia| lia|]. pose proof (SCB _ H). lia.
  Qed.

  

  Lemma cpre_alloc : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z),
    cpre D TICKS m st d LB LBL ra sp tp fc lo B -> 0 <= DState.d_alloc_n d /\ DState.d_alloc_n d + TICKS < 2^31.
  Proof using.
    intros D TICKS m st d LB LBL ra sp tp fc lo B (_ & (_ & _ & _ & _ & _ & _ & _ & _ & HAN & HAT & _)).
    exact (conj HAN HAT).
  Qed.

  Lemma cpre_blocks : forall (D TICKS : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block) (ra sp tp : word)
      (fc : bv 32) (lo B : Z),
    cpre D TICKS m st d LB LBL ra sp tp fc lo B ->
    lbl_relS (DState.d_blocks d) LBL /\ List.NoDup (map fst (DState.d_blocks d))
    /\ Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d).
  Proof using.
    intros D TICKS m st d LB LBL ra sp tp fc lo B ((_ & HL & HND & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (HLT & _))).
    exact (conj HL (conj HND HLT)).
  Qed.

   
  Lemma in_heap_lbl : forall bl LB LBL g,
    GzStateP.gz_in_heap (bmapS bl LBL) g (LB ++ LBL) -> GzStateP.gz_in_heap (bmapS bl LBL) g LBL.
  Proof using BMI.
    intros bl LB LBL g (ND & IN & ID). split; [exact ND|]. split; [| exact ID].
    intros b Hb. destruct (IN b Hb) as (k & Lk & _). exists k. split; [exact Lk| exact (BMI bl LBL b k Lk)].
  Qed.

   
  Hypothesis RTR : GzDpostSeqP.GZ_RPRES_TRANS rpresS.
  Hypothesis RWK : GzDpostSeqP.GZ_RPRES_WEAKEN rpresS.
  Hypothesis RLS : GzDpostSeqP.GZ_RPRES_LIST rpresS.
  Hypothesis RRS : GzRpresFreshP.GZ_RPRES_RESTRICT rpresS rclientS.
  Hypothesis RCB : GzCstoreP.GZ_RCLIENT_BLK rclientS.
  Hypothesis BMK : GzCallP.GZ_BMAP_KEEP lbl_relS bmapS.
  Hypothesis RND : GzBmapLawsP.GZ_RHEAP_NODUP RHEAP.

  

  Lemma tl_close : forall (sp tp : word) (LB LBL LBL2 LBLf : list block) (lo B p : Z) (m m2 mf : mem) (st2 stf : PState)
      (d d2 df : DS) (fc2 fcf : bv 32) (g g2 gf : gzst) (Xt : Z -> Prop),
    cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) lo m st2 d2 m2 LBL2 fc2 B ->
    gz_bkeep d d2 LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) ->
    gz_lkeep bmapS d d2 LBL LBL2 ->
    (forall a, gzfp (Lof d2 LBL2) p g2 a -> gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    DState.d_alloc_n d <= DState.d_alloc_n d2 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d) (DState.d_blocks d) -> lbl_relS (DState.d_blocks d) LBL ->
    cpost sp tp LB LBL2 Xt lo m2 stf df mf LBLf fcf B ->
    gz_bkeep d2 df LBL2 Xt -> gz_lkeep bmapS d2 df LBL2 LBLf -> GzKeepSeqP.gz_oldkeep d2 df ->
    (forall a, Xt a -> gzfp (Lof d2 LBL2) p g2 a \/ gzfp (Lof d LBL) p g a \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a) ->
    cpost sp tp LB LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof df LBLf) p gf a) lo m stf df mf LBLf fcf B
    /\ gz_bkeep d df LBL (fun a => gzfp (Lof d LBL) p g a \/ gzfp (Lof df LBLf) p gf a)
    /\ gz_lkeep bmapS d df LBL LBLf.
  Proof using RTR RWK RLS RRS RCB BMK RND.
    intros sp tp LB LBL LBL2 LBLf lo B p m m2 mf st2 stf d d2 df fc2 fcf g g2 gf Xt CP2 BK2 LK2 ED2 AL2 IDS LR CPt BKt
      LKt OKt XT.
    pose proof CP2 as (DP2 & _ & _ & _). pose proof CPt as (DPt & XPt & NDt & IDSt).
    pose proof DP2 as (_ & _ & _ & HR2 & LR2 & _ & _ & _ & _ & KP2).
    assert (CL : forall a, ((gzfp (Lof d LBL) p g a \/ gzfp (Lof d2 LBL2) p g2 a) \/ Xt a) ->
                   rclientS (LB ++ LBL) (bv_unsigned sp) a -> gzfp (Lof d LBL) p g a \/ gzfp (Lof df LBLf) p gf a).
    { intros a [[HE | HC] | HT] HCL.
      - left; exact HE.
      - destruct (ED2 a HC) as [HE | HN]; [left; exact HE | contradiction].
      - destruct (XT a HT) as [HC | [HE | HN]]; [| left; exact HE | contradiction].
        destruct (ED2 a HC) as [HE | HN]; [left; exact HE | contradiction]. }
    assert (CLB : forall k a, In k LBL -> blk_addr k <= a < blk_addr k + blk_size k ->
                    rclientS (LB ++ LBL) (bv_unsigned sp) a).
    { intros k a Hk Ha. apply RCB. exists k. split; [apply in_or_app; right; exact Hk | exact Ha]. }
    pose proof (GzDpostSeqP.gz_dpost_trans psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
                  RTR RWK RLS sp tp LB LBL LBL2 LBLf _ Xt lo B m m2 mf st2 stf d2 df DP2 DPt KP2) as DPc.
    split; [| split].
    - split; [| exact (conj XPt (conj NDt IDSt))].
      destruct DPc as (MI & STK & AUX & RH & LRf & RP & SC & EC & SR & KP).
      refine (conj MI (conj STK (conj AUX (conj RH (conj LRf (conj _ (conj SC (conj EC (conj SR _))))))))).
      + apply (RRS (LB ++ LBL) (bv_unsigned sp) _ _ m mf RP).
        intros a [HXa | HS] HC; [left; exact (CL a HXa HC) | right; exact HS].
      + intros k Hk. destruct (KP k Hk) as [Hin | Hall]; [left; exact Hin | right].
        intros a Ha. exact (CL a (Hall a Ha) (CLB k a Hk Ha)).
    - intros x e Lx. destruct (BK2 x e Lx) as [L2 | K2].
      + destruct (BKt x e L2) as [Lf | Kt]; [left; exact Lf | right].
        intros k Hk Hid a Ha. apply (CL a); [| exact (CLB k a Hk Ha)].
        destruct (KP2 k Hk) as [Hk2 | Hall]; [right; exact (Kt k Hk2 Hid a Ha) | left; exact (Hall a Ha)].
      + right. intros k Hk Hid a Ha. exact (CL a (or_introl (K2 k Hk Hid a Ha)) (CLB k a Hk Ha)).
    - intros x e k Ld Lf Mk.
      assert (Xlt : Z.of_N x < DState.d_alloc_n d2).
      { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e Ld) as Hm. rewrite Forall_forall in IDS.
        pose proof (IDS _ Hm) as H. cbn in H. lia. }
      pose proof (OKt x e Xlt Lf) as L2.
      pose proof (LK2 x e k Ld L2 Mk) as Hk2.
      assert (NDI2 : List.NoDup (map blk_id LBL2)).
      { pose proof (RND st2 _ m2 HR2) as NDI. rewrite map_app in NDI. exact (List.NoDup_app_remove_l _ _ NDI). }
      assert (M2 : bmapS (DState.d_blocks d2) LBL2 x = Some k).
      { apply (BMK (DState.d_blocks d) LBL (DState.d_blocks d2) LBL2 x k LR LR2 NDI2 Mk); [| exact Hk2].
        rewrite Ld, L2. reflexivity. }
      exact (LKt x e k L2 Lf M2).
  Qed.

   
  Lemma tl_trans2 : forall (sp tp : word) (LB LBL2 LBL4 LBL6 : list block) (Xa Xb : Z -> Prop) (lo B : Z)
      (m2 m5 m6 : mem) (st4 st6 : PState) (d2 d4 d6 : DS) (fc4 fc6 : bv 32),
    cpost sp tp LB LBL2 Xa lo m2 st4 d4 m5 LBL4 fc4 B -> gz_bkeep d2 d4 LBL2 Xa -> gz_lkeep bmapS d2 d4 LBL2 LBL4 ->
    cpost sp tp LB LBL4 Xb lo m5 st6 d6 m6 LBL6 fc6 B -> gz_bkeep d4 d6 LBL4 Xb -> gz_lkeep bmapS d4 d6 LBL4 LBL6 ->
    GzKeepSeqP.gz_oldkeep d2 d4 -> GzKeepSeqP.gz_oldkeep d4 d6 -> DState.d_alloc_n d2 <= DState.d_alloc_n d4 ->
    Forall (fun x => Z.of_N (fst x) < DState.d_alloc_n d2) (DState.d_blocks d2) -> lbl_relS (DState.d_blocks d2) LBL2 ->
    cpost sp tp LB LBL2 (fun a => Xa a \/ Xb a) lo m2 st6 d6 m6 LBL6 fc6 B
    /\ gz_bkeep d2 d6 LBL2 (fun a => Xa a \/ Xb a) /\ gz_lkeep bmapS d2 d6 LBL2 LBL6 /\ GzKeepSeqP.gz_oldkeep d2 d6.
  Proof using RTR RWK RLS BMK RND.
    intros sp tp LB LBL2 LBL4 LBL6 Xa Xb lo B m2 m5 m6 st4 st6 d2 d4 d6 fc4 fc6 CPa BKa LKa CPb BKb LKb OKa OKb AL IDS LR.
    pose proof CPa as (DPa & _ & _ & _). pose proof CPb as (DPb & XPb & NDb & IDSb).
    pose proof DPa as (_ & _ & _ & HRa & LRa & _ & _ & _ & _ & KPa).
    split; [| split; [| split]].
    - split; [| exact (conj XPb (conj NDb IDSb))].
      exact (GzDpostSeqP.gz_dpost_trans psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
               RTR RWK RLS sp tp LB LBL2 LBL4 LBL6 Xa Xb lo B m2 m5 m6 st4 st6 d4 d6 DPa DPb KPa).
    - intros x e Lx. destruct (BKa x e Lx) as [L4 | Ka].
      + destruct (BKb x e L4) as [L6 | Kb]; [left; exact L6 | right].
        intros k Hk Hid a Ha. destruct (KPa k Hk) as [Hk4 | Hall].
        * right. exact (Kb k Hk4 Hid a Ha).
        * left. exact (Hall a Ha).
      + right. intros k Hk Hid a Ha. left. exact (Ka k Hk Hid a Ha).
    - intros x e k L2 L6 M2.
      assert (Xlt : Z.of_N x < DState.d_alloc_n d4).
      { pose proof (GzKeepSeqP.lookup_some_mem_k _ x e L2) as Hm. rewrite Forall_forall in IDS.
        pose proof (IDS _ Hm) as H. cbn in H. lia. }
      pose proof (OKb x e Xlt L6) as L4.
      pose proof (LKa x e k L2 L4 M2) as Hk4.
      assert (NDI4 : List.NoDup (map blk_id LBL4)).
      { pose proof (RND st4 _ m5 HRa) as NDI. rewrite map_app in NDI. exact (List.NoDup_app_remove_l _ _ NDI). }
      assert (M4 : bmapS (DState.d_blocks d4) LBL4 x = Some k).
      { apply (BMK (DState.d_blocks d2) LBL2 (DState.d_blocks d4) LBL4 x k LR LRa NDI4 M2); [| exact Hk4].
        rewrite L2, L4. reflexivity. }
      exact (LKb x e k L4 L6 M4).
    - intros x e Hx L6.
      assert (Xlt : Z.of_N x < DState.d_alloc_n d4) by lia.
      exact (OKa x e Hx (OKb x e Xlt L6)).
  Qed.

   
  Lemma tl_ahandle : forall (m : mem) (d : DS) LBL p g,
    gz_whandle psegsS bmapS gz_defrep gz_infrep m d LBL p g -> gz_ahandle psegsS bmapS gz_defrep gz_infrep gz_rhinv m d LBL p g.
  Proof using.
    intros m d LBL p g (Hm & Hr & Hh & Hw & Hi). split; [| exact Hi].
    split; [exact Hr|]. split.
    - intros E. rewrite Hm in E. unfold GZ_WRITE, GZ_READ in E. discriminate E.
    - intros _. exact (conj Hh Hw).
  Qed.

  

  Hypothesis PRR : GzCallP.GZ_PRELRO_RPRES SYS_B RHEAP rpresS sched_fp RATPS prelro0S.
  Hypothesis RPB : GzCallP.GZ_RPRES_BLK psegsS rpresS.
  Hypothesis NRO : GzMsgRoKitP.RHEAP_NOT_RO psegsS RHEAP.
  Hypothesis RCF : GzRpresFreshP.GZ_RCLIENT_FRESH RHEAP rclientS.
  Hypothesis FPK : forall (st' : PState) (d d' : DS) (LB LBL LBL' : list block) (m' : mem) (p : Z) (gc g2 : gzst)
                     (X : Z -> Prop),
    RHEAP st' (LB ++ LBL') m' ->
    lbl_relS (DState.d_blocks d) LBL -> List.NoDup (map fst (DState.d_blocks d)) ->
    lbl_relS (DState.d_blocks d') LBL' -> List.NoDup (map fst (DState.d_blocks d')) ->
    (forall k, In k LBL -> In k LBL' \/ (forall a, blk_addr k <= a < blk_addr k + blk_size k -> X a)) ->
    gz_bkeep d d' LBL X ->
    gz_ids_ok (DState.d_blocks d) (DState.d_alloc_n d) ->
    gz_self g2 = gz_self gc ->
    (forall b, In b (gz_blks g2) -> In b (gz_blks gc) \/ DState.d_alloc_n d <= Z.of_N b) ->
    forall a, gzfp (Lof d' LBL') p g2 a -> gzfp (Lof d LBL) p gc a \/ X a \/ ~ gz_in_blks (LB ++ LBL) a.

   
  Lemma keep_blkP : forall (st : PState) (LB LBL : list block) (sp' tp : word) (X : Z -> Prop) (lo : Z) (m1 : mem)
      (st2 : PState) (d2 : DS) (m2 : mem) (LBL2 : list block) (fc2 : bv 32) (B A : Z) (cs : list cell),
    cpost sp' tp LB LBL X lo m1 st2 d2 m2 LBL2 fc2 B -> RHEAP st (LB ++ LBL) m1 -> tp = Z_to_bv 64 RATPS ->
    (forall a, A <= a < A + Z.of_nat (cells_size cs) -> GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) ->
    rw_cells psegsS m1 A cs -> rw_cells psegsS m2 A cs.
  Proof using APX RPB.
    intros st LB LBL sp' tp X lo m1 st2 d2 m2 LBL2 fc2 B A cs ((_ & _ & _ & _ & _ & RP & _) & _) RH HTP HX C.
    apply (DrvAgree.rw_cells_magree psegsS (fun a => GzCallP.gz_in_blks (LB ++ LBL) a /\ ~ X a) m1 m2 A cs); [| exact C| exact HX].
    intros a Ha [Hb Hx]. apply (RPB _ _ _ m1 m2 a RP Ha Hb).
    intros [H|H]; [exact (Hx H)|]. subst tp. exact (APX st _ m1 a RH Hb H).
  Qed.

   
  Hypothesis HGERR : @GzOpenS.gz_error_spec_s_stmtD rc psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp rauxv_okS
    str_out RATPS prelro0S rclientS AddrPS.f_gz_error bmapS gz_defrep gz_infrep GZERROR_STACK_S.
  Hypothesis HVAC : @GzVacateS.gz_vacate_stmtP rc psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS
                      RATPS prelro0S gz_defrep gz_infrep.

  

  Theorem gz_error_call_seg_next : forall {Bt : Type} (k : gzst -> GH -> ZIface.SM ZHooksS.zgS Bt)
      (err : Z) (msg : option (list Z)) (n2 j2 : Z) (own2 : gzst -> list N) (R2 : gzst -> Bt -> list N -> Prop)
      (fk : Z) (m : mem) (st : PState) (d : DS) (LB LBL : list block)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (lo B q p : Z) (g : gzst) (cs : list cell)
      (Q : Bt * DS -> PState -> machine_state -> Prop),
    cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m st d LB LBL ra sp tp fc lo B ->
    bv_unsigned sp = q - fk ->
    rw_cells psegsS m (q - fk) cs -> Z.of_nat (cells_size cs) = fk ->
    (forall a, q - fk <= a < q ->
       ~ GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g a /\ ~ GzCallP.gz_xsys SYS_B sched_fp tp a) ->
    bv_unsigned a0 = p -> bv_signed a1 = err -> gz_s32 err ->
    match msg with
    | None => bv_unsigned a2 = 0
    | Some s => GzOpenS.cstr psegsS str_out m (bv_unsigned a2) s /\ 0 < bv_unsigned a2 /\ Z.of_nat (length s) <= 40
                /\ exists slack : list byte, GzOpenS.msg_slack psegsS m (bv_unsigned a2) s slack
                     /\ GzOpenS.kept_ro psegsS SYS_B sched_fp rclientS (LB ++ LBL) sp tp (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ GzOpenS.msg_avoids_x (bmapS (DState.d_blocks d) LBL) p g (bv_unsigned a2)
                          (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
                     /\ bv_unsigned a2 + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2^47
    end ->
    GzPathS.gz_path_ok g ->
    GzStateP.gzrep psegsS gz_defrep gz_infrep m (bmapS (DState.d_blocks d) LBL) p g ->
    GzStateP.gz_in_heap (bmapS (DState.d_blocks d) LBL) g (LB ++ LBL) ->
    GzReadRun.gz_msgok g -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
    (forall g1 kept, (Permutation (gz_blks g1) kept /\ exists alloc, g1 = gz_error_m g err msg alloc) ->
       GzRunFacts.gz_runL n2 j2 ZHooksD.G0 (k g1) (own2 g1) (R2 g1)) ->
    (forall g1, GzRunFacts.gz_lfr ZHooksD.G0 (k g1)) ->
    (forall (g1 : gzst) (d1 : DS) (st1 : PState) (m1 : mem) (LBL1 : list block) (F1 : bvmap 5 word) (fc1 : bv 32)
            (t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' : word),
       (exists alloc, g1 = gz_error_m g err msg alloc) ->
       (forall r, bv_unsigned r <> 10 ->
          LinuxProcessSemantics.Riscv.Sem.reg_get F1 r = LinuxProcessSemantics.Riscv.Sem.reg_get F r) ->
       cpost sp tp LB LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) lo m st1 d1 m1 LBL1 fc1 B ->
       GzCallP.gz_bkeep d d1 LBL (GzOpenS.gz_error_x (bmapS (DState.d_blocks d) LBL) p g) ->
       GzCallP.gz_lkeep bmapS d d1 LBL LBL1 ->
       GzOpenS.gz_error_lookup_keep g d d1 ->
       GzStateP.gzrep psegsS gz_defrep gz_infrep m1 (bmapS (DState.d_blocks d1) LBL1) p g1 ->
       GzStateP.gz_in_heap (bmapS (DState.d_blocks d1) LBL1) g1 LBL1 ->
       rw_cells psegsS m1 (q - fk) cs ->
       DState.d_sched32 d1 = DState.d_sched32 d -> DState.d_cfg d1 = DState.d_cfg d ->
       DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS ->
       DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d) ->
       (-2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31) ->
       GzKeepSeqP.gz_oldkeep d d1 ->
       (forall b, In b (gz_blks g1) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b) ->
       implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (k g1) d1) st1 Q
         (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
                  t3' t4' t5' t6')
             F1 (ret_pc ra) fc1 None m1 (seg_rom psegsS))) ->
    implM psegsS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0
                    (fun hk => ZIface.sbind (GzErrorS.gz_error_h hk g err msg) (fun g1 => k g1 hk)) d) st Q
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AddrPS.f_gz_error) fc None m (seg_rom psegsS)).
  Proof using BMI LOOKUP RCA RPC HGERR.
    intros Bt k err msg n2 j2 own2 R2 fk m st d LB LBL ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
           s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc lo B q p g cs Q
           CPK HSP FR FRS HFX Ha0 Ha1 Herr HMSG HPO REP IH MOK SW RL2 LF2 CONT.
    assert (HREQ : forall sm, msg = Some sm -> forall b,
                     OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.req_okT (ZHooksD.ZA b (gz_msg_size g sm))).
    { intros sm E b. subst msg. destruct HMSG as (_ & _ & HL & _). exact (gzerr_req_ok g sm HPO HL b). }
    pose proof (GzErrorRun.gz_error_runL ZHooksD.G0 g err msg (gz_blks g) MOK (Permutation_refl _) HREQ) as RL1.
    destruct (RL1 (ZHooksS.gs0 d) SW) as (ar & gr & esr & E1 & L1 & _ & _ & EV1 & T1e & N1 & _ & _ & _ & (PK & alloc & Ear)).
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsS gzst Bt ZHooksD.G0
              (fun hk => GzErrorS.gz_error_h hk g err msg) k d 1 1 n2 j2 (gz_blks g) _ own2 R2 st _ Q _ SW RL1 RL2 LF2).
    - destruct (cpre_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HLR & HND & HLT).
      destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
      eapply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsS gzst ZHooksD.G0
                (fun hk => GzErrorS.gz_error_h hk g err msg) 1 d (gz_blks g) st _ _ ar gr esr E1).
      + cbn [ZHooksS.gs_log ZHooksS.gs0] in L1. rewrite app_nil_r in L1. exact L1.
      + cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1. exact EV1.
      + exact N1.
      + destruct IH as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b Hb. destruct IH as (_ & INg & _). destruct (INg b Hb) as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HLR Lk)).
      + exact HND.
      + exact HLT.
      + exact HAN.
      + unfold GzOpenS.GZERROR_TICKS in HAT. lia.
      + eapply GzLiftSeqP.gzl_implM_leaves;
        [| exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free gzst ZHooksD.G0 _ d ar gr E1)].
      exact (HGERR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
               F fc m st d LB LBL p g err msg lo B Ha0 Ha1 Herr HMSG HPO REP (in_heap_lbl _ _ _ _ IH) CPK).
    - intros a1r d1 st1 ms1 [[HPD (Ea & Esch & Ecfg & Ealloc & Esys & Eerr)] OLDK].
      cbn [fst snd] in Ea, Esch, Ecfg, OLDK. subst a1r.
      assert (ERR : -2^31 <= DslZlibS.zt_errno (DState.d_t d) < 2^31 -> -2^31 <= DslZlibS.zt_errno (DState.d_t d1) < 2^31).
      { intros HE. rewrite Eerr.
        destruct (gzerr_h_errno ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1) as [X|X]; rewrite X;
          cbn [ZHooksS.gs_errno ZHooksS.gs0]; lia. }
      assert (ALC : DState.d_alloc_n d <= DState.d_alloc_n d1 <= DState.d_alloc_n d + GzOpenS.GZERROR_TICKS).
      { destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
        rewrite Ealloc, T1e. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
        unfold GzOpenS.GZERROR_TICKS in *.
        rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by lia. lia. }
      assert (SYS : DslZlibS.zt_sys (DState.d_t d1) = DslZlibS.zt_sys (DState.d_t d)).
      { rewrite Esys. exact (gzerr_h_sys ZHooksD.G0 g err msg (ZHooksS.gs0 d) ar gr E1). }
      assert (FRESH : forall b, In b (gz_blks ar) -> In b (gz_blks g) \/ DState.d_alloc_n d <= Z.of_N b).
      { intros b Hb. destruct (cpre_alloc _ _ _ _ _ _ _ _ _ _ _ _ _ CPK) as (HAN & HAT).
        cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1.
        apply (gzerr_kept_fresh esr (DState.d_alloc_n d) (gz_blks g) b HAN);
          [unfold GzOpenS.GZERROR_TICKS in HAT; lia| exact EV1|].
        exact (Permutation_in _ PK Hb). }
      destruct HPD as (F1 & fc1 & FRG & HPOST & HLK).
      destruct HPOST as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1
                         & LBL1 & EMS & CP & BK & LK & REP1 & IH1).
      subst ms1. cbn [snd] in HLK.
      assert (FR1 : rw_cells psegsS m1 (q - fk) cs).
      { apply (keep_frameP LB LBL sp tp _ lo m st1 d1 m1 LBL1 fc1 B (q - fk) cs CP HSP); [| exact FR].
        intros a Ha. rewrite FRS in Ha. apply HFX. lia. }
      exact (CONT ar d1 st1 m1 LBL1 F1 fc1 t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6'
               (ex_intro _ alloc Ear) FRG CP BK LK HLK REP1 IH1 FR1 Esch Ecfg ALC SYS ERR OLDK FRESH).
  Qed.

  Theorem gzv_tail_ok : gzv_tail_stmt SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS str_out RATPS prelro0S
                          rclientS gz_defrep gz_infrep gz_rhinv GZERROR_STACK_S.
  Proof using RHB SCF SCB RHH RXH PRH APX RPX RPC RCA TLC RHT BMI LOOKUP FDH FIH RTR RWK RLS RRS RCB BMK RND PRR RPB NRO RCF
    FPK HGERR HVAC.
    unfold gzv_tail_stmt.
    intros ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 fc m st d LB LBL p g lo B A VA fmt slots args ps r
      canary rax' v0 v1 v2 e0 e1 e2 e3 e4 e5 e6 e7 x1 x2 x3 x4 v3 v4 v5 v6 F2 fc2 m2 st2 d2 LBL2 g2 PRE MID He0 R0 RS QB.
    unfold gzv_pre in PRE.
    destruct PRE as (Ha0 & Hp & _ & _ & AH & CPRE0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                     & SOUT).
    unfold gzv_mid in MID. cbv zeta in MID.
    destruct MID as (FR & STK2 & WH2 & SZ2 & CP2 & BK2 & LK2 & SCH2 & CFG2 & CPRE2 & _ & _ & _ & _ & PB2 & ED2 & AL2).
    destruct QB as (q & NX2 & Q0 & QS & QW & INB).
    pose proof WH2 as WH2'. destruct WH2' as (MD2 & REP2 & HV2 & WI2 & IH2).
    destruct REP2 as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2
                      & Hself & Hc & LP1 & LP2 & LZ1 & LZ2 & Hrg & Hrest & Hbf & Hmd & Hap).
    pose proof CPRE2 as CPR.
    destruct CPR as ((HR2 & HL2 & HND2 & HAUX2 & HSPB2 & (HSYS2 & HSTK2 & HLOD2 & HMI2 & HSAP2 & HTP2) & HERRP2 & HSCH2
                      & HATOP2 & HBRK2)
                     & (HTPE2 & HSP16 & HRA2 & HFRM2 & HB472 & HPRL2 & HLOC2 & HSCHB2 & HAN02 & HANT2 & HCFG2 & HIDS2)).
     
    assert (HPB : 0 < p /\ p + 248 <= ATOP).
    { destruct Hself as (ks & Hks & HA & HN).
      destruct (RHB st2 (LB ++ LBL2) m2 ks HR2 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks)))) as (A0 & A1 & A2).
      lia. }
    pose proof (@ATOP_hi rc) as HAT.
    unfold ATOP_MAX in HAT.
     
    assert (W2 : 2 * gz_want g2 <= 8388640).
    { destruct WI2 as (W & _). destruct (GzWriteRun.gz_wokw_wokwc g2 W) as [(_ & _ & W2 & _) _]. exact W2. }
    assert (AV : 0 <= gz_avail_in g2 < 2^32) by (destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                                                               & _ & _ & _ & _ & HA & _); exact HA).
     
    assert (LW : 0 <= gz_skip g2 /\ 0 <= gz_pos g2 + gz_have g2).
    { destruct Hrg as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (HLo & _)).
      exact HLo. }
    unfold GZ_OFF_MAX in PB2.
    destruct (tl_cells_ni m2 _ p g2 pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2 gz_defrep gz_infrep Hc WI2
                SZ2 Hrest) as (ni' & Hc' & NI').
    change (fun hk : GH => gzv_tail hk g2 r)
      with (fun hk : GH => ZIface.sbind (vacate_x hk (tl_adv g2 r)) (fun pr => tl_k r pr hk)).
    lazymatch goal with
    | |- implM _ ?c ?s ?Q ?ms =>
        apply (implM_evt psegsS c s Q (fun ms1 => implM psegsS c s Q ms1) ms); [| intros ms1 H1; exact H1]
    end.
    unfold gzv_ms.
    apply (GzVprintfWalkP.gzv_tail_to_vacate_machine rax' (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp v0 v1 v2 a0 x1 e0 e1 e2
             e3 e4 e5 e6 e7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 F2 fc2 m2 p g2 pa ma ia oa nx st0 jk hw ef rs fn
             ni' no ao pad1 pad2 zr1 zr2 r);
      [exact Ha0 | exact (proj1 HPB) | clear - HPB HAT; lia | exact Hc' | exact LP1 | exact LP2 | exact LZ1 | exact LZ2
      | exact He0 | exact R0 | exact (proj1 AV) | clear - QS QW Q0 RS W2 AV; lia | clear - LW HV2; lia
      | clear - PB2 LW HV2 R0; lia | exact NI' | exact HMI2 | ].
    intros a1' a2' s1' m3 Hs1' MU3 WM3 MI3 Hc3.
     
    rewrite (tl_adv_plain g2 r) by (clear - QS QW Q0 RS W2 AV PB2 LW HV2 R0; lia).
    set (g' := gz_set_pos (gz_pos g2 + r) (gz_set_avail_in (gz_avail_in g2 + r) g2)) in *.
    assert (W2c : GzWriteRun.gz_wokwc g2) by (destruct WI2 as (W & _); exact (GzWriteRun.gz_wokw_wokwc g2 W)).
    assert (Wc' : GzWriteRun.gz_wokwc g')
      by exact (TVW.vw_wokwc_setavail g2 q (gz_avail_in g2 + r) (gz_pos g2 + r) W2c SZ2 NX2 Q0 ltac:(lia) ltac:(lia)).
    assert (SZ' : gz_size g' <> 0) by exact SZ2.
    assert (NUL' : forall a, gz_next_in g' = GpAt a -> a = 0 /\ gz_avail_in g' = 0).
    { intros a E. change (gz_next_in g') with (gz_next_in g2) in E. rewrite NX2 in E. discriminate E. }
    assert (SW2 : SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d2)))
      by exact (SysCellsP.sys_cells_wf psegsS SYS_B m2 _ HSYS2).
    pose proof (TVW.vw_vacate_runL OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCompRunCPf.gz_comp_run_bufs_c
                  g' Wc' SZ' NUL') as RL1.
    destruct (RL1 (ZHooksS.gs0 d2) SW2) as (ar & gr & esr & E1 & L1 & _ & _ & EV1 & T1e & N1 & _ & _ & SWr & HRr).
    set (VPOST := GzVacateS.gz_vacate_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp
                    rauxv_okS gz_defrep gz_infrep (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) (Z_to_bv 64 (bv_unsigned sp - 48))
                    gp tp a0 s1' x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 LB LBL2 lo B p m3 g' d2).
    set (LV := fun (r0 : Z * gzst) (d' : DS) => r0 = ar /\ DState.d_sched32 d' = DState.d_sched32 d2
                 /\ DState.d_cfg d' = DState.d_cfg d2 /\ DState.d_alloc_n d' = ZHooksS.gs_tick gr
                 /\ DslZlibS.zt_sys (DState.d_t d') = ZHooksS.gs_sys gr
                 /\ DslZlibS.zt_errno (DState.d_t d') = ZHooksS.gs_errno gr).
    eapply (GzLiftSeqP.gzl_seq raw_malloc raw_free psegsS (Z * gzst) (Z * gzst) ZHooksD.G0 (fun hk => vacate_x hk g')
              (tl_k r) d2 1 1 1 1 (gz_blks g') (TVW.vw_post g') (fun a => gz_blks (snd a)) (fun _ _ _ => True) st2
              (fun res s' ms' => (VPOST res s' ms' /\ LV (fst res) (snd res)) /\ GzKeepSeqP.gz_oldkeep d2 (snd res)) _ _
              SW2 RL1).
    - intros [v g3] kept H. apply (tl_k_runL g' r v g3 kept H SZ' R0); cbn [g' gz_set_pos gz_set_avail_in gz_size gz_avail_in]; lia.
    - intros a. exact (tl_k_lfr r a).
    -  
      pose proof HIDS2 as (HLT2 & HNDI2).
      assert (T1v : T1 = 9) by reflexivity.
      assert (TVv : GzVacateS.GZVACATE_TICKS_S = 8) by reflexivity.
      apply (GzKeepSeqP.zliftS_oldkeep_core raw_malloc raw_free psegsS (Z * gzst) ZHooksD.G0
               (fun hk => vacate_x hk g') 1 d2 (gz_blks g') st2 (fun res s' ms' => VPOST res s' ms' /\ LV (fst res) (snd res))
               _ ar gr esr E1).
      + cbn [ZHooksS.gs_log ZHooksS.gs0] in L1. rewrite app_nil_r in L1. exact L1.
      + cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1. exact EV1.
      + exact N1.
      + destruct IH2 as (NDg & _). apply NoDup_ListNoDup in NDg. exact NDg.
      + intros b Hb. destruct IH2 as (_ & INg & _). destruct (INg b Hb) as (kb & Lk & _).
        exact (GzKeepSeqP.lookup_some_in_k _ _ _ (LOOKUP _ _ _ _ HL2 Lk)).
      + exact HNDI2.
      + exact HLT2.
      + exact HAN02.
      + rewrite T1v in HANT2. lia.
      + apply (GzLiftSeqP.gzl_implM_leaves psegsS (Z * gzst)
                 (GzLiftSeqP.ZH.zliftS raw_malloc raw_free ZHooksD.G0 (fun hk => vacate_x hk g')) d2 st2 VPOST LV);
          [| exact (GzLiftSeqP.gzl_lift_leaves raw_malloc raw_free (Z * gzst) ZHooksD.G0 _ d2 ar gr E1)].
         
        assert (RG' : gz_ranges g').
        { destruct Hrg as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18
                           & H19 & H20 & H21 & H22 & H23).
          unfold gz_ranges. unfold g'.
          cbn [gz_set_pos gz_set_avail_in gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again
               gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out].
          refine (conj H1 (conj _ (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
                   (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj _ (conj H21
                   (conj H22 _)))))))))))))))))))))).
          - unfold gz_s64 in *. clear - PB2 LW HV2 R0. lia.
          - unfold gz_u32 in *. clear - QS QW Q0 RS W2 AV R0. lia.
          - unfold gz_posbound, GZ_OFF_MAX.
            cbn [gz_set_pos gz_set_avail_in gz_have gz_pos gz_skip]. clear - PB2 LW HV2 R0. lia. }
         
        destruct WI2 as (W2w & H136). destruct (H136 SZ2) as (b & s & k & Hin & Hk & C136).
        assert (LENs : Z.of_nat (length s) = 2 * gz_want g2).
        { destruct W2c as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & S1) & _). destruct (S1 SZ2) as (_ & (b0 & bs0 & Hin0 & Hl0 & _) & _).
          rewrite Hin in Hin0. injection Hin0 as <- <-. unfold GzWrite_m.zlen in Hl0. exact Hl0. }
        assert (OUT : forall a, p <= a < p + 248 \/ gz_blks_fp (Lof d2 LBL2) (gz_owned g') a -> 0 <= a < 2^64).
        { intros a [Ha | (b' & k' & _ & Hk' & Ha)]; [lia|].
          destruct (RHB st2 (LB ++ LBL2) m2 k' HR2 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hk')))) as (K0 & K1 & K2).
          lia. }
         
        assert (WHC : gz_whandle_c psegsS bmapS gz_defrep gz_infrep m3 d2 LBL2 p g').
        { split; [exact MD2|]. split.
          - exists pa, ma, ia, oa, nx, st0, jk, hw, ef, rs, fn, ni', no, ao, pad1, pad2, zr1, zr2.
            split; [exact Hself|]. split; [exact Hc3|]. split; [exact LP1|]. split; [exact LP2|]. split; [exact LZ1|].
            split; [exact LZ2|]. split; [exact RG'|]. split.
            + apply (GzStateRebuildP.gzrest_munch_fp psegsS gz_defrep gz_infrep m2 m3 _ p g' pa ma ia oa FDH FIH).
              * apply (tl_gzrest_adv m2 _ p g2 pa ma ia oa q r (gz_pos g2 + r) b s k gz_defrep gz_infrep Hrest SZ2 NX2 Q0
                         ltac:(lia) R0 Hin Hk); [lia | exact (INB b s k Hin Hk)].
              * exact Hap.
              * exact WM3.
              * intros a Ha HnW. pose proof (OUT a Ha) as A64. apply MU3. rewrite wa_unsigned by lia.
                unfold gz_state_w in HnW. cbn [Frame.outside]. split; [lia | split; [lia | exact I]].
            + split; [exact Hbf|]. split; [exact Hmd | exact Hap].
          - split; [exact HV2|]. split; [| exact IH2].
            split; [exact Wc'|]. intros _. exists b, s, k. split; [exact Hin|]. split; [exact Hk|].
            apply (rw_cells_agree psegsS m2 m3 _ _ C136 WM3). intros a Ha. cbn [cells_size csize c8] in Ha. apply MU3.
            rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | split; [lia | exact I]]. }
         
        assert (CPV : cpre GzVacateS.GZVACATE_STACK_S GzVacateS.GZVACATE_TICKS_S m3 st2 d2 LB LBL2
                        (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc2 lo B).
        { destruct Hself as (ks & Hks & HA & HN).
          assert (DV : 0 <= GzVacateS.GZVACATE_STACK_S) by (apply Z.leb_le; vm_compute; reflexivity).
          assert (DP : 48 + GzVacateS.GZVACATE_STACK_S <= STK) by (clear; unfold GzVprintfS.GZVPRINTF_STACK_S; lia).
          pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR.
          change (2 ^ Z.of_N 64) with (2^64) in SPR.
          pose proof (@ATOP_lo rc) as HAL.
          apply (vac_callee_pre STK T1 _ _ m2 m3 st2 d2 LB LBL2 ra
                   (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc2 lo B (p + 16) 132 ks).
          - exact DP.
          - clear - DP DV. lia.
          - rewrite TVv, T1v. lia.
          - exact CPRE2.
          - rewrite unsigned_lit; [reflexivity | lia].
          - apply Z.eqb_eq. vm_compute. reflexivity.
          - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hks))).
          - lia.
          - lia.
          - intros x _ Hx. apply MU3. cbn [Frame.outside]. split; [lia | split; [lia | exact I]].
          - exact WM3.
          - exact MI3.
          - apply (tl_stk_agree m2 m3 lo (bv_unsigned sp - 48) STK2 WM3). intros a Ha. apply MU3.
            rewrite wa_unsigned by lia. cbn [Frame.outside]. split; [lia | split; [lia | exact I]]. }
        exact (HVAC (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp v0 v1 v2 a0 s1' a0 a1'
                 a2' e3 e4 e5 e6 e7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6 F2 fc2 m3 st2 d2 LB LBL2 p g' lo B Ha0
                 WHC SZ' NUL' CPV).
    -  
      intros [v g4] d4 st4 ms4 ((VP & LV4) & OK4).
      cbn [fst snd] in LV4. destruct LV4 as (Ear & Esch4 & Ecfg4 & Ealloc4 & Esys4 & Eerr4).
      rewrite <- Ear in HRr.
      pose proof HRr as (P4 & W4c & SF4 & AV4 & V01 & V0 & V1 & SZ4 & E4 & PO4 & SK4 & HV4').
      cbn [fst snd] in P4, W4c, SF4, AV4, V01, V0, V1, SZ4, E4, PO4, SK4, HV4'.
      unfold VPOST, GzVacateS.gz_vacate_post, gz_w_post in VP.
      destruct VP as (t0' & t1' & t2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & t3' & t4' & t5' & t6' & F4 & fc4 & m4 & LBL4
                      & EMS4 & CP4 & BK4 & LK4 & (WHC4 & BUFK4 & AVLE4 & WH4V0 & V1H)).
      subst ms4.
       
      assert (T1v : T1 = 9) by reflexivity.
      assert (SPB : bv_unsigned sp <= 2^47) by (clear - HSPB2 HB472; lia).
      assert (DV0 : 0 <= GzVacateS.GZVACATE_STACK_S) by (apply Z.leb_le; vm_compute; reflexivity).
      assert (D48 : 48 <= STK) by (unfold GzVprintfS.GZVPRINTF_STACK_S; clear - DV0; lia).
      assert (LO48 : 0 <= lo /\ lo + 48 <= bv_unsigned sp /\ ATOP <= lo).
      { pose proof (@ATOP_lo rc) as HAL. clear - HAL HLOD2 HATOP2 D48. lia. }
      assert (SPR2 : bv_unsigned sp < 2^64).
      { pose proof (bv_unsigned_in_range 64 sp) as R. unfold bv_modulus in R. change (2 ^ Z.of_N 64) with (2^64) in R.
        clear - R. lia. }
      assert (SPR' : 0 <= bv_unsigned sp - 48 < 2^64) by (clear - SPR2 LO48; lia).
      assert (HP47 : p + 248 <= 2^47) by (clear - HPB HAT; lia).
      assert (U0 : bv_unsigned (Z_to_bv 64 0) = 0) by (rewrite unsigned_lit; [reflexivity | clear; lia]).
       
      assert (FR4 : rw_cells psegsS m4 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]).
      { apply (keep_frameP LB LBL2 (Z_to_bv 64 (bv_unsigned sp - 48)) tp _ lo m3 st4 d4 m4 LBL4 fc4 B
                 (bv_unsigned sp - 48) _ CP4).
        - rewrite unsigned_lit; [reflexivity | exact SPR'].
        - intros a Ha. cbn [cells_size csize Nat.add] in Ha. split.
          + intros [Hst | (b' & k' & Hb' & _ & Hk' & Hak)]; [clear - Hst Ha HPB LO48; lia |].
            destruct (RHB st2 (LB ++ LBL2) m2 k' HR2 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hk')))) as (K0 & K1 & K2).
            clear - Hak Ha K2 LO48. lia.
          + exact (frame_not_xsys STK T1 48 m2 st2 d2 LB LBL2 ra sp tp fc2 lo B D48 CPRE2 a ltac:(clear - Ha; lia)).
        - apply (rw_cells_agree psegsS m2 m3 _ _ FR WM3). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
          apply MU3. rewrite wa_unsigned by (clear - Ha SPR' SPR2; lia). cbn [Frame.outside].
          split; [clear - Ha HPB LO48; lia | split; [clear - Ha HPB LO48; lia | exact I]]. }
      pose proof CP4 as ((MI4 & ST4 & _ & HR4 & _) & _).
      pose proof WHC4 as (MD4 & REP4 & HVb4 & (W4w & H136b) & IH4).
      destruct REP4 as (pa4 & ma4 & ia4 & oa4 & nx4 & st4' & jk4 & hw4 & ef4 & rs4 & fn4 & ni4 & no4 & ao4 & pad14 & pad24
                        & zr14 & zr24 & Hself4 & Hc4 & LP14 & LP24 & LZ14 & LZ24 & Hrg4 & Hrest4 & Hbf4 & Hmd4 & Hap4).
      assert (ERA4 : gz_s32 (gz_err g4) /\ gz_s32 (gz_again g4)).
      { destruct Hrg4 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & HA & _ & _ & _ & _ & _ & _ & _ & _ & HE & _). split; [exact HE | exact HA]. }
      unfold tl_k. cbv beta iota.
      assert (ST4' : stk psegsS m4 lo (bv_unsigned sp - 48)) by (rewrite unsigned_lit in ST4 by exact SPR'; exact ST4).
      pose proof CPRE0 as ((_ & LR0 & _) & (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & (IDS0 & _))).
      assert (PSP : p + 248 <= bv_unsigned sp - 48 \/ bv_unsigned sp <= p) by (left; clear - HPB LO48; lia).
      destruct V01 as [Ev | Ev]; subst v.
      +  
        assert (POSTA : forall (res : Z) (a0v a1v : word), a0v = Z_to_bv 64 res -> stk psegsS m4 lo (bv_unsigned sp) ->
                  GzVprintfS.gzv_post psegsS SYS_B RHEAP rpresS lbl_relS bmapS sched_rep sched_fp rauxv_okS gz_defrep
                    gz_infrep gz_rhinv ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 LB LBL lo B p m g d ((res, g4), d4) st4
                    (MS (mkR ra sp gp tp t0' t1' t2' s0 s1 a0v a1v b2 b3 b4 b5 b6 b7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4'
                            t5' t6') F4 (ret_pc ra) fc4 None m4 (seg_rom psegsS))).
        { intros res a0v a1v Ea0 STKf. subst a0v.
          destruct (stk_split psegsS m4 lo (bv_unsigned sp - 48) (bv_unsigned sp) STKf ltac:(clear - LO48; lia))
            as [_ STKfr].
          assert (CPt : cpost sp tp LB LBL2 (fun a => gzfp (Lof d2 LBL2) p g2 a) lo m2 st4 d4 m4 LBL4 fc4 B).
          { apply (GzDpostSeqP.gz_call_post_seq_w psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                     rauxv_okS RATPS prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK STK T1
                     m2 st2 d2 LB LBL2 ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc2 fc4 lo B m3 m4 m4
                     (gzfp (Lof d2 LBL2) p g') _ st4 d4 LBL4 CPRE2).
            - rewrite unsigned_lit by exact SPR'. clear - D48 LO48. lia.
            - intros x _ HnX. apply MU3. cbn [Frame.outside].
              assert (NP : ~ (p <= bv_unsigned x < p + 248)) by (intros H; apply HnX; left; exact H).
              split; [clear - NP; lia | split; [clear - NP; lia | exact I]].
            - exact WM3.
            - exact CP4.
            - intros x _ _. reflexivity.
            - apply wmono_refl.
            - exact MI4.
            - rewrite unsigned_lit by exact SPR'. exact STKfr.
            - intros a H. exact H. }
          destruct (tl_close sp tp LB LBL LBL2 LBL4 lo B p m m2 m4 st2 st4 d d2 d4 fc2 fc4 g g2 g4
                      (fun a => gzfp (Lof d2 LBL2) p g2 a) CP2 BK2 LK2 ED2 AL2 IDS0 LR0 CPt BK4 LK4 OK4
                      (fun a H => or_introl H)) as (CPf & BKf & LKf).
          unfold GzVprintfS.gzv_post.
          exists t0', t1', t2', a1v, b2, b3, b4, b5, b6, b7, t3', t4', t5', t6', F4, fc4, m4, LBL4.
          split; [reflexivity|]. split; [exact CPf|]. split; [exact BKf|]. split; [exact LKf|].
          exact (tl_ahandle m4 d4 LBL4 p g4 (WH4V0 eq_refl)). }
        replace (0 =? 1) with false by reflexivity.
        destruct (negb (gz_err g4 =? ZIface.Z_OK) && (gz_again g4 =? 0)) eqn:EB;
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d4 st4 _ _));
          apply implM_ret;
          (lazymatch goal with
           | |- evt _ ?Q ?ms => apply (evt_cut psegsS (fun ms1 => evt psegsS Q ms1) Q ms); [| intros ms1 H1; exact H1]
           end);
          (apply (GzVprintfWalkP.gzv_after_vacate0_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))
                    (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0' t1' t2' a0 s1' (Z_to_bv 64 0) b1 b2 b3 b4 b5 b6 b7 x2 x3
                    x4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F4 fc4 m4 p g4 pa4 ma4 ia4 oa4 nx4 st4' jk4 hw4 ef4 rs4 fn4
                    ni4 no4 ao4 pad14 pad24 zr14 zr24);
             [exact Ha0 | exact Hp | exact HP47 | exact Hc4 | exact LP14 | exact LP24 | exact LZ14 | exact LZ24
             | exact (proj1 ERA4) | exact (proj2 ERA4) | exact U0 | | ]).
        *  
          intros HR' a0''. exfalso. apply andb_true_iff in EB. destruct EB as [EB1 EB2].
          apply negb_true_iff, Z.eqb_neq in EB1. apply Z.eqb_eq in EB2.
          destruct HR' as [H | H]; [exact (EB1 H) | exact (H EB2)].
        *  
          intros HE0 HA0 a0'' a1'' Ha0'.
          apply (GzVprintfWalkP.gzv_epilogue_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) sp gp tp t0' t1' t2' a0 s1'
                   a0'' a1'' b2 b3 b4 b5 b6 b7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ra s0 s1 s2 s3 s4 F4 fc4 m4 lo);
            [exact FR4 | exact ST4' | exact (proj1 LO48) | exact (proj1 (proj2 LO48)) | exact SPB | exact MI4 |].
          intros STKf. apply (POSTA (gz_err g4) a0'' a1''); [| exact STKf].
          apply bv_eq. rewrite Ha0', unsigned_lit_wrap. reflexivity.
        *  
          intros HR' a1''.
          apply (GzVprintfWalkP.gzv_epilogue_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) sp gp tp t0' t1' t2' a0 s1'
                   s1' a1'' b2 b3 b4 b5 b6 b7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ra s0 s1 s2 s3 s4 F4 fc4 m4 lo);
            [exact FR4 | exact ST4' | exact (proj1 LO48) | exact (proj1 (proj2 LO48)) | exact SPB | exact MI4 |].
          intros STKf. apply (POSTA r s1' a1''); [exact (tl_word_of_unsigned s1' r Hs1') | exact STKf].
        * intros HE0 HA0 a0'' a1'' Ha0'. exfalso. apply andb_false_iff in EB.
          destruct EB as [EB1 | EB2].
          -- apply negb_false_iff, Z.eqb_eq in EB1. exact (HE0 EB1).
          -- apply Z.eqb_neq in EB2. exact (EB2 HA0).
      +  
        destruct (V1H ltac:(discriminate)) as (_ & NX4 & SL4).
        assert (AG' : gz_avail_in g' = gz_avail_in g2 + r) by reflexivity.
        assert (SG' : gz_size g' = gz_size g2) by reflexivity.
        assert (PG' : gz_pos g' = gz_pos g2 + r) by reflexivity.
        assert (KG' : gz_skip g' = gz_skip g2) by reflexivity.
        assert (A4r : 0 < gz_avail_in g4 - r <= gz_avail_in g2 /\ gz_avail_in g4 < 2^31).
        { clear - AVLE4 AG' SZ4 SG' SL4 RS QS Q0 QW W2. lia. }
        assert (P4r : 0 <= gz_pos g4 - r < 2^63 /\ r <= gz_pos g4 /\ gz_pos g4 < 2^63).
        { clear - PO4 PG' LW HV2 PB2 R0. lia. }
        rewrite (tl_undo_plain g4 r) by (clear - A4r P4r R0; lia).
        set (g5 := gz_set_pos (gz_pos g4 - r) (gz_set_avail_in (gz_avail_in g4 - r) g4)).
        replace (1 =? 1) with true by reflexivity.
        assert (U1 : bv_unsigned (Z_to_bv 64 1) = 1) by (rewrite unsigned_lit; [reflexivity | clear; lia]).
        assert (SZ4' : gz_size g4 <> 0) by (clear - SZ4 SG' SZ2; lia).
         
        assert (WW5 : GzWriteRun.gz_wokw g5).
        { assert (W5 : 2 * gz_want g4 <= 8388640) by (destruct W4c as [(_ & _ & W5 & _) _]; exact W5).
          assert (WS5 : gz_size g4 = gz_want g4) by exact (TVW.vw_wokwc_size g4 W4c SZ4').
          apply TVW.vw_wokwc_strict.
          - exact (TVW.vw_wokwc_setavail g4 0 (gz_avail_in g4 - r) _ W4c SZ4' NX4 ltac:(clear; lia)
                     ltac:(clear - A4r; lia) ltac:(clear - A4r SL4 WS5 W5 R0 RS SZ4 SG' QS Q0; lia)).
          - intros _. cbn [g5 gz_set_pos gz_set_avail_in gz_next_in gz_avail_in gz_size]. split.
            + intros a E. rewrite NX4 in E. discriminate E.
            + intros q' E _. rewrite NX4 in E. injection E as <-. clear - A4r SZ4 SG' QS Q0. lia. }
         
        destruct Hself4 as (k4 & Hk4 & HA4 & HN4).
        assert (AFT : forall m5 : mem,
                  munch [(p + 16, p + 24); (p + 144, p + 148)] m4 m5 -> wmono psegsS m4 m5 -> mem_inv psegsS m5 ->
                  rw_cells psegsS m5 p (gz_cells g5 pa4 ma4 ia4 oa4 nx4 st4' jk4 hw4 ef4 rs4 fn4
                                          (gz_ptr_val ia4 (gz_next_in g4)) no4 ao4 pad14 pad24 zr14 zr24) ->
                  rw_cells psegsS m5 (bv_unsigned sp - 48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
                  /\ stk psegsS m5 lo (bv_unsigned sp - 48)
                  /\ gz_whandle psegsS bmapS gz_defrep gz_infrep m5 d4 LBL4 p g5
                  /\ (stk psegsS m5 (bv_unsigned sp - 48) (bv_unsigned sp) ->
                      cpost sp tp LB LBL2 (fun a => gzfp (Lof d2 LBL2) p g2 a) lo m2 st4 d4 m5 LBL4 fc4 B)).
        { intros m5 MU5 WM5 MI5 Hc5.
          assert (OUTW : forall a, ~ (p <= a < p + 248) -> 0 <= a < 2^64 -> m5 (wa a) = m4 (wa a)).
          { intros a Ha A64. apply MU5. rewrite wa_unsigned by exact A64. cbn [Frame.outside].
            split; [clear - Ha; lia | split; [clear - Ha; lia | exact I]]. }
          split; [| split; [| split]].
          - apply (rw_cells_agree psegsS m4 m5 _ _ FR4 WM5). intros a Ha. cbn [cells_size csize Nat.add] in Ha.
            apply OUTW; clear - Ha HPB LO48 SPR2; lia.
          - apply (tl_stk_agree m4 m5 lo _ ST4' WM5). intros a Ha. apply OUTW; clear - Ha HPB LO48 SPR2; lia.
          - assert (OUT4 : forall a, p <= a < p + 248 \/ gz_blks_fp (Lof d4 LBL4) (gz_owned g5) a -> 0 <= a < 2^64).
            { intros a [Ha | (b' & k' & _ & Hk' & Ha)]; [clear - Ha HPB HAT; lia|].
              destruct (RHB st4 (LB ++ LBL4) m4 k' HR4 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hk')))) as (K0 & K1 & K2).
              clear - Ha K0 K2 HAT. lia. }
            assert (RG5 : gz_ranges g5).
            { destruct Hrg4 as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17
                                & H18 & H19 & H20 & H21 & H22 & H23).
              unfold gz_ranges. unfold g5.
              cbn [gz_set_pos gz_set_avail_in gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how
                   gz_again gz_start gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in
                   gz_avail_out].
              refine (conj H1 (conj _ (conj H3 (conj H4 (conj H5 (conj H6 (conj H7 (conj H8 (conj H9 (conj H10 (conj H11
                       (conj H12 (conj H13 (conj H14 (conj H15 (conj H16 (conj H17 (conj H18 (conj H19 (conj _ (conj H21
                       (conj H22 _)))))))))))))))))))))).
              + unfold gz_s64 in *. clear - P4r. lia.
              + unfold gz_u32 in *. clear - A4r R0. lia.
              + unfold gz_posbound, GZ_OFF_MAX in *. cbn [gz_set_pos gz_set_avail_in gz_have gz_pos gz_skip].
                rewrite PO4, PG', SK4, KG', HVb4. clear - HV2 LW PB2 R0. lia. }
            split; [exact MD4|]. split.
            + exists pa4, ma4, ia4, oa4, nx4, st4', jk4, hw4, ef4, rs4, fn4, (gz_ptr_val ia4 (gz_next_in g4)), no4, ao4,
                pad14, pad24, zr14, zr24.
              split; [exists k4; exact (conj Hk4 (conj HA4 HN4))|]. split; [exact Hc5|].
              split; [exact LP14|]. split; [exact LP24|]. split; [exact LZ14|]. split; [exact LZ24|].
              split; [exact RG5|]. split.
              * apply (GzStateRebuildP.gzrest_munch_fp psegsS gz_defrep gz_infrep m4 m5 _ p g5 pa4 ma4 ia4 oa4 FDH FIH).
                -- exact (tl_gzrest_undo m4 _ p g4 pa4 ma4 ia4 oa4 r (gz_pos g4 - r) gz_defrep gz_infrep Hrest4 NX4
                            ltac:(clear - A4r R0; lia)).
                -- exact Hap4.
                -- exact WM5.
                -- intros a Ha HnW. pose proof (OUT4 a Ha) as A64. apply MU5. rewrite wa_unsigned by exact A64.
                   unfold gz_state_w in HnW. cbn [Frame.outside].
                   split; [clear - HnW; lia | split; [clear - HnW; lia | exact I]].
              * split; [exact Hbf4|]. split; [exact Hmd4 | exact Hap4].
            + split; [exact HVb4|]. split; [| exact IH4]. split; [exact WW5|].
              intros _. destruct (H136b SZ4') as (b & s & k & Hin & Hk & C). exists b, s, k.
              split; [exact Hin|]. split; [exact Hk|].
              apply (rw_cells_agree psegsS m4 m5 _ _ C WM5). intros a Ha. cbn [cells_size csize c8] in Ha.
              apply MU5. rewrite wa_unsigned by (clear - Ha HPB HAT; lia). cbn [Frame.outside].
              split; [clear - Ha; lia | split; [clear - Ha; lia | exact I]].
          - intros STKfr.
            apply (GzDpostSeqP.gz_call_post_seq_w psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                     rauxv_okS RATPS prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK STK T1
                     m2 st2 d2 LB LBL2 ra sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc2 fc4 lo B m3 m4 m5
                     (gzfp (Lof d2 LBL2) p g') _ st4 d4 LBL4 CPRE2).
            + rewrite unsigned_lit by exact SPR'. clear - D48 LO48. lia.
            + intros x _ HnX. apply MU3. cbn [Frame.outside].
              assert (NP : ~ (p <= bv_unsigned x < p + 248)) by (intros H; apply HnX; left; exact H).
              split; [clear - NP; lia | split; [clear - NP; lia | exact I]].
            + exact WM3.
            + exact CP4.
            + intros x _ Hn. apply MU5. cbn [Frame.outside].
              assert (NP : ~ (p <= bv_unsigned x < p + 248)).
              { intros H. apply Hn. split; [left; exact H|].
                exists k4. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hk4) | clear - H HA4 HN4; lia]. }
              split; [clear - NP; lia | split; [clear - NP; lia | exact I]].
            + exact WM5.
            + exact MI5.
            + rewrite unsigned_lit by exact SPR'. exact STKfr.
            + intros a H. exact H. }
        destruct (Z.eq_dec (gz_again g4) 0) as [HA0 | HA1].
        *  
          replace (negb (gz_again g5 =? 0)) with false
            by (cbn [g5 gz_set_pos gz_set_avail_in gz_again]; rewrite HA0; reflexivity).
          apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d4 st4 _ _)).
          apply implM_ret.
          lazymatch goal with
          | |- evt _ ?Q ?ms => apply (evt_cut psegsS (fun ms1 => evt psegsS Q ms1) Q ms); [| intros ms1 H1; exact H1]
          end.
          apply (GzVprintfWalkP.gzv_after_vacate1_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))
                   (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0' t1' t2' a0 s1' (Z_to_bv 64 1) b1 b2 b3 b4 b5 b6 b7 x2 x3
                   x4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F4 fc4 m4 p g4 pa4 ma4 ia4 oa4 nx4 st4' jk4 hw4 ef4 rs4 fn4
                   ni4 no4 ao4 pad14 pad24 zr14 zr24 r);
            [exact Ha0 | exact Hp | exact HP47 | exact Hc4 | exact LP14 | exact LP24 | exact LZ14 | exact LZ24 | exact U1
            | exact Hs1' | clear - R0; lia | clear - A4r; lia | clear - A4r R0; lia | exact (proj1 (proj2 P4r))
            | exact (proj2 (proj2 P4r)) | exact (proj2 ERA4) | exact MI4 | | ].
          -- intros _ a0'' a1'' a2'' m5 MU5 WM5 MI5 Hc5.
             destruct (AFT m5 MU5 WM5 MI5 Hc5) as (FR5 & ST5 & WH5 & CPT5).
             apply (GzVprintfWalkP.gzv_ret_err_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0)) sp gp tp t0' t1' t2' a0
                      s1' a0'' a1'' a2'' b3 b4 b5 b6 b7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' ra s0 s1 s2 s3 s4 F4
                      fc4 m5 p g5 pa4 ma4 ia4 oa4 nx4 st4' jk4 hw4 ef4 rs4 fn4 (gz_ptr_val ia4 (gz_next_in g4)) no4 ao4 pad14
                      pad24 zr14 zr24 lo);
               [exact Ha0 | exact Hp | exact HP47 | exact Hc5 | exact LP14 | exact LP24 | exact LZ14 | exact LZ24
               | exact (proj1 ERA4) | exact FR5 | exact ST5 | exact (proj1 LO48) | exact (proj1 (proj2 LO48)) | exact SPB
               | exact PSP | exact MI5 |].
             intros STKf.
             destruct (stk_split psegsS m5 lo (bv_unsigned sp - 48) (bv_unsigned sp) STKf ltac:(clear - LO48; lia))
               as [_ STKfr].
             pose proof (CPT5 STKfr) as CPt.
             destruct (tl_close sp tp LB LBL LBL2 LBL4 lo B p m m2 m5 st2 st4 d d2 d4 fc2 fc4 g g2 g5
                         (fun a => gzfp (Lof d2 LBL2) p g2 a) CP2 BK2 LK2 ED2 AL2 IDS0 LR0 CPt BK4 LK4 OK4
                         (fun a H => or_introl H)) as (CPf & BKf & LKf).
             unfold GzVprintfS.gzv_post.
             exists t0', t1', t2', a1'', a2'', b3, b4, b5, b6, b7, t3', t4', t5', t6', F4, fc4, m5, LBL4.
             split; [reflexivity|]. split; [exact CPf|]. split; [exact BKf|]. split; [exact LKf|].
             exact (tl_ahandle m5 d4 LBL4 p g5 WH5).
          -- intros HA1. exfalso. exact (HA1 HA0).
        *  
          replace (negb (gz_again g5 =? 0)) with true
            by (cbn [g5 gz_set_pos gz_set_avail_in gz_again]; rewrite (proj2 (Z.eqb_neq _ _) HA1); reflexivity).
          unfold gzv_stall.
          lazymatch goal with
          | |- implM _ ?c ?s ?Q ?ms =>
              apply (implM_evt psegsS c s Q (fun ms1 => implM psegsS c s Q ms1) ms); [| intros ms1 H1; exact H1]
          end.
          apply (GzVprintfWalkP.gzv_after_vacate1_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))
                   (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0' t1' t2' a0 s1' (Z_to_bv 64 1) b1 b2 b3 b4 b5 b6 b7 x2 x3
                   x4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F4 fc4 m4 p g4 pa4 ma4 ia4 oa4 nx4 st4' jk4 hw4 ef4 rs4 fn4
                   ni4 no4 ao4 pad14 pad24 zr14 zr24 r);
            [exact Ha0 | exact Hp | exact HP47 | exact Hc4 | exact LP14 | exact LP24 | exact LZ14 | exact LZ24 | exact U1
            | exact Hs1' | clear - R0; lia | clear - A4r; lia | clear - A4r R0; lia | exact (proj1 (proj2 P4r))
            | exact (proj2 (proj2 P4r)) | exact (proj2 ERA4) | exact MI4 | | ].
          -- intros HA0. exfalso. exact (HA1 HA0).
          -- intros _ a0'' a1'' a2'' m5 Ha2 MU5 WM5 MI5 Hc5.
             destruct (AFT m5 MU5 WM5 MI5 Hc5) as (FR5 & ST5 & WH5 & CPT5).
             pose proof (stk_of_rw_cells psegsS m5 _ _ FR5) as STF5. cbn [cells_size csize Nat.add] in STF5.
             assert (E48 : bv_unsigned sp - 48 + Z.of_nat 48 = bv_unsigned sp) by (clear; lia).
             rewrite E48 in STF5.
             pose proof (CPT5 STF5) as CP5.
             pose proof CP5 as ((_ & _ & _ & HR5 & _) & _).
             pose proof WH5 as (_ & REP5 & _ & (W5w & _) & IH5).
              
             assert (XL : forall a, gzfp (Lof d2 LBL2) p g2 a -> gz_in_blks (LB ++ LBL2) a).
             { intros a [Ha | (b' & k' & _ & _ & Hk' & Ha)].
               - destruct Hself as (ks & Hks & HAs & HNs). exists ks.
                 split; [apply in_or_app; right; exact (BMI _ _ _ _ Hks) | clear - Ha HAs HNs; lia].
               - exists k'. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hk') | exact Ha]. }
             assert (TLX : forall i, 0 <= i < 8 -> ~ gzfp (Lof d2 LBL2) p g2 (bv_unsigned tp - 48 + i)).
             { intros i Hi HX. apply (RHT st2 (LB ++ LBL2) m2 _ HR2 (XL _ HX)). rewrite <- HTPE2. clear - Hi. lia. }
             assert (ALC4 : DState.d_alloc_n d2 <= DState.d_alloc_n d4 <= DState.d_alloc_n d2 + 1).
             { rewrite Ealloc4, T1e. unfold GzRunFacts.gz_tick_end. cbn [ZHooksS.gs_tick ZHooksS.gs0].
               rewrite T1v in HANT2.
               rewrite OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.ZLiftFacts.ticks_eq by (clear - HAN02 HANT2 N1; lia).
               clear - HAN02 HANT2 N1. lia. }
             assert (DGE : 48 + GZERROR_STACK_S <= STK) by (clear; unfold GzVprintfS.GZVPRINTF_STACK_S; lia).
             assert (CPRE5 : cpre STK GzOpenS.GZERROR_TICKS m5 st4 d4 LB LBL4 ra sp tp fc4 lo B).
             { apply (GzDpostSeqP.gz_call_pre_next psegsS SYS_B RHEAP rpresS lbl_relS sched_rep sched_fp
                        rauxv_okS RATPS prelro0S rclientS PRR RPC TLC STK T1
                        STK GzOpenS.GZERROR_TICKS m2 st2 d2 LB LBL2 ra ra sp tp fc2 lo B _ st4
                        d4 m5 LBL4 fc4 CPRE2 CP5 XL TLX).
               - clear. lia.
               - exact HRA2.
               - exact Esch4.
               - exact Ecfg4.
               - exact (proj1 ALC4).
               - unfold GzOpenS.GZERROR_TICKS. rewrite T1v in HANT2. clear - ALC4 HANT2. lia. }
              
             lazymatch goal with
             | |- implM _ ?c ?s ?Q ?ms =>
                 apply (implM_evt psegsS c s Q (fun ms1 => implM psegsS c s Q ms1) ms); [| intros ms1 H1; exact H1]
             end.
             apply (GzVprintfWalkP.gzv_stall_call_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x1e0))
                      (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0' t1' t2' a0 s1' a0'' a1'' a2'' b3 b4 b5 b6 b7 x2 x3 x4
                      s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F4 fc4 m5).
             intros a1s Ha1s.
             assert (CPRE_e : cpre GZERROR_STACK_S GzOpenS.GZERROR_TICKS m5 st4 d4 LB LBL4
                                (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc4 lo B).
             { apply (vac_callee_pre STK GzOpenS.GZERROR_TICKS _ _ m5 m5 st4 d4 LB LBL4 ra
                        (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) sp (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc4 lo B p 0 k4).
               - exact DGE.
               - exact D48.
               - clear. lia.
               - exact CPRE5.
               - rewrite unsigned_lit; [reflexivity | exact SPR'].
               - apply Z.eqb_eq. vm_compute. reflexivity.
               - exact (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Hk4))).
               - clear - HA4. lia.
               - clear - HA4 HN4. lia.
               - intros x _ _. reflexivity.
               - apply wmono_refl.
               - exact MI5.
               - exact ST5. }
             assert (EA1 : bv_signed a1s = Z_BUF_ERROR).
             { assert (E : a1s = Z_to_bv 64 (-5)) by (apply bv_eq; rewrite Ha1s, unsigned_lit_wrap; reflexivity).
               rewrite E. vm_compute. reflexivity. }
             assert (EA2 : bv_unsigned a2'' = GzVprintfS.STALL_A) by (rewrite Ha2; reflexivity).
             destruct (gz_stall_lit m5 MI5) as (slack & SA0 & SAE & SBY & SBR & SLEN & SRO & SSL & SSLB).
             eapply (gz_error_call_seg_next (fun g6 _ => ZIface.sret (gz_err g6, g6)) Z_BUF_ERROR (Some STALL_MSG) 0 0
                       (fun g6 => gz_blks g6) (fun _ _ _ => True) 48 m5 st4 d4 LB LBL4
                       (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) (Z_to_bv 64 (bv_unsigned sp - 48)) gp tp t0' t1' t2' a0 s1' a0
                       a1s a2'' b3 b4 b5 b6 b7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F4 fc4 lo B (bv_unsigned sp)
                       p g5 [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] _ CPRE_e).
             ++ rewrite unsigned_lit; [reflexivity | exact SPR'].
             ++ exact FR5.
             ++ reflexivity.
             ++ intros a Ha. split.
                ** unfold GzOpenS.gz_error_x. intros [H | [H | (b' & _ & (b'' & k' & _ & Lk' & Hk'))]];
                     [clear - H Ha HPB LO48; lia | clear - H Ha HPB LO48; lia |].
                   destruct (RHB st4 (LB ++ LBL4) m5 k' HR5 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Lk'))))
                     as (K0 & K1 & K2).
                   clear - Hk' Ha K2 LO48. lia.
                ** exact (frame_not_xsys STK T1 48 m2 st2 d2 LB LBL2 ra sp tp fc2 lo B D48 CPRE2 a
                            ltac:(clear - Ha; lia)).
             ++ exact Ha0.
             ++ exact EA1.
             ++ unfold gz_s32, Z_BUF_ERROR. clear. lia.
             ++ rewrite EA2.
                exact (GzMsgRoKitP.gz_msg_some_ok psegsS SYS_B sched_fp str_out rclientS m5
                         GzVprintfS.STALL_A STALL_MSG slack (LB ++ LBL4) (Z_to_bv 64 (bv_unsigned sp - 48)) tp
                         (Lof d4 LBL4) p g5 SA0 SAE SBY SBR SLEN SRO SSL SSLB SOUT
                         (GzMsgRoKitP.gz_error_x_not_ro psegsS RHEAP gz_defrep gz_infrep NRO st4 m5 LB LBL4 (Lof d4 LBL4) p
                            g5 MI5 REP5 IH5 HR5)).
             ++ destruct WW5 as (_ & _ & _ & HPO). exact HPO.
             ++ exact REP5.
             ++ destruct IH5 as (ND5 & IN5 & ID5). split; [exact ND5|]. split; [| exact ID5].
                intros b Hb. destruct (IN5 b Hb) as (k & Lk & Ik). exists k. split; [exact Lk | apply in_or_app; right; exact Ik].
             ++ destruct WW5 as (_ & HX & _). exact HX.
             ++ rewrite Esys4. exact SWr.
             ++ intros g6 kept _. apply TRF.gz_runL_ret; [clear; lia | clear; lia | exact I].
             ++ intros g6. apply TRF.gz_lfr_ret.
             ++ intros g6 d6 st6 m6 LBL6 F6 fc6 u0 u1 u2 c0 c1 c2 c3 c4 c5 c6 c7 u3 u4 u5 u6 (alloc & EG6) _ CP6 BK6 LK6
                  LKE6 REP6 IH6 FR6 Esch6 Ecfg6 ALC6 SYS6 ERR6 OLDK6 FRESH6.
                apply (proj2 (ZliftSKitP.zliftS_ret raw_malloc raw_free psegsS _ ZHooksD.G0 _ d6 st6 _ _)).
                apply implM_ret.
                replace (ret_pc (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188))) with (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188))
                  by (symmetry; apply ret_pc_even; [clear; lia | reflexivity]).
                pose proof CP6 as ((MI6 & ST6 & _ & HR6 & LR6 & _ & _ & _ & _ & _) & _ & _ & _).
                assert (ST6' : stk psegsS m6 lo (bv_unsigned sp - 48))
                  by (rewrite unsigned_lit in ST6 by exact SPR'; exact ST6).
                pose proof REP6 as (pa6 & ma6 & ia6 & oa6 & nx6 & st6' & jk6 & hw6 & ef6 & rs6 & fn6 & ni6 & no6 & ao6
                                    & pad16 & pad26 & zr16 & zr26 & _ & Hc6 & LP16 & LP26 & LZ16 & LZ26 & Hrg6 & _).
                assert (ER6 : gz_s32 (gz_err g6)).
                { destruct Hrg6 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & HE & _).
                  exact HE. }
                assert (GM6 : gz_mode g6 = gz_mode g5) by (rewrite EG6; destruct alloc; reflexivity).
                assert (GH6 : gz_have g6 = gz_have g5) by (rewrite EG6; destruct alloc; reflexivity).
                assert (GI6 : gz_in g6 = gz_in g5) by (rewrite EG6; destruct alloc; reflexivity).
                assert (GS6 : gz_size g6 = gz_size g5) by (rewrite EG6; destruct alloc; reflexivity).
                assert (GN6 : gz_next_in g6 = gz_next_in g5) by (rewrite EG6; destruct alloc; reflexivity).
                assert (WW6 : GzWriteRun.gz_wokw g6) by (rewrite EG6; exact (TVW.vw_error_m_wokw g5 _ _ alloc WW5)).
                pose proof CP5 as ((_ & _ & _ & _ & LR4 & _) & _).
                 
                assert (WH6 : gz_whandle psegsS bmapS gz_defrep gz_infrep m6 d6 LBL6 p g6).
                { split; [rewrite GM6; exact MD4|]. split; [exact REP6|]. split; [rewrite GH6; exact HVb4|].
                  split; [| exact IH6]. split; [exact WW6|]. intros SZ6. rewrite GS6 in SZ6.
                  destruct WH5 as (_ & _ & _ & (_ & H1365) & _).
                  destruct (H1365 SZ6) as (b & s & k & Hin & Hk & C5).
                  exists b, s, k. split; [rewrite GI6; exact Hin|]. split.
                  - assert (Lk4 : ZHooksD.blk_lookup b (DState.d_blocks d4) = Some (blk_id k, blk_size k))
                      by exact (LOOKUP _ _ _ _ LR4 Hk).
                    assert (NF : gz_msg_freed g5 <> Some b).
                    { intros Hf. pose proof IH5 as (ND5 & _). apply NoDup_ListNoDup in ND5.
                      unfold gz_msg_freed in Hf. destruct (gz_msg g5) as [|b0 sm0] eqn:Em; [discriminate Hf|].
                      destruct (gz_err g5 =? Z_MEM_ERROR); [discriminate Hf|]. injection Hf as Eb. subst b0.
                      unfold gz_blks in ND5. rewrite Hin, Em in ND5. cbn [app] in ND5.
                      apply NoDup_cons_iff in ND5 as [_ ND5]. apply NoDup_cons_iff in ND5 as [_ ND5].
                      apply NoDup_cons_iff in ND5 as [NI _]. apply NI. apply in_or_app. right. left. reflexivity. }
                    pose proof (LKE6 b _ Lk4 NF) as Lk6.
                    pose proof (LK6 b _ k Lk4 Lk6 Hk) as Ik6.
                    assert (NDI6 : List.NoDup (map blk_id LBL6)).
                    { pose proof (RND st6 _ m6 HR6) as NDI. rewrite map_app in NDI. exact (List.NoDup_app_remove_l _ _ NDI). }
                    apply (BMK (DState.d_blocks d4) LBL4 (DState.d_blocks d6) LBL6 b k LR4 LR6 NDI6 Hk); [| exact Ik6].
                    rewrite Lk6, Lk4. reflexivity.
                  - rewrite GN6.
                    apply (keep_blkP st4 LB LBL4 (Z_to_bv 64 (bv_unsigned sp - 48)) tp _ lo m5 st6 d6 m6 LBL6 fc6 B
                             (p + 136) _ CP6 HR5 HTPE2); [| exact C5].
                    intros a Ha. cbn [cells_size csize c8] in Ha. split.
                    + exists k4. split; [apply in_or_app; right; exact (BMI _ _ _ _ Hk4) | clear - Ha HA4 HN4; lia].
                    + unfold GzOpenS.gz_error_x. intros [H | [H | (b' & Hf & (b'' & k' & Hb'' & Lk' & Hk'))]];
                        [clear - H Ha; lia | clear - H Ha; lia |].
                      destruct Hb'' as [Eb | []]. subst b''.
                      assert (Hown : In b' (gz_owned g4)).
                      { unfold gz_msg_freed in Hf. destruct (gz_msg g5) as [|b0 sm0] eqn:Em; [discriminate Hf|].
                        destruct (gz_err g5 =? Z_MEM_ERROR); [discriminate Hf|]. injection Hf as <-.
                        exact (in_owned_msg g4 b0 sm0 Em). }
                      pose proof (Hap4 b' k' Hown Lk') as AP. clear - AP Ha Hk'. lia. }
                 
                apply (GzVprintfWalkP.gzv_ret_err_machine (Z_to_bv 64 (AddrPS.f_gzvprintf + 0x188)) sp gp tp u0 u1 u2 a0
                         s1' c0 c1 c2 c3 c4 c5 c6 c7 x2 x3 x4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 ra s0 s1 s2 s3 s4 F6 fc6 m6 p
                         g6 pa6 ma6 ia6 oa6 nx6 st6' jk6 hw6 ef6 rs6 fn6 ni6 no6 ao6 pad16 pad26 zr16 zr26 lo);
                  [exact Ha0 | exact Hp | exact HP47 | exact Hc6 | exact LP16 | exact LP26 | exact LZ16 | exact LZ26
                  | exact ER6 | exact FR6 | exact ST6' | exact (proj1 LO48) | exact (proj1 (proj2 LO48)) | exact SPB
                  | exact PSP | exact MI6 |].
                intros STKf.
                destruct (stk_split psegsS m6 lo (bv_unsigned sp - 48) (bv_unsigned sp) STKf ltac:(clear - LO48; lia))
                  as [_ STKfr].
                assert (CPe : cpost sp tp LB LBL4 (GzOpenS.gz_error_x (Lof d4 LBL4) p g5) lo m5 st6 d6 m6 LBL6 fc6 B).
                { apply (GzDpostSeqP.gz_call_post_seq_w psegsS SYS_B RHEAP rpresS lbl_relS sched_rep
                           sched_fp rauxv_okS RATPS prelro0S RHH RHB RPX RXH SCF SCB APX RTR RWK
                           STK GzOpenS.GZERROR_TICKS m5 st4 d4 LB LBL4 ra sp
                           (Z_to_bv 64 (bv_unsigned sp - 48)) tp fc4 fc6 lo B m5 m6 m6
                           (GzOpenS.gz_error_x (Lof d4 LBL4) p g5) _ st6 d6 LBL6 CPRE5).
                  - rewrite unsigned_lit by exact SPR'. clear - D48 LO48. lia.
                  - intros x _ _. reflexivity.
                  - apply wmono_refl.
                  - exact CP6.
                  - intros x _ _. reflexivity.
                  - apply wmono_refl.
                  - exact MI6.
                  - rewrite unsigned_lit by exact SPR'. exact STKfr.
                  - intros a H. exact H. }
                pose proof HIDS2 as (HLT2 & HNDI2).
                destruct (tl_trans2 sp tp LB LBL2 LBL4 LBL6 (fun a => gzfp (Lof d2 LBL2) p g2 a)
                            (GzOpenS.gz_error_x (Lof d4 LBL4) p g5) lo B m2 m5 m6 st4 st6 d2 d4 d6 fc4 fc6 CP5 BK4 LK4 CPe
                            BK6 LK6 OK4 OLDK6 (proj1 ALC4) HLT2 HL2) as (CPt & BKt & LKt & OKt).
                pose proof CP4 as ((_ & _ & _ & _ & LR4c & _ & _ & _ & _ & KP4) & _ & ND4 & _).
                pose proof CP2 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & KP2) & _).
                assert (F4b : forall b, In b (gz_blks g4) -> In b (gz_blks g') \/ DState.d_alloc_n d2 <= Z.of_N b).
                { intros b Hb. cbn [ZHooksS.gs_tick ZHooksS.gs0] in EV1. rewrite T1v in HANT2.
                  apply (gzerr_kept_fresh esr (DState.d_alloc_n d2) (gz_blks g') b HAN02);
                    [clear - HAN02 HANT2 N1; lia | exact EV1 | exact (Permutation_in _ P4 Hb)]. }
                assert (XT : forall a, (gzfp (Lof d2 LBL2) p g2 a \/ GzOpenS.gz_error_x (Lof d4 LBL4) p g5 a) ->
                               gzfp (Lof d2 LBL2) p g2 a \/ gzfp (Lof d LBL) p g a
                               \/ ~ rclientS (LB ++ LBL) (bv_unsigned sp) a).
                { intros a [HC | HX]; [left; exact HC|].
                  unfold GzOpenS.gz_error_x in HX.
                  destruct HX as [H | [H | (b & Hf & (b' & k' & Hb' & Lk' & Hk'))]];
                    [left; left; clear - H; lia | left; left; clear - H; lia |].
                  destruct Hb' as [Eb | []]. subst b'.
                  assert (Hown : In b (gz_owned g4)).
                  { unfold gz_msg_freed in Hf. destruct (gz_msg g5) as [|b0 sm0] eqn:Em; [discriminate Hf|].
                    destruct (gz_err g5 =? Z_MEM_ERROR); [discriminate Hf|]. injection Hf as <-.
                    exact (in_owned_msg g4 b0 sm0 Em). }
                  assert (HFP4 : gzfp (Lof d4 LBL4) p g4 a).
                  { right. exists b, k'. split; [exact (GzMsgRoKitP.gz_msg_freed_in_blks g5 b Hf)|].
                    split; [| split; [exact Lk' | exact Hk']].
                    intros Es. pose proof IH4 as (ND4h & _). apply NoDup_ListNoDup in ND4h.
                    change (gz_blks g4) with (gz_self g4 :: gz_owned g4) in ND4h.
                    apply NoDup_cons_iff in ND4h as [NI _]. apply NI. rewrite <- Es. exact Hown. }
                  destruct (FPK st4 d2 d4 LB LBL2 LBL4 m4 p g' g4 (fun a => gzfp (Lof d2 LBL2) p g' a) HR4 HL2 HNDI2
                              LR4c ND4 KP4 BK4 HIDS2 SF4 F4b a HFP4) as [H | [H | H]];
                    [left; exact H | left; exact H |].
                  destruct (RHB st4 (LB ++ LBL4) m4 k' HR4 (in_or_app _ _ _ (or_intror (BMI _ _ _ _ Lk')))) as (K0 & K1 & K2).
                  destruct (tl_in_blks_dec (LB ++ LBL) a) as [IB | NIB].
                  - destruct IB as (k & Hk & Hak). apply in_app_or in Hk. destruct Hk as [HkB | HkL].
                    + exfalso. apply H. exists k. split; [apply in_or_app; left; exact HkB | exact Hak].
                    + destruct (KP2 k HkL) as [Hk2 | Hall].
                      * exfalso. apply H. exists k. split; [apply in_or_app; right; exact Hk2 | exact Hak].
                      * destruct (Hall a Hak) as [HE | HC]; [right; left; exact HE | left; exact HC].
                  - right. right. intros HCL.
                    apply (RCF st4 (LB ++ LBL) (LB ++ LBL4) m4 (bv_unsigned sp) a HR4); [| exact NIB | | exact HCL].
                    + exists k'. split; [apply in_or_app; right; exact (BMI _ _ _ _ Lk') | exact Hk'].
                    + clear - Hk' K2 LO48. lia. }
                destruct (tl_close sp tp LB LBL LBL2 LBL6 lo B p m m2 m6 st2 st6 d d2 d6 fc2 fc6 g g2 g6 _ CP2 BK2 LK2 ED2
                            AL2 IDS0 LR0 CPt BKt LKt OKt XT) as (CPf & BKf & LKf).
                unfold GzVprintfS.gzv_post.
                exists u0, u1, u2, c1, c2, c3, c4, c5, c6, c7, u3, u4, u5, u6, F6, fc6, m6, LBL6.
                split; [reflexivity|]. split; [exact CPf|]. split; [exact BKf|]. split; [exact LKf|].
                exact (tl_ahandle m6 d6 LBL6 p g6 WH6).
  Qed.
End GzVprintfTail.
